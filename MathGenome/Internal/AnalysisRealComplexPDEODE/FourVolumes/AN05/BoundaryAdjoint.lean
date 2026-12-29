import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BoundaryAdjoint
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RealStokes
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Collar
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Maximal

noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped ComplexConjugate ContDiff
namespace FourVolumes.AN05.BoundaryAdjoint
open RealStokes Collar
variable {n : ℕ} {G : Set (Cn n)} {r φ : Cn n → ℝ} {A : BoundaryAtlas n}

namespace Atlas
open Metric

lemma flatten (σ : SplitIndex n ≃ Axis n) {x : Cn n}
    (hr : ContDiffAt ℝ 1 r x)
    (hv : fderiv ℝ r x ((splitCoordinates σ).symm (0,1)) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Cn n) (FaceSpace n × ℝ),
      (∀ y, e y = (dropAxis σ y, r y)) ∧ x ∈ e.source ∧
      ContDiffAt ℝ 1 e.symm (e x) := by
  let P := dropAxis σ
  let D := fderiv ℝ r x
  let L := P.prod D
  have hker : ∀ y, L y = 0 → y = 0 := by
    intro y hy
    have hp : P y = 0 := congrArg Prod.fst hy
    have hd : D y = 0 := congrArg Prod.snd hy
    let a := (splitCoordinates σ y).2
    have he : y = a • (splitCoordinates σ).symm (0,1) := by
      apply (splitCoordinates σ).injective
      rw [map_smul,ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext (by simp; exact hp) (by simp [a])
    rw [he,map_smul,smul_eq_mul] at hd
    rw [he,(mul_eq_zero.mp hd).resolve_right hv,zero_smul]
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).mpr hker
  let B := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (splitCoordinates σ).toLinearEquiv.finrank_eq).mp hi⟩).toContinuousLinearEquiv
  let f := fun y => (P y,r y)
  have hc : ContDiffAt ℝ 1 f x := P.contDiff.contDiffAt.prodMk hr
  have hd : HasFDerivAt f (B : _ →L[ℝ] _) x :=
    P.hasFDerivAt.prodMk (hr.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hc.toOpenPartialHomeomorph _ hd one_ne_zero,fun _ => rfl,
    hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero,hc.to_localInverse hd one_ne_zero⟩

lemma orient (hn : 0 < n) (σ : SplitIndex n ≃ Axis n) (F : BoundaryFace n)
    (t : FaceSpace n) (a : ℝ) (ha : a ≠ 0)
    (hd : (dropAxis σ).comp (fderiv ℝ F.param t) =
      (a * (evalForm (volumeForm n) (splitFrame (splitCoordinates σ))).re) •
      ContinuousLinearMap.id ℝ (FaceSpace n)) :
    0 < normalComponent (a • (splitCoordinates σ).symm (0,1)) F t := by
  have h := normalComponent_sum hn (fun _ : Unit => a)
    (fun _ => (splitCoordinates σ).symm (0,1)) F t
  simp only [Fintype.sum_unique] at h
  rw [h,normalComponent_split,projectedDet,hd]
  let b := (evalForm (volumeForm n) (splitFrame (splitCoordinates σ))).re
  have hb : b ≠ 0 := abs_pos.mp (by rw [show |b| = 1 from split_volume_abs σ]; norm_num)
  change 0 < LinearMap.det ((a*b) • (LinearMap.id : FaceSpace n →ₗ[ℝ] FaceSpace n)) * b * a
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one,Module.finrank_pi,Fintype.card_fin,
    mul_assoc,mul_comm b a,← pow_succ,Nat.sub_add_cancel (by omega),pow_mul]
  exact sq_pos_of_ne_zero (pow_ne_zero _ (mul_ne_zero ha hb))

lemma onFrontier {x v : Cn n} (hr : DefinesBoundaryAt 1 G r x)
    (hv : 0 < fderiv ℝ r x v) : x ∈ frontier G := by
  have h := (crossing hr hv.ne').filter_mono (nhdsLT_le_nhdsNE 0)
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[<] 0) (𝓝 x) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
  refine ⟨mem_closure_of_tendsto ht ?_,fun hx => ?_⟩
  · filter_upwards [h,self_mem_nhdsWithin] with t he hn
    exact he.mpr (mul_neg_of_neg_of_pos hn hv)
  · obtain ⟨hz,_,U,_,hu,_,he⟩ := hr
    exact (he x hu).mp (interior_subset hx) |>.ne hz

structure Patch (G : Set (Cn n)) where
  p : FaceSpace n → Cn n
  R : ℝ
  pos : 0 < R
  smooth : ∀ t ∈ closedBall 0 R, ContDiffAt ℝ 1 p t
  inj : InjOn p (closedBall 0 R)
  out : ∀ t ∈ closedBall 0 R, ∃ r v, DefinesBoundaryAt 1 G r (p t) ∧
    0 < fderiv ℝ r (p t) v ∧ 0 < normalComponent v ⟨∅,p⟩ t

set_option maxHeartbeats 800000 in
lemma localPatch (hn : 0 < n) (hr : IsDefiningFunction ∞ G r)
    (x : Cn n) (hx : x ∈ frontier G) :
    ∃ (U : Set (Cn n)) (B : Patch G), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∈ frontier G → y ∈ B.p '' ball 0 B.R := by
  obtain ⟨hz,hne,V,hV,hxV,hd,he⟩ := hr.2 x hx
  have hj : ∃ j, fderiv ℝ r x (axisVector j) ≠ 0 := by
    by_contra! hh
    apply hne
    apply ContinuousLinearMap.ext
    intro y
    conv_lhs => rw [← expandAxes y]
    simp [map_sum,hh]
  obtain ⟨j,hj⟩ := hj
  let σ := axisOrder hn j
  let w := (splitCoordinates σ).symm (0,1)
  let a := fderiv ℝ r x w
  have ha : a ≠ 0 := by simpa [a,w,split_axis,σ,axisOrder_last] using hj
  have h1 := hd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hc := h1.contDiffAt (hV.mem_nhds hxV)
  obtain ⟨e,ee,ex,ei⟩ := flatten σ hc ha
  let P := dropAxis σ
  let b := (evalForm (volumeForm n) (splitFrame (splitCoordinates σ))).re
  have hb : b ≠ 0 := abs_pos.mp (by rw [show |b| = 1 from split_volume_abs σ]; norm_num)
  let s := a*b
  have hs : s ≠ 0 := mul_ne_zero ha hb
  let u := fun t : FaceSpace n => (P x + s • t,(0 : ℝ))
  let p := e.symm ∘ u
  have hu : ContDiff ℝ 1 u := by unfold u; fun_prop
  have uz : u 0 = e x := by simp [u,ee,hz,P]
  have pz : p 0 = x := by rw [show p 0 = e.symm (u 0) from rfl,uz,e.left_inv ex]
  have cp : ContDiffAt ℝ 1 p 0 :=
    (show ContDiffAt ℝ 1 e.symm (u 0) by rwa [uz]).comp 0 hu.contDiffAt
  have ht : ∀ᶠ t in 𝓝 (0 : FaceSpace n), u t ∈ e.target :=
    hu.continuous.continuousAt (e.open_target.mem_nhds (uz.symm ▸ e.map_source ex))
  have hv : ContinuousAt (fun y => fderiv ℝ r y (a • w)) x :=
    (hc.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hpos : 0 < fderiv ℝ r x (a • w) := by
    rw [map_smul,smul_eq_mul]; exact mul_self_pos.mpr ha
  have hp : Tendsto p (𝓝 0) (𝓝 x) := pz ▸ cp.continuousAt.tendsto
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((cp.eventually (by simp)).and (ht.and ((hp.eventually (hV.eventually_mem hxV)).and
      (hp.eventually (hv.eventually (lt_mem_nhds hpos))))))
  have eq (t) (h : u t ∈ e.target) : P (p t) = P x + s • t ∧ r (p t) = 0 := by
    have h' : e (p t) = u t := e.right_inv h
    rw [ee] at h'
    exact Prod.mk.inj h'
  have inj : InjOn p (closedBall 0 R) := by
    intro t ht' l hl h
    have q := congrArg P h
    rw [(eq t (hsub ht').2.1).1,(eq l (hsub hl).2.1).1] at q
    exact smul_right_injective _ hs (add_left_cancel q)
  have out : ∀ t ∈ closedBall 0 R, ∃ r v, DefinesBoundaryAt 1 G r (p t) ∧
      0 < fderiv ℝ r (p t) v ∧ 0 < normalComponent v ⟨∅,p⟩ t := by
    intro t h
    obtain ⟨ct,et,vt,pt⟩ := hsub h
    refine ⟨r,a • w,⟨(eq t et).2,?_,V,hV,vt,h1,he⟩,pt,orient hn σ _ t a ha ?_⟩
    · intro z
      change 0 < fderiv ℝ r (p t) (a • w) at pt
      simp [z] at pt
    · have eg : P ∘ p =ᶠ[𝓝 t] fun l => P x + s • l := by
        filter_upwards [hu.continuous.continuousAt (e.open_target.mem_nhds et)] with l hl
        exact (eq l hl).1
      have dd : HasFDerivAt (P ∘ p) (s • ContinuousLinearMap.id ℝ (FaceSpace n)) t :=
        (((hasFDerivAt_id (𝕜 := ℝ) t).const_smul s).const_add (P x)).congr_of_eventuallyEq eg
      exact (P.hasFDerivAt.comp t (ct.differentiableAt one_ne_zero).hasFDerivAt).unique dd
  let q := fun y => s⁻¹ • (P y - P x)
  have cq : Continuous q := by unfold q; fun_prop
  refine ⟨e.source ∩ q ⁻¹' ball 0 R,⟨p,R,hR,fun _ h => (hsub h).1,inj,out⟩,
    e.open_source.inter (isOpen_ball.preimage cq),⟨ex,by simp [q,hR]⟩,?_⟩
  intro y hy hyG
  refine ⟨q y,hy.2,?_⟩
  have ey : u (q y) = e y := by
    simp [u,q,smul_inv_smul₀ hs,ee,(hr.2 y hyG).1,P]
  exact (congrArg e.symm ey).trans (e.left_inv hy.1)

lemma Patch.compact (B : Patch G) : IsCompact (B.p '' closedBall 0 B.R) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    fun t ht => (B.smooth t ht).continuousAt.continuousWithinAt

lemma Patch.face (B : Patch G) {S : Set (FaceSpace n)} (ho : IsOpen S)
    (hs : S ⊆ closedBall 0 B.R) : OutwardFace G ⟨S,B.p⟩ := by
  refine ⟨ho,fun t ht => (B.smooth t (hs ht)).contDiffWithinAt,B.inj.mono hs,?_,?_,
    fun t ht => B.out t (hs ht)⟩
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨r,v,h,hv,_⟩ := B.out t (hs ht)
    exact onFrontier h hv
  · apply IntegrableOn.mono_set _ hs
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hd : ContinuousOn (fderiv ℝ B.p) (closedBall 0 B.R) :=
      fun t ht => ((B.smooth t ht).continuousAt_fderiv one_ne_zero).continuousWithinAt
    unfold faceArea faceFrame
    dsimp only
    apply ContinuousOn.sqrt
    apply (continuous_id.matrix_det.comp_continuousOn)
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    simp only [Matrix.of_apply]
    apply continuousOn_finsetSum
    intro k _
    have c (i : Fin (n*2-1)) : ContinuousOn
        (fun t => fderiv ℝ B.p t (Pi.single i 1) k) (closedBall 0 B.R) :=
      (continuous_apply k).comp_continuousOn (hd.clm_apply continuousOn_const)
    exact Complex.continuous_re.comp_continuousOn
      (((continuous_star.comp_continuousOn (c i))).mul (c j))


lemma cube {m : ℕ} (hm : 0 < m) (R : ℝ) (hR : 0 < R) :
    ∃ f : Fin m × Bool → (Fin (m-1) → ℝ) → (Fin m → ℝ),
      (∀ i, ContDiff ℝ 1 (f i)) ∧
      (∀ i, MapsTo (f i) (closedBall 0 R) (closedBall 0 R)) ∧
      ∀ t ∈ sphere (0 : Fin m → ℝ) R, ∃ i, t ∈ f i '' closedBall 0 R := by
  cases m with
  | zero => omega
  | succ m =>
    let f := fun i : Fin (m+1) × Bool => fun u : Fin m → ℝ =>
      i.1.insertNth (α := fun _ => ℝ) (if i.2 then R else -R) u
    refine ⟨f,?_,?_,?_⟩
    · intro i
      apply contDiff_pi.mpr
      intro j
      by_cases h : j = i.1
      · subst j; simp only [f,Fin.insertNth_apply_same]; exact contDiff_const
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      simp only [f,Fin.insertNth_apply_succAbove]
      exact contDiff_apply ℝ (fun _ => ℝ) k
    · intro i u hu
      rw [mem_closedBall,dist_pi_le_iff hR.le] at hu ⊢
      intro j
      by_cases h : j = i.1
      · subst j
        cases hi : i.2 <;> simp [f,hi,abs_of_pos hR]
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      simp only [f,Fin.insertNth_apply_succAbove]
      exact hu k
    · intro t ht
      obtain ⟨⟨j,hj⟩,hh⟩ := (dist_pi_eq_iff hR).mp (mem_sphere.mp ht)
      simp only [Real.dist_eq,Pi.zero_apply,sub_zero] at hj
      have hc : j.removeNth t ∈ closedBall (0 : Fin m → ℝ) R :=
        mem_closedBall.mpr ((dist_pi_le_iff hR.le).mpr fun i => hh (j.succAbove i))
      rcases (abs_eq hR.le).mp hj with h|h
      · exact ⟨(j,true),_,hc,by simp [f,h]⟩
      · exact ⟨(j,false),_,hc,by simp [f,h]⟩

lemma seams (hn : 0 < n) {k : ℕ} (B : Fin k → Patch G) {S : Set (Cn n)}
    (hs : ∀ x ∈ S, ∃ i, x ∈ (B i).p '' sphere 0 (B i).R) :
    HasSeamCover (n := n) S := by
  classical
  let m := n*2-1
  have hm : 0 < m := by unfold m; omega
  choose f hf hmap hcov using fun i => cube hm (B i).R (B i).pos
  let I := Fin k × Fin m × Bool
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,fun _ => m-1,fun j => closedBall 0 (B (e j).1).R,
    fun j => (B (e j).1).p ∘ f (e j).1 (e j).2,fun _ => Nat.sub_lt hm one_pos,
    fun _ => isCompact_closedBall _ _,?_,?_⟩
  · intro j t ht
    exact ⟨_,((B (e j).1).smooth _ (hmap _ (e j).2 ht)).comp t
      (hf _ (e j).2).contDiffAt,EventuallyEq.rfl⟩
  · intro x hx
    obtain ⟨i,t,ht,rfl⟩ := hs x hx
    obtain ⟨a,u,hu,rfl⟩ := hcov i t ht
    apply mem_iUnion.mpr
    refine ⟨e.symm (i,a),?_⟩
    simp only [e.apply_symm_apply]
    exact ⟨u,hu,rfl⟩

/-- Assign each point to the first closed patch containing it, omitting
points on the rim of that patch. -/
lemma assemble (hn : 0 < n) {k : ℕ} (B : Fin k → Patch G)
    (hcov : ∀ x ∈ frontier G, ∃ i, x ∈ (B i).p '' ball 0 (B i).R) :
    ∃ A, IsOutwardAtlas G A := by
  classical
  let K := fun i => (B i).p '' closedBall 0 (B i).R
  let E := fun i => ⋃ j ∈ Iio i, K j
  let S := fun i => ball 0 (B i).R ∩ (B i).p ⁻¹' (E i)ᶜ
  let F : Fin k → BoundaryFace n := fun i => ⟨S i,(B i).p⟩
  have sub (i) : S i ⊆ closedBall 0 (B i).R :=
    inter_subset_left.trans ball_subset_closedBall
  have dis (i j) (h : i < j) : Disjoint ((B i).p '' S i) ((B j).p '' S j) := by
    apply disjoint_left.mpr
    rintro _ hi ⟨t,ht,rfl⟩
    exact ht.2 (mem_iUnion₂.mpr ⟨i,h,image_mono (sub i) hi⟩)
  refine ⟨⟨k,F⟩,?_,?_,seams hn B ?_⟩
  · intro i
    have hc : ContinuousOn (B i).p (ball 0 (B i).R) := fun t ht =>
      ((B i).smooth t (ball_subset_closedBall ht)).continuousAt.continuousWithinAt
    have he : IsClosed (E i) := (finite_Iio i).isClosed_biUnion fun j _ =>
      (B j).compact.isClosed
    exact (B i).face (hc.isOpen_inter_preimage isOpen_ball he.isOpen_compl) (sub i)
  · intro i j hij
    exact (lt_or_gt_of_ne hij).elim (dis i j) (fun h => (dis j i h).symm)
  · intro x hx
    obtain ⟨l,hl⟩ := hcov x hx.1
    let T := {i | x ∈ K i}
    obtain ⟨i,hi,hmin⟩ := T.exists_min_image id (toFinite T)
      ⟨l,image_mono ball_subset_closedBall hl⟩
    have hne : x ∉ E i := by
      intro he
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp he
      exact (not_lt_of_ge (hmin j hxj)) hj
    obtain ⟨t,ht,he⟩ := (show x ∈ K i from hi)
    refine ⟨i,t,mem_sphere.mpr (le_antisymm (mem_closedBall.mp ht) (le_of_not_gt ?_)),he⟩
    intro h
    apply hx.2
    exact mem_iUnion.mpr ⟨i,t,⟨mem_ball.mpr h,show (B i).p t ∉ E i by rwa [he]⟩,he⟩

end Atlas

theorem existsOutwardAtlas : Expected.existsOutwardAtlas := by
  classical
  intro n G r hn hG hr
  choose U B hU hx he using fun x : frontier G => Atlas.localPatch hn hr x x.property
  have hc := hG.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hU fun x h =>
    mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  apply Atlas.assemble hn (fun i => B (s.equivFin.symm i).val)
  intro x h
  obtain ⟨j,hj,hu⟩ := mem_iUnion₂.mp (hs h)
  exact ⟨s.equivFin ⟨j,hj⟩,by simpa using he j x hu h⟩


lemma mixedGram {k : ℕ} (τ : Fin k ≃ Axis n) (u v : Fin k → Cn n) :
    (evalForm (volumeForm n) u).re * (evalForm (volumeForm n) v).re =
    (Matrix.of fun i j => inner ℝ (iso n (u i)) (iso n (v j))).det := by
  let M := fun w : Fin k → Cn n => Matrix.of fun i j => component (w j) (τ i)
  have e (w : Fin k → Cn n) : (evalForm (volumeForm n) w).re =
      (M w).det * (evalForm (volumeForm n) (axisVector ∘ τ)).re := by
    have h := evalForm_change (volumeForm n) (axisVector ∘ τ) (M w)
    have eq : (fun j => ∑ i, M w i j • (axisVector ∘ τ) i) = w := by
      funext j
      exact (τ.sum_comp (fun i => component (w j) i • axisVector i)).trans (expandAxes _)
    rw [eq] at h
    rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have he : (Matrix.of fun i j => inner ℝ (iso n (u i)) (iso n (v j))) = (M u)ᵀ * M v := by
    ext i j
    rw [Matrix.of_apply, dot_eq, Matrix.mul_apply]
    change _ = ∑ l, component (u i) (τ l) * component (v j) (τ l)
    rw [τ.sum_comp (fun l => component (u i) l * component (v j) l), Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    simp [component, Complex.mul_re]
  have hs := congrArg (fun a : ℝ => a ^ 2) (volume_axis_abs τ)
  simp only [sq_abs, one_pow] at hs
  rw [he,det_mul,det_transpose,e u,e v]
  linear_combination (M u).det * (M v).det * hs

variable {F : BoundaryFace n} {t : FaceSpace n}

lemma mixedNormal (hn : 0 < n) (ho : IsOpen G) (hf : OutwardFace G F)
    (ht : t ∈ F.source) (hr : DefinesBoundaryAt 1 G r (F.param t)) (v : Cn n) :
    normalComponent (normal r (F.param t)) F t * normalComponent v F t =
    (‖grad r (F.param t)‖⁻¹ * fderiv ℝ r (F.param t) v) *
      (Matrix.of fun i j => ∑ a, (conj (faceFrame F t i a) * faceFrame F t j a).re).det := by
  let τ := (orderedIndex (n*2-1)).trans (axisOrder hn (.inl ⟨0,hn⟩))
  unfold normalComponent
  rw [mixedGram τ,det_succ_row_zero,Fin.sum_univ_succ]
  have hz (i : Fin (n*2-1)) :
      inner ℝ (iso n (normal r (F.param t))) (iso n (faceFrame F t i)) = 0 := by
    rw [normal_apply,faceFrame,faceTangent ho hf ht hr,mul_zero]
  simp only [Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,hz,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,
    normal_apply]
  congr 2
  ext i j
  rw [submatrix_apply,Matrix.of_apply,Fin.cons_succ,Fin.cons_succ,dot_eq]
  rfl

lemma areaPos (hn : 0 < n) (hf : OutwardFace G F) (ht : t ∈ F.source) :
    0 < faceArea F t := by
  obtain ⟨_,w,_,_,hw⟩ := hf.2.2.2.2.2 t ht
  change 0 < normalComponent w F t at hw
  by_contra! h
  have hz (i : Axis n) : normalComponent (axisVector i) F t = 0 := by
    have he := projectedDet_bound (axisOrder hn i) F t
    have he' := normalComponent_split (axisOrder hn i) F t
    rw [split_axis,axisOrder_last,abs_nonpos_iff.mp (he.trans h),zero_mul] at he'
    exact he'
  have he := normalComponent_sum hn (component w) axisVector F t
  simp only [expandAxes,hz,zero_mul,Finset.sum_const_zero] at he
  exact hw.ne' he

lemma gradientLength_eq (r : Cn n → ℝ) (x : Cn n) : gradientLength r x = ‖grad r x‖ := by
  rw [grad,LinearIsometryEquiv.norm_map]
  rfl

lemma normalFormula (hn : 0 < n) (ho : IsOpen G) (hf : OutwardFace G F)
    (ht : t ∈ F.source) (hr : DefinesBoundaryAt 1 G r (F.param t)) (v : Cn n) :
    normalComponent v F t =
      faceArea F t * (gradientLength r (F.param t))⁻¹ * fderiv ℝ r (F.param t) v := by
  let x := F.param t
  let N := normal r x
  have hN : ‖grad r x‖⁻¹ * fderiv ℝ r x N = 1 := by
    rw [← normal_apply, real_inner_self_eq_norm_sq]
    unfold normal
    rw [ContinuousLinearEquiv.apply_symm_apply,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (grad_ne hr.2.1))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (grad_ne hr.2.1)),one_pow]
  have hm := mixedNormal hn ho hf ht hr N
  rw [hN,one_mul] at hm
  have ha : faceArea F t = |normalComponent N F t| := by
    unfold faceArea
    rw [← hm,Real.sqrt_mul_self_eq_abs]
  have hp := areaPos hn hf ht
  have hne := abs_pos.mp (ha ▸ hp : 0 < |normalComponent N F t|)
  obtain ⟨s,w,hs,hw,hw'⟩ := hf.2.2.2.2.2 t ht
  have hsign : 0 ≤ fderiv ℝ r x w := by
    by_contra! h
    obtain ⟨a,ha',hb,hc⟩ := ((crossing hr h.ne).and
      ((crossing hs hw.ne').and self_mem_nhdsWithin)).exists
    change a ≠ (0 : ℝ) at hc
    rcases hc.lt_or_gt with h' | h'
    · exact (mul_pos_of_neg_of_neg h' h).not_gt
        (ha'.mp (hb.mpr (mul_neg_of_neg_of_pos h' hw)))
    · exact (mul_pos h' hw).not_gt (hb.mp (ha'.mpr (mul_neg_of_pos_of_neg h' h)))
  have hwN := mixedNormal hn ho hf ht hr w
  rw [← hm] at hwN
  have hpos : 0 ≤ normalComponent N F t := by
    change 0 < normalComponent w F t at hw'
    apply nonneg_of_mul_nonneg_left _ hw'
    rw [hwN]
    exact mul_nonneg (mul_nonneg (by positivity) hsign) (mul_self_nonneg _)
  rw [abs_of_nonneg hpos] at ha
  rw [gradientLength_eq,ha]
  apply mul_left_cancel₀ hne
  rw [mixedNormal hn ho hf ht hr, ← hm]
  ring

variable {a b : Cn n → ℂ}

def fluxProduct (a b : Cn n → ℂ) (φ : Cn n → ℝ) (x : Cn n) : ℂ :=
  a x * conj (b x) * Real.exp (-φ x)

def fluxDeriv (a b : Cn n → ℂ) (φ : Cn n → ℝ) (v x : Cn n) : ℂ :=
  (fderiv ℝ a x v * conj (b x) + a x * conj (fderiv ℝ b x v) -
    a x * conj (b x) * (fderiv ℝ φ x v : ℂ)) * Real.exp (-φ x)

lemma fluxDiff {x : Cn n} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hp : DifferentiableAt ℝ φ x) (v : Cn n) :
    ∃ D : Cn n →L[ℝ] ℂ, HasFDerivAt (fluxProduct a b φ) D x ∧ D v = fluxDeriv a b φ v x := by
  have c := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hb.hasFDerivAt
  have d := Complex.ofRealCLM.hasFDerivAt.comp x hp.hasFDerivAt.neg.exp
  refine ⟨_,(ha.hasFDerivAt.mul c).mul d,?_⟩
  simp [fluxDeriv,Function.comp_def,Complex.real_smul]
  ring

lemma fluxInt (ho : IsOpen G) (hG : Bornology.IsBounded G) (ha : C1UpToClosure G a)
    (hb : C1UpToClosure G b) (hp : C1UpToClosure G φ) (v : Cn n) :
    IntegrableOn (fluxDeriv a b φ v) G := by
  obtain ⟨A,hA,eA⟩ := derivativeExtension ha v
  obtain ⟨B,hB,eB⟩ := derivativeExtension hb v
  obtain ⟨P,hP,eP⟩ := derivativeExtension hp v
  have hc : ContinuousOn (fun x => (A x * conj (b x) + a x * conj (B x) -
      a x * conj (b x) * (P x : ℂ)) * Real.exp (-φ x)) (closure G) := by
    have ca := ha.1
    have cb := hb.1
    have cp := hp.1
    fun_prop
  refine ((hc.integrableOn_compact hG.isCompact_closure).mono_set subset_closure).congr_fun
    ?_ ho.measurableSet
  intro x hx
  simp only [fluxDeriv,eA hx,eB hx,eP hx]

lemma fluxCalc {x : Cn n} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hp : DifferentiableAt ℝ φ x) (j : Fin n) :
    partialZBar j a x * conj (b x) * Real.exp (-φ x) +
      a x * conj (weightedD φ j b x) * Real.exp (-φ x) =
    (fluxDeriv a b φ (axisVector (.inl j)) x +
      Complex.I * fluxDeriv a b φ (axisVector (.inr j)) x) / 2 := by
  have d := Complex.ofRealCLM.differentiableAt.comp x hp
  change _ + a x * conj (partialZ j b x - partialZ j (Complex.ofRealCLM ∘ φ) x * b x) * _ = _
  simp only [partialZBar,partialZ,partialX,partialY,ha.lineDeriv_eq_fderiv,
    hb.lineDeriv_eq_fderiv,d.lineDeriv_eq_fderiv,
    fderiv_comp x Complex.ofRealCLM.differentiableAt hp,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,fluxDeriv,axisVector,
    Sum.elim_inl,Sum.elim_inr,map_sub,map_mul,map_div₀,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
  ring

lemma diffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Cn n → E}
    (ho : IsOpen G) (hf : C1UpToClosure G f) {x : Cn n} (hx : x ∈ G) :
    DifferentiableAt ℝ f x :=
  (hf.2.1.differentiableOn one_ne_zero x hx).differentiableAt (ho.mem_nhds hx)

lemma lowerOrder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Cn n → E}
    {k : WithTop ℕ∞} (hf : UpToClosure k G f) (hk : 1 ≤ k) : C1UpToClosure G f :=
  ⟨hf.1,hf.2.1.of_le hk,fun j h => hf.2.2 j (h.trans hk)⟩

lemma lhsInt (ho : IsOpen G) (hG : Bornology.IsBounded G) (ha : C1UpToClosure G a)
    (hb : C1UpToClosure G b) (hp : C1UpToClosure G φ) (j : Fin n) :
    IntegrableOn (fun x => partialZBar j a x * conj (b x) * Real.exp (-φ x)) G := by
  obtain ⟨X,hX,eX⟩ := derivativeExtension ha (Pi.single j 1)
  obtain ⟨Y,hY,eY⟩ := derivativeExtension ha (Pi.single j Complex.I)
  have hc : ContinuousOn (fun x => (X x + Complex.I * Y x) / 2 *
      conj (b x) * Real.exp (-φ x)) (closure G) := by
    have cb := hb.1
    have cp := hp.1
    fun_prop
  refine ((hc.integrableOn_compact hG.isCompact_closure).mono_set subset_closure).congr_fun
    ?_ ho.measurableSet
  intro x hx
  simp only [partialZBar,partialX,partialY,(diffAt ho ha hx).lineDeriv_eq_fderiv,eX hx,eY hx]

lemma faceCalc (ho : IsOpen G) (hf : OutwardFace G F) (ht : t ∈ F.source)
    (hr : IsDefiningFunction ∞ G r) (j : Fin n) (c : ℂ) :
    (normalComponent (axisVector (.inl j)) F t • c +
      Complex.I * (normalComponent (axisVector (.inr j)) F t • c)) / 2 =
    faceArea F t • (c * partialZBar j (fun x => (r x : ℂ)) (F.param t) /
      gradientLength r (F.param t)) := by
  obtain ⟨hz,hn,U,hu,hx,hd,he⟩ := hr.2 _ (hf.2.2.2.1 (mem_image_of_mem _ ht))
  have h1 := hd.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have h : DefinesBoundaryAt 1 G r (F.param t) := ⟨hz,hn,U,hu,hx,h1,he⟩
  have dr := (h1.differentiableOn one_ne_zero _ hx).differentiableAt (hu.mem_nhds hx)
  have d := Complex.ofRealCLM.differentiableAt.comp _ dr
  change _ = faceArea F t • (c * partialZBar j (Complex.ofRealCLM ∘ r) (F.param t) / _)
  simp only [normalFormula (Nat.zero_lt_of_lt j.isLt) ho hf ht h,partialZBar,partialX,partialY,
    d.lineDeriv_eq_fderiv,fderiv_comp _ Complex.ofRealCLM.differentiableAt dr,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    axisVector,Sum.elim_inl,Sum.elim_inr,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,
    div_eq_mul_inv]
  ring

theorem integrationByParts : Expected.integrationByParts := by
  intro n G r φ A hG hr hA hp2 j a b ha hb
  have ho := hr.1
  have hp := lowerOrder hp2 (by norm_num)
  have hn := Nat.zero_lt_of_lt j.isLt
  have hc : ContinuousOn (fluxProduct a b φ) (closure G) := by
    have ca := ha.1
    have cb := hb.1
    have cp := hp.1
    unfold fluxProduct
    fun_prop
  have hi := fluxInt ho hG.2.1 ha hb hp
  have he (i : Axis n) := coordinateIntegral hn ho hG.2.1 hA i hc (hi (axisVector i))
    (fun _ hx => fluxDiff (diffAt ho ha hx) (diffAt ho hb hx) (diffAt ho hp hx) _)
  let X := axisVector (.inl j)
  let Y := axisVector (.inr j)
  have hl := lhsInt ho hG.2.1 ha hb hp j
  have hd : IntegrableOn (fun x => a x * conj (weightedD φ j b x) * Real.exp (-φ x)) G := by
    refine IntegrableOn.congr_fun (((((hi X).add ((hi Y).const_mul Complex.I)).div_const 2).sub hl))
      ?_ ho.measurableSet
    intro x hx
    simp only [Pi.sub_apply,Pi.add_apply,X,Y,← fluxCalc (diffAt ho ha hx)
      (diffAt ho hb hx) (diffAt ho hp hx),add_sub_cancel_left]
  unfold lebesgueVolume surfaceIntegral
  rw [add_comm (-_),← sub_eq_add_neg,eq_sub_iff_add_eq,← integral_add hl hd]
  trans (∫ x in G, (fluxDeriv a b φ X x + Complex.I * fluxDeriv a b φ Y x) / 2)
  · exact setIntegral_congr_fun ho.measurableSet fun x hx => fluxCalc
      (diffAt ho ha hx) (diffAt ho hb hx) (diffAt ho hp hx) j
  rw [integral_div,integral_add (hi X) ((hi Y).const_mul _),integral_const_mul]
  unfold X Y
  rw [(he (.inl j)).2,(he (.inr j)).2,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul,← integral_add ((he (.inl j)).1 i)
    (((he (.inr j)).1 i).const_mul _),← integral_div]
  apply setIntegral_congr_fun (hA.1 i).1.measurableSet
  intro t ht
  dsimp only
  rw [faceCalc ho (hA.1 i) ht hr]
  simp only [fluxProduct,Complex.real_smul]
  ring

variable {q : ℕ}

lemma weightedFinite (hg : Bornology.IsBounded G)
    (hp : ContinuousOn φ (closure G)) : IsFiniteMeasure (weightedMeasure G φ) := by
  apply isFiniteMeasure_withDensity
  have hi : IntegrableOn (fun x => Real.exp (-φ x)) G volume :=
    (hp.neg.rexp.integrableOn_compact hg.isCompact_closure).mono_set subset_closure
  exact (lintegral_ofReal_ne_top_iff_integrable hi.1 (ae_of_all _ fun _ => (Real.exp_pos _).le)).2 hi

lemma fiberLp (ho : IsOpen G) (hg : Bornology.IsBounded G)
    (hp : ContinuousOn φ (closure G)) {v : Cn n → AntiFiber n q}
    (hv : ∀ I, ∃ f : Cn n → ℂ, ContinuousOn f (closure G) ∧ EqOn f (fun z => v z I) G) :
    MemLp v 2 (weightedMeasure G φ) := by
  choose f hf ef using hv
  let w := fun x => (WithLp.toLp 2 (fun I => f I x) : AntiFiber n q)
  have hw : ContinuousOn w (closure G) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : AntiIndex n q => ℂ)).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr hf)
  obtain ⟨C,hC⟩ := hg.isCompact_closure.exists_bound_of_continuousOn hw
  have := weightedFinite hg hp
  have hac : weightedMeasure G φ ≪ volume.restrict G := withDensity_absolutelyContinuous _ _
  have hae : w =ᵐ[weightedMeasure G φ] v := by
    filter_upwards [hac.ae_le (ae_restrict_mem ho.measurableSet)] with x hx
    ext I : 1
    exact ef I hx
  refine MemLp.ae_eq hae (MemLp.of_bound
    (((hw.mono subset_closure).aestronglyMeasurable ho.measurableSet).mono_ac hac) C ?_)
  filter_upwards [hac.ae_le (ae_restrict_mem ho.measurableSet)] with x hx
  exact hC x (subset_closure hx)

lemma Dextension (ho : IsOpen G) (hp : C1UpToClosure G φ)
    (ha : C1UpToClosure G a) (j : Fin n) (c : ℂ) :
    ∃ f : Cn n → ℂ, ContinuousOn f (closure G) ∧ EqOn f (weightedD φ j (fun x => c * a x)) G := by
  obtain ⟨X,hX,eX⟩ := derivativeExtension ha (Pi.single j 1)
  obtain ⟨Y,hY,eY⟩ := derivativeExtension ha (Pi.single j Complex.I)
  obtain ⟨P,hP,eP⟩ := derivativeExtension hp (Pi.single j 1)
  obtain ⟨Q,hQ,eQ⟩ := derivativeExtension hp (Pi.single j Complex.I)
  refine ⟨fun x => (c * X x - Complex.I * (c * Y x)) / 2 -
      ((P x : ℂ) - Complex.I * (Q x : ℂ)) / 2 * (c * a x), ?_, ?_⟩
  · have ca := ha.1
    fun_prop
  intro x hx
  have da := diffAt ho ha hx
  have dp := diffAt ho hp hx
  have d := Complex.ofRealCLM.differentiableAt.comp x dp
  change _ = partialZ j (fun y => c * a y) x - partialZ j (Complex.ofRealCLM ∘ φ) x * _
  simp only [partialZ,partialX,partialY,(da.const_mul c).lineDeriv_eq_fderiv,
    d.lineDeriv_eq_fderiv,fderiv_comp x Complex.ofRealCLM.differentiableAt dp,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    eX hx,eY hx,eP hx,eQ hx,fderiv_const_mul da,_root_.smul_apply,smul_eq_mul]

lemma signedExtension (ho : IsOpen G) (hp : C1UpToClosure G φ)
    {v : Cn n → AntiFiber n (q+1)} (hv : ∀ I, C1UpToClosure G (fun z => v z I))
    (J : AntiIndex n q) (j : Fin n) :
    ∃ f : Cn n → ℂ, ContinuousOn f (closure G) ∧
      EqOn f (weightedD φ j (fun z => signedCoeff j J (v z))) G := by
  unfold signedCoeff
  split
  next h =>
    refine ⟨0,continuousOn_const,?_⟩
    intro x hx
    simp [weightedD,partialZ,partialX,partialY,lineDeriv]
  next h =>
    let I : AntiIndex n (q+1) := ⟨insert j J.val, by
      rw [Finset.card_insert_of_notMem h,J.property]⟩
    exact Dextension ho hp (hv I) j ((-1 : ℂ) ^ (J.val.filter (· < j)).card)

lemma c1Lp (ho : IsOpen G) (hg : Bornology.IsBounded G) (hp : UpToClosure 2 G φ)
    {v : Cn n → AntiFiber n (q+1)} (hv : ∀ I, C1UpToClosure G (fun z => v z I)) :
    MemLp v 2 (weightedMeasure G φ) ∧ MemLp (formalAdjoint φ v) 2 (weightedMeasure G φ) := by
  refine ⟨fiberLp ho hg hp.1 (fun I => ⟨_,(hv I).1,fun _ _ => rfl⟩),fiberLp ho hg hp.1 ?_⟩
  intro J
  choose f hf ef using signedExtension ho (lowerOrder hp (by norm_num)) hv J
  refine ⟨fun z => -(∑ j, f j z), ?_, ?_⟩
  · fun_prop
  intro z hz
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ef j hz)

lemma smoothLp (ho : IsOpen G) (hg : Bornology.IsBounded G) (hp : UpToClosure 2 G φ)
    {v : Cn n → AntiFiber n (q+1)} (hv : ∀ I, UpToClosure ∞ G (fun z => v z I)) :
    MemLp v 2 (weightedMeasure G φ) ∧ MemLp (formalAdjoint φ v) 2 (weightedMeasure G φ) :=
  c1Lp ho hg hp (fun I => lowerOrder (hv I) (by simp))

open TopologicalSpace
variable {Ω : Opens (Cn n)}

lemma adjointPairing {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →ₗ.[ℂ] F) (hd : Dense (T.domain : Set E)) (v : F) (d : E) :
    (∃ h : v ∈ T.adjoint.domain, T.adjoint ⟨v,h⟩ = d) ↔
    ∀ u w, (u,w) ∈ T.graph → inner ℂ d u = inner ℂ v w := by
  constructor
  · rintro ⟨h,rfl⟩ u w hw
    rw [LinearPMap.mem_graph_iff] at hw
    obtain ⟨x,rfl,rfl⟩ := (show ∃ x : T.domain, (x : E) = u ∧ T x = w from hw)
    exact LinearPMap.adjoint_isFormalAdjoint hd ⟨v,h⟩ x
  · intro h
    have ht (x : T.domain) : inner ℂ d (x : E) = inner ℂ v (T x) :=
      h x (T x) (by rw [LinearPMap.mem_graph_iff]; exact ⟨x,rfl,rfl⟩)
    exact ⟨LinearPMap.mem_adjoint_domain_of_exists (T := T) v ⟨d,ht⟩,
      LinearPMap.adjoint_apply_eq hd _ ht⟩


open private z_mul from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Collar

lemma cutoffPartial {x : Cn n} {κ : ℝ → ℝ} {c : ℝ}
    (hr : DifferentiableAt ℝ r x) (hk : HasDerivAt κ c (r x)) (j : Fin n) :
    partialZ j (fun y => (κ (r y) : ℂ)) x =
      (c : ℂ) * partialZ j (fun y => (r y : ℂ)) x := by
  have h := hk.comp_hasFDerivAt x hr.hasFDerivAt
  have d := Complex.ofRealCLM.hasFDerivAt.comp x h
  have e := Complex.ofRealCLM.hasFDerivAt.comp x hr.hasFDerivAt
  change partialZ j (Complex.ofRealCLM ∘ κ ∘ r) x = _ * partialZ j (Complex.ofRealCLM ∘ r) x
  simp only [partialZ,partialX,partialY,d.differentiableAt.lineDeriv_eq_fderiv,
    e.differentiableAt.lineDeriv_eq_fderiv,d.fderiv,e.fderiv,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,_root_.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

lemma cutoffFormula {x : Cn n} {κ : ℝ → ℝ} {c : ℝ}
    (hr : DifferentiableAt ℝ r x) (hk : HasDerivAt κ c (r x))
    {v : Cn n → AntiFiber n (q+1)}
    (hv : ∀ I, DifferentiableAt ℝ (fun z => v z I) x) (J : AntiIndex n q) :
    formalAdjoint φ (fun z => (κ (r z) : ℂ) • v z) x J =
      (κ (r x) : ℂ) * formalAdjoint φ v x J -
      (c : ℂ) * ∑ j, partialZ j (fun y => (r y : ℂ)) x * signedCoeff j J (v x) := by
  have ds (j : Fin n) : DifferentiableAt ℝ (fun z => signedCoeff j J (v z)) x := by
    unfold signedCoeff
    split
    · exact differentiableAt_const _
    next h =>
      let I : AntiIndex n (q+1) := ⟨insert j J.val, by
        rw [Finset.card_insert_of_notMem h,J.property]⟩
      exact (hv I).const_mul ((-1 : ℂ) ^ (J.val.filter (· < j)).card)
  have dk : DifferentiableAt ℝ (fun z => (κ (r z) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (hk.comp_hasFDerivAt x hr.hasFDerivAt).differentiableAt
  simp only [formalAdjoint,WithLp.ofLp_toLp,map_smul,smul_eq_mul,mul_neg,Finset.mul_sum,
    sub_eq_add_neg,← neg_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [weightedD,weightedD,z_mul j dk (ds j),cutoffPartial hr hk]
  ring

def AdjointPair {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →ₗ.[ℂ] F) (v : F) (d : E) : Prop :=
  ∃ h : v ∈ T.adjoint.domain, T.adjoint ⟨v,h⟩ = d

lemma pairingOfGraphEq {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →ₗ.[ℂ] F) (g : Submodule ℂ (E × F)) (hg : T.graph = g)
    (hd : Dense (T.domain : Set E)) (v : F) (d : E) :
    AdjointPair T v d ↔ ∀ u w, (u,w) ∈ g → inner ℂ d u = inner ℂ v w := by
  subst g
  exact adjointPairing T hd v d

/-- Estimate along an inward collar segment. Only the interior derivative
is used. The endpoint at parameter zero only requires continuity. -/
lemma collarSegment {S : Set (Cn n)} {p w : Cn n} {s C : ℝ} (hs : s ≤ 0)
    (hin : ∀ t ∈ Ico s 0, p + t • w ∈ G ∩ S)
    (hp : p ∈ S) (ha : ContinuousOn a (S)) (hz : a p = 0)
    (hd : ∀ x ∈ G ∩ S, DifferentiableAt ℝ a x)
    (hb : ∀ t ∈ Ico s 0, ‖fderiv ℝ a (p + t • w) w‖ ≤ C) :
    ‖a (p + s • w)‖ ≤ C * |s| := by
  let l := fun t : ℝ => p + t • w
  have hm : MapsTo l (Icc s 0) S := by
    intro t ht
    rcases ht.2.eq_or_lt with h|h
    · simpa [l,h] using hp
    exact (hin t ⟨ht.1,h⟩).2
  have hc := ha.comp (show ContinuousOn l (Icc s 0) by unfold l; fun_prop) hm
  have he (t : ℝ) (ht : t ∈ Ico s 0) :
      HasDerivWithinAt (a ∘ l) (fderiv ℝ a (l t) w) (Ici t) t := by
    have hl : HasDerivAt l w t := by
      simpa [l] using ((hasDerivAt_id' t).smul_const w).const_add p
    exact ((hd _ (hin t ht)).hasFDerivAt.comp_hasDerivAt t hl).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hc he hb 0 (right_mem_Icc.mpr hs)
  simpa [l,hz,abs_of_nonpos hs] using h

variable {R : ℝ} {N P : Cn n → Cn n} {δ : Cn n → ℝ}

lemma collarBound (hg : Bornology.IsBounded G) (hR : 0 < R)
    (h : NormalCoordinates G R N P δ)
    (ha : ContinuousOn a (closure G ∩ Tube G R))
    (hz : ∀ p ∈ frontier G, a p = 0)
    {D : Cn n → Cn n →L[ℝ] ℂ}
    (hc : ContinuousOn D (closure G ∩ Tube G R))
    (hd : ∀ x ∈ G, x ∈ Tube G R → HasFDerivAt a (D x) x) :
    ∃ C : ℝ, ∀ x ∈ G, x ∈ Tube G R → |δ x| ≤ R/2 → ‖a x‖ ≤ C * |δ x| := by
  let K := frontier G ×ˢ Icc (-(R/2)) 0
  let L := fun y : Cn n × ℝ => y.1 + y.2 • N y.1
  have hk : IsCompact K :=
    (hg.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod isCompact_Icc
  have hn : ContinuousOn N (frontier G) :=
    fun p hp => (h.2.1 p hp).1.continuousAt.continuousWithinAt
  have hn' : ContinuousOn (fun y : Cn n × ℝ => N y.1) K :=
    hn.comp continuousOn_fst (fun _ hy => hy.1)
  have hl : ContinuousOn L K := continuousOn_fst.add (continuousOn_snd.smul hn')
  have e (y : Cn n × ℝ) (hy : y ∈ K) : L y ∈ Tube G R ∧ δ (L y) = y.2 := by
    have he := (h.2.1 _ hy.1).2.2 y.2 (abs_lt.mpr (by
      have := hy.2.1
      have := hy.2.2
      constructor <;> linarith))
    exact ⟨he.1,he.2.2⟩
  have inside (y : Cn n × ℝ) (hy : y ∈ K) (hy' : y.2 < 0) : L y ∈ G := by
    rw [(h.2.2 _ (e y hy).1).2.2.2.2.2.1,(e y hy).2]
    exact hy'
  have hm : MapsTo L K (closure G ∩ Tube G R) := by
    intro y hy
    refine ⟨?_,(e y hy).1⟩
    rcases hy.2.2.eq_or_lt with he|he
    · simpa [L,he] using (frontier_subset_closure hy.1 : y.1 ∈ closure G)
    exact subset_closure (inside y hy he)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn ((hc.comp hl hm).clm_apply hn')
  refine ⟨C,fun x hx ht hs => ?_⟩
  obtain ⟨_,_,hp,_,eq,hi,_⟩ := h.2.2 x ht
  have hs' := (hi.mp hx).le
  have hk' (t : ℝ) (ht' : t ∈ Ico (δ x) 0) : (P x,t) ∈ K :=
    ⟨hp,(abs_le.mp hs).1.trans ht'.1,ht'.2.le⟩
  conv_lhs => rw [eq]
  apply collarSegment (G := G) hs' _ _ ha (hz _ hp)
    (fun z hz => (hd z hz.1 hz.2.2).differentiableAt)
  · intro t ht'
    rw [(hd _ (inside _ (hk' t ht') ht'.2) (e _ (hk' t ht')).1).fderiv]
    exact hC _ (hk' t ht')
  · intro t ht'
    have hh := inside _ (hk' t ht') ht'.2
    exact ⟨hh,subset_closure hh,(e _ (hk' t ht')).1⟩
  · exact ⟨frontier_subset_closure hp,P x,hp,by simpa [dist_eq] using hR⟩

lemma partialRegular {x : Cn n} (h : ContDiffAt ℝ 3 δ x) (j : Fin n) :
    ContDiffAt ℝ 1 (partialZ j (fun y => (δ y : ℂ))) x := by
  let f := Complex.ofRealCLM ∘ δ
  have hf : ContDiffAt ℝ 3 f x := Complex.ofRealCLM.contDiff.contDiffAt.comp x h
  have e (v : Cn n) : ContDiffAt ℝ 1 (fun z => lineDeriv ℝ f z v) x := by
    have hd : ContDiffAt ℝ 1 (fun z => fderiv ℝ f z v) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    apply hd.congr_of_eventuallyEq
    filter_upwards [hf.eventually (by simp)] with y hy
    exact (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  change ContDiffAt ℝ 1 (partialZ j f) x
  unfold partialZ partialX partialY
  simp only [div_eq_mul_inv]
  exact ((e (Pi.single j 1)).sub (contDiffAt_const.mul (e (Pi.single j Complex.I)))).mul
    contDiffAt_const

lemma signedData (ho : IsOpen G) {v : Cn n → AntiFiber n (q+1)}
    (hv : ∀ I, UpToClosure ∞ G (fun z => v z I)) (J : AntiIndex n q) (j : Fin n) :
    ContinuousOn (fun z => signedCoeff j J (v z)) (closure G) ∧
    ∃ D : Cn n → Cn n →L[ℝ] ℂ, ContinuousOn D (closure G) ∧
      ∀ x ∈ G, HasFDerivAt (fun z => signedCoeff j J (v z)) (D x) x := by
  unfold signedCoeff
  split
  · exact ⟨continuousOn_const,0,continuousOn_const,fun _ _ => hasFDerivAt_const _ _⟩
  next h =>
    let I : AntiIndex n (q+1) := ⟨insert j J.val, by
      rw [Finset.card_insert_of_notMem h,J.property]⟩
    let c := (-1 : ℂ) ^ (J.val.filter (· < j)).card
    obtain ⟨A,hA,eA⟩ := (hv I).2.2 1 (by simp)
    let L := continuousMultilinearCurryFin1 ℝ (Cn n) ℂ
    refine ⟨continuousOn_const.mul (hv I).1, fun x => c • L (A x),
      (continuousOn_const (c := c)).smul (L.continuous.comp_continuousOn hA), ?_⟩
    intro x hx
    have he : L (A x) = fderiv ℝ (fun z => v z I) x := by
      ext w : 1
      simp only [eA hx,L,continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
      rfl
    dsimp only
    rw [he]
    exact (diffAt ho (lowerOrder (hv I) (by simp)) hx).hasFDerivAt.const_mul c

lemma contractionBound (ho : IsOpen G) (hg : Bornology.IsBounded G) (hR : 0 < R)
    (h : NormalCoordinates G R N P δ) {v : Cn n → AntiFiber n (q+1)}
    (hv : ∀ I, UpToClosure ∞ G (fun z => v z I)) (hz : adjointBoundary G δ v)
    (J : AntiIndex n q) :
    ∃ C : ℝ, ∀ x ∈ G, x ∈ Tube G R → |δ x| ≤ R/2 →
      ‖∑ j, partialZ j (fun y => (δ y : ℂ)) x * signedCoeff j J (v x)‖ ≤ C * |δ x| := by
  let a := fun j => partialZ j (fun y => (δ y : ℂ))
  let b := fun j z => signedCoeff j J (v z)
  let S := closure G ∩ Tube G R
  have e (j) (x : Cn n) (hx : x ∈ S) : ContDiffAt ℝ 1 (a j) x :=
    partialRegular (h.2.2 x hx.2).2.1 j
  have ca (j) : ContinuousOn (a j) S := fun x hx => (e j x hx).continuousAt.continuousWithinAt
  have da (j) : ContinuousOn (fderiv ℝ (a j)) S :=
    fun x hx => ((e j x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have cb (j) : ContinuousOn (b j) S := (signedData ho hv J j).1.mono inter_subset_left
  choose D hD dD using fun j => (signedData ho hv J j).2
  have cd (j) : ContinuousOn (D j) S := (hD j).mono inter_subset_left
  refine collarBound (a := fun x => ∑ j, a j x * b j x) hg hR h ?_ (fun p hp => hz p hp J)
    (D := fun x => ∑ j, (a j x • D j x + b j x • fderiv ℝ (a j) x)) ?_ ?_
  · change ContinuousOn _ S
    fun_prop
  · change ContinuousOn _ S
    fun_prop
  · intro x hx ht
    apply HasFDerivAt.fun_sum
    intro j _
    exact ((e j x ⟨subset_closure hx,ht⟩).differentiableAt one_ne_zero).hasFDerivAt.mul
      (dD j x hx)

lemma regularDefining (hr : IsDefiningFunction ∞ G r) : RegularDefining G r := by
  intro p hp
  obtain ⟨hz,hn,U,hu,hpU,hd,he⟩ := hr.2 p hp
  have hc := (hd.contDiffAt (hu.mem_nhds hpU)).of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)
  refine ⟨hc,hn,hz,?_⟩
  filter_upwards [hu.mem_nhds hpU,(hc.continuousAt_fderiv (by norm_num)).eventually
    (isOpen_ne.mem_nhds hn)] with x hx hne
  refine ⟨he x hx,fun h => (hr.2 x h).1,fun h => ⟨?_,?_⟩⟩
  · by_contra hcl
    have hm : IsLocalMin r x := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl,hu.mem_nhds hx] with y hy hyU
      rw [h,← not_lt,← he y hyU]
      exact fun hyG => hy (subset_closure hyG)
    exact hne hm.fderiv_eq_zero
  · rw [hr.1.interior_eq,he x hx,h]
    exact lt_irrefl _

lemma boundaryCollar (hG : SmoothBoundedDomain G) (hr : IsDefiningFunction ∞ G r) :
    ∃ R N P δ, 0 < R ∧ NormalCoordinates G R N P δ ∧
      ∀ (v : Cn n → AntiFiber n (q+1)), adjointBoundary G r v ↔ adjointBoundary G δ v := by
  obtain ⟨s,m,p,d,_,hs,hc,_,he⟩ := exists_collar G r hG.1 hG.2.1 (regularDefining hr)
  refine ⟨s,m,p,d,hs,hc,fun v => ?_⟩
  unfold adjointBoundary
  exact forall_congr' fun z => forall_congr' fun hz => forall_congr' fun J =>
    (he z hz (fun j => signedCoeff j J (v z))).1

/-- The derivative of the rescaled cutoff may grow like the inverse strip
width. The contraction compensates for this growth uniformly. -/
lemma stripBound (ho : IsOpen G) (hg : Bornology.IsBounded G) (hR : 0 < R)
    (h : NormalCoordinates G R N P δ) {v : Cn n → AntiFiber n (q+1)}
    (hv : ∀ I, UpToClosure ∞ G (fun z => v z I)) (hz : adjointBoundary G δ v)
    (J : AntiIndex n q) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℝ, ∀ (ε : ℝ), 0 < ε → 2 * ε ≤ R/2 →
    ∀ (x : Cn n), x ∈ G → x ∈ Tube G R → |δ x| ≤ 2 * ε →
    ∀ (κ : ℝ → ℝ) (c : ℝ), HasDerivAt κ c (δ x) → |c| ≤ B / ε →
    ‖formalAdjoint φ (fun z => (κ (δ z) : ℂ) • v z) x J -
      (κ (δ x) : ℂ) * formalAdjoint φ v x J‖ ≤ K := by
  obtain ⟨C,hC⟩ := contractionBound ho hg hR h hv hz J
  refine ⟨B * |C| * 2,fun ε he her x hx ht hs κ c hk hc => ?_⟩
  rw [cutoffFormula ((h.2.2 x ht).2.1.differentiableAt (by norm_num)) hk
    (fun I => diffAt ho (lowerOrder (hv I) (by simp)) hx),sub_right_comm,sub_self,
    zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h' := (hC x hx ht (hs.trans her)).trans
    (mul_le_mul (le_abs_self C) hs (abs_nonneg _) (abs_nonneg _))
  exact (mul_le_mul hc h' (norm_nonneg _) (div_nonneg hB he.le)).trans
    (by field_simp; exact le_of_eq (by ring))


section Limits
variable {α E F : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Eventual pointwise agreement in the interior and a uniform bound on
the additional term suffice to pass the adjoint pairing to the limit. -/
def CutoffApprox (μ : Measure α) (f : α → E) (g : ℕ → α → E) : Prop :=
  (∀ k, AEStronglyMeasurable (g k) μ) ∧
  (∃ C : ℝ, ∀ k, ∀ᵐ x ∂μ, ‖g k x‖ ≤ ‖f x‖ + C) ∧
  ∀ᵐ x ∂μ, ∀ᶠ k in atTop, g k x = f x

lemma pairingLimit [IsFiniteMeasure μ] {f : α → E} {g : ℕ → α → E}
    (hf : MemLp f 2 μ) (hg : CutoffApprox μ f g) (u : Lp E 2 μ) :
    Tendsto (fun k => ∫ x, inner ℂ (g k x) (u x) ∂μ) atTop
      (𝓝 (inner ℂ (hf.toLp f) u)) := by
  obtain ⟨hm,⟨C,hC⟩,he⟩ := hg
  have eq : inner ℂ (hf.toLp f) u = ∫ x, inner ℂ (f x) (u x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  rw [eq]
  refine tendsto_integral_of_dominated_convergence (fun x => (‖f x‖ + C) * ‖u x‖)
    (fun k => (hm k).inner (Lp.aestronglyMeasurable u)) ?_ ?_ ?_
  · exact (hf.norm.add (memLp_const C)).integrable_mul (Lp.memLp u).norm
  · intro k
    filter_upwards [hC k] with x hx
    exact (norm_inner_le_norm (g k x) (u x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  · filter_upwards [he] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with k hk
    rw [hk]

lemma pairingOfCutoffs [IsFiniteMeasure μ]
    {f : α → E} {g : ℕ → α → E} {v : α → F} {w : ℕ → α → F}
    (hf : MemLp f 2 μ) (hg : CutoffApprox μ f g)
    (hv : MemLp v 2 μ) (hw : CutoffApprox μ v w)
    (u : Lp E 2 μ) (b : Lp F 2 μ)
    (he : ∀ k, (∫ x, inner ℂ (g k x) (u x) ∂μ) =
      ∫ x, inner ℂ (w k x) (b x) ∂μ) :
    inner ℂ (hf.toLp f) u = inner ℂ (hv.toLp v) b :=
  tendsto_nhds_unique ((pairingLimit hf hg u).congr (fun k => he k)) (pairingLimit hv hw b)

end Limits
section

def profile (ε s : ℝ) := Real.smoothTransition (-s / ε - 1)

lemma profileBound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ s : ℝ, |s| ≤ 2 * ε → s ≤ 0 →
      ∃ c : ℝ, HasDerivAt (profile ε) c s ∧ |c| ≤ B / ε := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv le_rfl).continuousOn
  refine ⟨|C|,abs_nonneg _,fun ε he s hs h => ?_⟩
  have hm : -s / ε - 1 ∈ Icc (-1 : ℝ) 1 := by
    have h1 : 0 ≤ -s / ε := div_nonneg (neg_nonneg.mpr h) he.le
    have h2 : -s / ε ≤ 2 := (div_le_iff₀ he).mpr ((neg_le_abs s).trans hs)
    constructor <;> linarith
  have hd := ((hasDerivAt_id' s).neg.div_const ε).sub_const 1
  refine ⟨_, ((hc.differentiable one_ne_zero _).hasDerivAt.comp s hd),?_⟩
  rw [abs_mul,abs_div,abs_neg,abs_one,abs_of_pos he,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right ((hC _ hm).trans (le_abs_self _)) he.le

open Classical in
def trim (G : Set (Cn n)) (δ : Cn n → ℝ) (R ε : ℝ)
    (v : Cn n → AntiFiber n q) (z : Cn n) : AntiFiber n q :=
  if z ∈ G then if z ∈ Tube G R then (profile ε (δ z) : ℂ) • v z else v z else 0

variable {v : Cn n → AntiFiber n q} {x : Cn n}

lemma trimTube (ho : IsOpen G) (h : NormalCoordinates G R N P δ)
    (hx : x ∈ G) (ht : x ∈ Tube G R) :
    trim G δ R ε v =ᶠ[𝓝 x] fun z => (profile ε (δ z) : ℂ) • v z := by
  filter_upwards [ho.mem_nhds hx,h.1.mem_nhds ht] with z hz ht'
  simp only [trim,ite_eq_left hz,ite_eq_left ht']

lemma trimBound (x : Cn n) :
    ‖trim G δ R ε v x‖ ≤ ‖v x‖ := by
  unfold trim
  split
  · split
    · rw [profile,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    exact le_rfl
  simp

lemma trimAway (ho : IsOpen G) (hg : Bornology.IsBounded G)
    (h : NormalCoordinates G R N P δ) (he : 0 < ε) (her : 2 * ε < R)
    (hx : x ∈ G) (ha : x ∈ Tube G R → 2 * ε < |δ x|) :
    trim G δ R ε v =ᶠ[𝓝 x] v := by
  let K := frontier G ×ˢ Icc (-(2 * ε)) 0
  let L := fun y : Cn n × ℝ => y.1 + y.2 • N y.1
  have hk : IsCompact K :=
    (hg.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod isCompact_Icc
  have hn : ContinuousOn N (frontier G) :=
    fun p hp => (h.2.1 p hp).1.continuousAt.continuousWithinAt
  have hn' : ContinuousOn (fun y : Cn n × ℝ => N y.1) K :=
    hn.comp continuousOn_fst (fun _ hy => hy.1)
  have hl : ContinuousOn L K := continuousOn_fst.add (continuousOn_snd.smul hn')
  have hnot : x ∉ L '' K := by
    rintro ⟨y,hy,rfl⟩
    have hs : |y.2| ≤ 2 * ε := abs_le.mpr ⟨hy.2.1,hy.2.2.trans (by positivity)⟩
    have e := (h.2.1 _ hy.1).2.2 y.2 (hs.trans_lt her)
    exact (ha e.1).not_ge (by simpa only [L,e.2.2] using hs)
  filter_upwards [ho.mem_nhds hx,(hk.image_of_continuousOn hl).isClosed.isOpen_compl.mem_nhds hnot]
    with z hz hzn
  simp only [trim,ite_eq_left hz]
  split
  next ht =>
    obtain ⟨_,_,hp,_,hz',hi,_⟩ := h.2.2 z ht
    have hnz := hi.mp hz
    have hs : -(2 * ε) > δ z := by
      by_contra! hn
      exact hzn ⟨(P z,δ z),⟨hp,hn,hnz.le⟩,hz'.symm⟩
    have hu : 1 ≤ -δ z / ε - 1 := by
      rw [le_sub_iff_add_le,le_div_iff₀ he]
      linarith
    rw [profile,Real.smoothTransition.one_of_one_le hu,Complex.ofReal_one,one_smul]
  rfl

lemma trimSupport (ho : IsOpen G) (hg : Bornology.IsBounded G)
    (h : NormalCoordinates G R N P δ) (he : 0 < ε) (her : 2 * ε < R) :
    HasCompactSupport (trim G δ R ε v) ∧ tsupport (trim G δ R ε v) ⊆ G := by
  have hc : tsupport (trim G δ R ε v) ⊆ closure G := by
    apply closure_mono
    intro z hz
    by_contra hz'
    exact hz (by simp [trim,hz'])
  refine ⟨hg.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) hc, ?_⟩
  intro z hz
  by_contra hz'
  have hf : z ∈ frontier G := ⟨hc hz,by rwa [ho.interior_eq]⟩
  have e := (h.2.1 z hf).2.2 0 (by rw [abs_zero]; linarith)
  simp only [zero_smul,add_zero] at e
  have hd := (h.2.2 z e.1).2.1.continuousAt
  have ht : -ε < δ z := by rw [e.2.2]; linarith
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  filter_upwards [h.1.mem_nhds e.1,hd.eventually (lt_mem_nhds ht)] with y hy hl
  have hle : -δ y / ε - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ he).mpr
    (by change -ε < δ y at hl; linarith))
  simp [trim,hy,profile,hle]

lemma trimRegular (ho : IsOpen G) (hg : Bornology.IsBounded G)
    (h : NormalCoordinates G R N P δ) (he : 0 < ε) (her : 2 * ε < R)
    (hv : ∀ I, UpToClosure ∞ G (fun z => v z I)) (I : AntiIndex n q) :
    ContDiff ℝ 1 (fun z => trim G δ R ε v z I) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ G
  · have d := ((hv I).2.1.contDiffAt (ho.mem_nhds hx)).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    by_cases ht : x ∈ Tube G R
    · have dp : ContDiff ℝ 1 (profile ε) := by unfold profile; fun_prop
      have dk := dp.contDiffAt.comp x ((h.2.2 x ht).2.1.of_le (by norm_num))
      apply ((Complex.ofRealCLM.contDiff.contDiffAt.comp x dk).mul d).congr_of_eventuallyEq
      filter_upwards [trimTube (ε := ε) (v := v) ho h hx ht] with y hy
      rw [hy]; rfl
    apply d.congr_of_eventuallyEq
    filter_upwards [trimAway (v := v) ho hg h he her hx (by simp [ht])] with y hy
    rw [hy]
  · have hs := mt (fun e => (trimSupport (v := v) ho hg h he her).2 e) hx
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
    rw [hy]; rfl

lemma formalCongr {v w : Cn n → AntiFiber n (q+1)} (he : v =ᶠ[𝓝 x] w) :
    formalAdjoint φ v x = formalAdjoint φ w x := by
  ext J : 1
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro j _
  have eq : (fun z => signedCoeff j J (v z)) =ᶠ[𝓝 x] fun z => signedCoeff j J (w z) :=
    he.mono fun z hz => congrArg (signedCoeff j J) hz
  simp only [weightedD,partialZ,partialX,partialY,eq.lineDeriv_eq (𝕜 := ℝ),he.eq_of_nhds]

section TrimEstimates
variable {w : Cn n → AntiFiber n (q+1)}

lemma trimLp (ho : IsOpen G) (hg : Bornology.IsBounded G) (hp : UpToClosure 2 G φ)
    (h : NormalCoordinates G R N P δ) (he : 0 < ε) (her : 2 * ε < R)
    (hw : ∀ I, UpToClosure ∞ G (fun z => w z I)) :
    MemLp (trim G δ R ε w) 2 (weightedMeasure G φ) ∧
    MemLp (formalAdjoint φ (trim G δ R ε w)) 2 (weightedMeasure G φ) := by
  apply c1Lp ho hg hp
  intro I
  have c := trimRegular ho hg h he her hw I
  exact ⟨c.continuous.continuousOn,c.contDiffOn,fun j hj =>
    ⟨_,(c.continuous_iteratedFDeriv hj).continuousOn,fun _ _ => rfl⟩⟩

lemma trimError (ho : IsOpen G) (hg : Bornology.IsBounded G) (hR : 0 < R)
    (h : NormalCoordinates G R N P δ)
    (hw : ∀ I, UpToClosure ∞ G (fun z => w z I)) (hz : adjointBoundary G δ w) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → 2 * ε ≤ R/2 →
      ∀ x ∈ G, ‖formalAdjoint φ (trim G δ R ε w) x‖ ≤ ‖formalAdjoint φ w x‖ + C := by
  obtain ⟨B,hB,dB⟩ := profileBound
  choose K hK using fun J => stripBound (φ := φ) ho hg hR h hw hz J hB
  refine ⟨Real.sqrt (∑ J, K J ^ 2),fun ε he her x hx => ?_⟩
  by_cases ht : x ∈ Tube G R ∧ |δ x| ≤ 2 * ε
  · have hi := (h.2.2 x ht.1).2.2.2.2.2.1.mp hx
    obtain ⟨c,hc,hc'⟩ := dB ε he (δ x) ht.2 hi.le
    rw [formalCongr (trimTube ho h hx ht.1)]
    let f := formalAdjoint φ (fun z => (profile ε (δ z) : ℂ) • w z) x
    let d := (profile ε (δ x) : ℂ) • formalAdjoint φ w x
    have hd : ‖d‖ ≤ ‖formalAdjoint φ w x‖ := by
      unfold d profile
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    have hfd : ‖f‖ ≤ ‖d‖ + ‖f - d‖ := by simpa using norm_add_le d (f - d)
    refine hfd.trans (add_le_add hd ?_)
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro J _
    exact pow_le_pow_left₀ (norm_nonneg _) (hK J ε he her x hx ht.1 ht.2 _ _ hc hc') 2
  · have ha : x ∈ Tube G R → 2 * ε < |δ x| := fun hx' => lt_of_not_ge fun hl => ht ⟨hx',hl⟩
    rw [formalCongr (trimAway ho hg h he (by linarith) hx ha)]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

lemma trimEventually (ho : IsOpen G) (hg : Bornology.IsBounded G)
    (h : NormalCoordinates G R N P δ) {e : ℕ → ℝ}
    (he : ∀ k, 0 < e k) (her : ∀ k, 2 * e k < R) (hl : Tendsto e atTop (𝓝 0))
    (hx : x ∈ G) : ∀ᶠ k in atTop, trim G δ R (e k) v =ᶠ[𝓝 x] v := by
  by_cases ht : x ∈ Tube G R
  · have hi := (h.2.2 x ht).2.2.2.2.2.1.mp hx
    have ha : 2 * (0 : ℝ) < |δ x| := by rw [mul_zero]; exact abs_pos.mpr hi.ne
    filter_upwards [(hl.const_mul 2).eventually (gt_mem_nhds ha)] with k hk
    exact trimAway ho hg h (he k) (her k) hx (fun _ => hk)
  exact Eventually.of_forall fun k => trimAway ho hg h (he k) (her k) hx (by simp [ht])

lemma interiorApproximation (ho : IsOpen G) (hg : Bornology.IsBounded G)
    (hp : UpToClosure 2 G φ) (hr : IsDefiningFunction ∞ G r) (hG : SmoothBoundedDomain G)
    (hw : ∀ I, UpToClosure ∞ G (fun z => w z I)) (hz : adjointBoundary G r w) :
    ∃ u : ℕ → Cn n → AntiFiber n (q+1),
      (∀ k, HasCompactSupport (u k) ∧ tsupport (u k) ⊆ G ∧
        ∀ I, ContDiff ℝ 1 (fun z => u k z I)) ∧
      CutoffApprox (weightedMeasure G φ) w u ∧
      CutoffApprox (weightedMeasure G φ) (formalAdjoint φ w) (fun k => formalAdjoint φ (u k)) := by
  obtain ⟨s,m,p,d,hs,hc,heq⟩ := boundaryCollar (q := q) hG hr
  let e := fun k : ℕ => (s/4) / ((k+1 : ℕ) : ℝ)
  have he (k) : 0 < e k := by unfold e; positivity
  have her (k) : 2 * e k ≤ s/2 := by
    have hl : 1 ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hle : e k ≤ s/4 := div_le_self (by positivity) hl
    linarith
  have he' (k) : 2 * e k < s := by linarith [her k]
  have hl : Tendsto e atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat (s/4))
  have hm : ∀ᵐ x ∂weightedMeasure G φ, x ∈ G :=
    (show weightedMeasure G φ ≪ volume.restrict G from withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem ho.measurableSet)
  have ev {x : Cn n} := trimEventually (x := x) (v := w) ho hg hc he he' hl
  have lp (k) := trimLp ho hg hp hc (he k) (he' k) hw
  obtain ⟨C,hC⟩ := trimError (φ := φ) ho hg hs hc hw ((heq w).mp hz)
  refine ⟨fun k => trim G d s (e k) w, fun k => ?_, ⟨fun k => (lp k).1.aestronglyMeasurable,
    ⟨0,fun k => ?_⟩,?_⟩, ⟨fun k => (lp k).2.aestronglyMeasurable,⟨C,fun k => ?_⟩,?_⟩⟩
  · have hu := trimSupport (v := w) ho hg hc (he k) (he' k)
    exact ⟨hu.1,hu.2,trimRegular ho hg hc (he k) (he' k) hw⟩
  · exact ae_of_all _ fun x => (trimBound _).trans (le_of_eq (add_zero _).symm)
  · filter_upwards [hm] with x hx
    exact (ev hx).mono fun k hk => hk.eq_of_nhds
  · filter_upwards [hm] with x hx using hC (e k) (he k) (her k) x hx
  · filter_upwards [hm] with x hx
    exact (ev hx).mono fun k hk => formalCongr hk
end TrimEstimates

def InteriorPairing (Ω : Opens (Cn n)) (φ : Cn n → ℝ) (q : ℕ) : Prop :=
  ∀ (w : Cn n → AntiFiber n (q+1)), HasCompactSupport w → tsupport w ⊆ Ω →
    (∀ I, ContDiff ℝ 1 (fun z => w z I)) →
    ∀ (u : WeightedL2 Ω φ q) (b : WeightedL2 Ω φ (q+1)), (u,b) ∈ maximalGraph Ω φ q →
    (∫ z, inner ℂ (formalAdjoint φ w z) (u z) ∂weightedMeasure Ω φ) =
    (∫ z, inner ℂ (w z) (b z) ∂weightedMeasure Ω φ)

lemma smoothPairing (hG : SmoothBoundedDomain (n := n) Ω) (hr : IsDefiningFunction ∞ Ω r)
    (hp : UpToClosure 2 Ω φ) (hint : InteriorPairing Ω φ q)
    {w : Cn n → AntiFiber n (q+1)} (hw : ∀ I, UpToClosure ∞ Ω (fun z => w z I))
    (hz : adjointBoundary Ω r w)
    (hv : MemLp w 2 (weightedMeasure Ω φ)) (hd : MemLp (formalAdjoint φ w) 2 (weightedMeasure Ω φ))
    (u : WeightedL2 Ω φ q) (b : WeightedL2 Ω φ (q+1)) (hub : (u,b) ∈ maximalGraph Ω φ q) :
    inner ℂ (hd.toLp _) u = inner ℂ (hv.toLp _) b := by
  obtain ⟨v,hv',h1,h2⟩ := interiorApproximation Ω.isOpen hG.2.1 hp hr hG hw hz
  have := weightedFinite hG.2.1 hp.1
  exact pairingOfCutoffs hd h2 hv h1 u b fun k =>
    hint _ (hv' k).1 (hv' k).2.1 (hv' k).2.2 u b hub

section Approximation
open Metric ContinuousLinearMap
open scoped Convolution Pointwise

lemma smoothKernel (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ ρ : Cn n → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      Function.support ρ ⊆ ball 0 s ∧ (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 := by
  obtain ⟨a,ha,hc,hd,hb,hz⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ball_mem_nhds (0 : Cn n) hs)
  have hn : 0 ≤ a := fun x => (hb (mem_range_self x)).1
  have hp : 0 < ∫ x, a x := hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hc hn (by rw [hz]; exact one_ne_zero)
  refine ⟨fun x => (∫ y, a y)⁻¹ * a x, contDiff_const.mul hd, hc.mul_left (f := fun _ => (∫ y, a y)⁻¹),
    ?_,fun x => mul_nonneg (inv_nonneg.mpr hp.le) (hn x),?_⟩
  · intro x hx
    exact ha (subset_tsupport _ (right_ne_zero_of_mul hx))
  rw [integral_const_mul,inv_mul_cancel₀ hp.ne']

lemma approxOne {f : Cn n → ℂ} (hc : HasCompactSupport f) (hd : ContDiff ℝ 1 f)
    {s : ℝ} (hs : 0 < s) (hu : cthickening s (tsupport f) ⊆ Ω)
    (he : 0 < ε) :
    ∃ t : SmoothTest Ω ℂ, tsupport t ⊆ cthickening s (tsupport f) ∧
    ∀ x, dist (t x) (f x) ≤ ε ∧ dist (fderiv ℝ t x) (fderiv ℝ f x) ≤ ε := by
  have hd' := hd.continuous_fderiv one_ne_zero
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hd.continuous) ε he
  obtain ⟨p,hp,hp'⟩ := Metric.uniformContinuous_iff.mp
    ((hc.fderiv ℝ).uniformContinuous_of_continuous hd') ε he
  obtain ⟨ρ,hρ,hk,hb,hn,hi⟩ := smoothKernel n (lt_min hs (lt_min hr hp))
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ
  let g := ρ ⋆[L] f
  have hg : tsupport g ⊆ cthickening s (tsupport f) := by
    apply closure_minimal _ isClosed_cthickening
    intro z hz
    obtain ⟨u,hu',v,hv,rfl⟩ := support_convolution_subset_swap L hz
    apply mem_cthickening_of_dist_le (u+v) u s _ (subset_tsupport _ hu')
    simpa using (mem_ball.mp (hb hv)).le.trans (min_le_left _ _)
  have dg : ContDiff ℝ ∞ g :=
    hk.contDiff_convolution_left L hρ (hd.continuous.locallyIntegrable (μ := volume))
  have cg : HasCompactSupport g := hc.cthickening.of_isClosed_subset (isClosed_tsupport _) hg
  refine ⟨⟨g,dg,cg,hg.trans hu⟩,hg,fun x => ⟨?_,?_⟩⟩
  · exact dist_convolution_le he.le hb hn hi hd.continuous.aestronglyMeasurable
      fun y hy => (hr' ((mem_ball.mp hy).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
  · change dist (fderiv ℝ g x) _ ≤ ε
    have h := hc.hasFDerivAt_convolution_right L (hρ.continuous.locallyIntegrable (μ := volume)) hd x
    unfold g
    rw [h.fderiv]
    exact dist_convolution_le he.le hb hn hi hd'.aestronglyMeasurable
      fun y hy => (hp' ((mem_ball.mp hy).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le

abbrev Jet (n : ℕ) := ℂ × (Cn n →L[ℝ] ℂ)
def jet (f : Cn n → ℂ) (x : Cn n) : Jet n := (f x, fderiv ℝ f x)

lemma jetContinuous {f : Cn n → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (jet f) :=
  hf.continuous.prodMk (hf.continuous_fderiv one_ne_zero)

lemma smoothApprox {f : Cn n → ℂ} (hc : HasCompactSupport f) (hd : ContDiff ℝ 1 f)
    (hu : tsupport f ⊆ Ω) :
    ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ Ω ∧ tsupport f ⊆ K ∧
    ∃ t : ℕ → SmoothTest Ω ℂ, (∀ k, tsupport (t k) ⊆ K) ∧
    (∀ k x, dist (jet (t k) x) (jet f x) ≤ 1) ∧
    ∀ x, Tendsto (fun k => jet (t k) x) atTop (𝓝 (jet f x)) := by
  obtain ⟨s,hs,hK⟩ := hc.exists_cthickening_subset_open Ω.isOpen hu
  let e := fun k : ℕ => (1 : ℝ) / ((k+1 : ℕ) : ℝ)
  have he (k) : 0 < e k := by unfold e; positivity
  choose t ht he' using fun k => approxOne hc hd hs hK (he k)
  have H (k x) : dist (jet (t k) x) (jet f x) ≤ e k :=
    max_le (he' k x).1 (he' k x).2
  refine ⟨_,hc.cthickening,hK,self_subset_cthickening _,t,ht,fun k x => (H k x).trans ?_,fun x => ?_⟩
  · exact div_le_self zero_le_one (by exact_mod_cast Nat.succ_pos k)
  · have hl : Tendsto e atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat 1)
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => H k x) hl)

def barJet (j : Fin n) (u : Jet n) : ℂ :=
  (u.2 (Pi.single j 1) + Complex.I * u.2 (Pi.single j Complex.I)) / 2

lemma barJet_eq {f : Cn n → ℂ} (hd : DifferentiableAt ℝ f x) (j : Fin n) :
    barJet j (jet f x) = partialZBar j f x := by
  simp only [jet,barJet,partialZBar,partialX,partialY,hd.lineDeriv_eq_fderiv]

lemma jetLimit {K : Set (Cn n)} (hK : IsCompact K) (hU : K ⊆ Ω)
    {f : Cn n → ℂ} (hd : ContDiff ℝ 1 f)
    {t : ℕ → SmoothTest Ω ℂ} (ht : ∀ k, tsupport (t k) ⊆ K)
    (hb : ∀ k x, dist (jet (t k) x) (jet f x) ≤ 1)
    (he : ∀ x, Tendsto (fun k => jet (t k) x) atTop (𝓝 (jet f x)))
    {a : Cn n → ℂ} (ha : LocallyIntegrableOn a Ω volume)
    {L : Jet n → ℂ} (hL : Continuous L) (h0 : L 0 = 0) :
    Tendsto (fun k => ∫ x in Ω, L (jet (t k) x) * a x) atTop
      (𝓝 (∫ x in Ω, L (jet f x) * a x)) := by
  have hi := (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mp ha K hU hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (jetContinuous hd).continuousOn
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : Jet n) (1+C)).exists_bound_of_continuousOn hL.continuousOn
  have hi' := hi.integrable_indicator hK.measurableSet
  refine tendsto_integral_of_dominated_convergence (fun x => D * ‖K.indicator a x‖) ?_
    ((hi'.norm.const_mul _).restrict) ?_ ?_
  · intro k
    have h := jetContinuous ((t k).contDiff.of_le (by simp))
    exact (hL.comp h).aestronglyMeasurable.mul (ha.aestronglyMeasurable)
  · intro k
    apply ae_of_all
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx,norm_mul]
      apply mul_le_mul_of_nonneg_right (hD _ ?_) (norm_nonneg _)
      exact (dist_triangle _ (jet f x) _).trans
        (add_le_add (hb k x) (by rw [dist_zero_right];exact hC x hx))
    · have hz : x ∉ tsupport (t k) := fun h => hx (ht k h)
      have hj : jet (t k) x = 0 := by
        unfold jet
        rw [image_eq_zero_of_notMem_tsupport hz,fderiv_of_notMem_tsupport ℝ hz]; rfl
      simp [hj,h0,indicator_of_notMem hx]
  · exact ae_of_all _ fun x => (hL.continuousAt.tendsto.comp (he x)).mul tendsto_const_nhds

end Approximation

section Weak
open FormCalculus
variable {u : WeightedL2 Ω φ q} {b : WeightedL2 Ω φ (q+1)}

lemma distBarTest (T : ScalarDistribution Ω ℂ) (j : Fin n) (t : SmoothTest Ω ℂ) :
    distZBar j T t = -T (testZBar j t) := by
  simp [distZBar,distX,distY,distDeriv,testZBar,testX,testY]
  ring

lemma testBarEval (t : SmoothTest Ω ℂ) (j : Fin n) (z : Cn n) :
    testZBar j t z = barJet j (jet t z) := by
  rw [barJet_eq (t.contDiff.differentiable (by simp) z)]
  simp [testZBar,testX,testY,
    partialZBar,partialX,partialY,div_eq_mul_inv,mul_comm,mul_add]

lemma weakSmooth (hp : ContinuousOn φ Ω) (hub : (u,b) ∈ maximalGraph Ω φ q)
    (I : Finset (Fin n)) (t : SmoothTest Ω ℂ) :
    (∫ z in Ω, t z * antiCoord (q+1) ∅ I (b z)) =
      ∑ j : Fin n, if j ∈ I then rankSign j I *
        (-(∫ z in Ω, barJet j (jet t z) * antiCoord q ∅ (I.erase j) (u z))) else 0 := by
  have h := (Maximal.graphIff hp u b).mp hub
  change (∫ z in Ω, t z * antiCoord (q+1) ∅ I (b z) ∂lebesgueVolume n) = _
  rw [← Maximal.evalEmbed hp, h]
  simp only [distDelBar,formDerivative,Finset.sum_apply,createBar,Finset.card_empty,pow_zero,
    one_mul,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rw [_root_.smul_apply,smul_eq_mul,distBarTest,Maximal.evalEmbed]
    simp only [testBarEval,lebesgueVolume]
  rfl

lemma weakC1 (hp : ContinuousOn φ Ω) (hub : (u,b) ∈ maximalGraph Ω φ q)
    (I : Finset (Fin n)) {f : Cn n → ℂ} (hc : HasCompactSupport f)
    (hd : ContDiff ℝ 1 f) (hu : tsupport f ⊆ Ω) :
    (∫ z in Ω, f z * antiCoord (q+1) ∅ I (b z)) =
      ∑ j : Fin n, if j ∈ I then rankSign j I *
        (-(∫ z in Ω, barJet j (jet f z) * antiCoord q ∅ (I.erase j) (u z))) else 0 := by
  obtain ⟨K,hK,hU,_,t,ht,hb,he⟩ := smoothApprox hc hd hu
  have H := jetLimit hK hU hd ht hb he (Maximal.localV hp
    ((antiCoord (q+1) ∅ I).comp_memLp b)) (L := Prod.fst) continuous_fst rfl
  refine tendsto_nhds_unique (H.congr (fun k => weakSmooth hp hub I (t k))) ?_
  apply tendsto_finsetSum
  intro j _
  by_cases hj : j ∈ I
  · simp only [ite_eq_left hj]
    have L : Continuous (barJet j) := by unfold barJet; fun_prop
    exact tendsto_const_nhds.mul (jetLimit hK hU hd ht hb he
      (Maximal.localV hp ((antiCoord q ∅ (I.erase j)).comp_memLp u)) L
      (by simp [barJet])).neg
  simp only [ite_eq_right hj]
  exact tendsto_const_nhds
end Weak

section WeightedTests
open FormCalculus
variable {u : WeightedL2 Ω φ q} {b : WeightedL2 Ω φ (q+1)}

def densityTest (φ : Cn n → ℝ) (a : Cn n → ℂ) (x : Cn n) := conj (a x) * Real.exp (-φ x)

lemma densityRegular (hp : UpToClosure 2 Ω φ) {a : Cn n → ℂ}
    (hd : ContDiff ℝ 1 a) (hu : tsupport a ⊆ Ω) :
    ContDiff ℝ 1 (densityTest φ a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ Ω
  · have h := (lowerOrder hp (by norm_num)).2.1.contDiffAt (Ω.isOpen.mem_nhds hx)
    unfold densityTest
    exact (Complex.conjCLE.contDiff.contDiffAt.comp x hd.contDiffAt).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x h.neg.exp)
  · have he := notMem_tsupport_iff_eventuallyEq.mp (mt (@hu x) hx)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [he] with z hz
    simp [densityTest,hz]

lemma densityBar {a : Cn n → ℂ} (da : DifferentiableAt ℝ a x)
    (dp : DifferentiableAt ℝ φ x) (j : Fin n) :
    barJet j (jet (densityTest φ a) x) =
      conj (weightedD φ j a x) * Real.exp (-φ x) := by
  have e : densityTest φ a = fluxProduct (fun _ => 1) a φ := by
    ext z : 1
    simp [densityTest,fluxProduct]
  have d : DifferentiableAt ℝ (fun _ : Cn n => (1 : ℂ)) x := differentiableAt_const _
  have H (v : Cn n) : fderiv ℝ (densityTest φ a) x v = fluxDeriv (fun _ => 1) a φ v x := by
    obtain ⟨D,hD,hv⟩ := fluxDiff d da dp v
    rw [e,hD.fderiv,hv]
  have E := fluxCalc d da dp j
  simp only [partialZBar,partialX,partialY,lineDeriv,deriv_const,mul_zero,zero_add,zero_div,
    zero_mul,one_mul] at E
  unfold barJet jet
  rw [H,H]
  exact E.symm

lemma weightedIntegral (hp : ContinuousOn φ Ω) (g : Cn n → ℂ) :
    (∫ z, g z ∂weightedMeasure Ω φ) = ∫ z in Ω, g z * Real.exp (-φ z) := by
  unfold weightedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ (Maximal.meas hp)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul,mul_comm]

lemma weightedWeak (hp : UpToClosure 2 Ω φ) (hub : (u,b) ∈ maximalGraph Ω φ q)
    (I : AntiIndex n (q+1)) {a : Cn n → ℂ} (hc : HasCompactSupport a)
    (hd : ContDiff ℝ 1 a) (hu : tsupport a ⊆ Ω) :
    (∫ z, conj (a z) * b z I ∂weightedMeasure Ω φ) =
      ∑ j : Fin n, if j ∈ I.val then rankSign j I.val *
        (-(∫ z, conj (weightedD φ j a z) * antiCoord q ∅ (I.val.erase j) (u z)
          ∂weightedMeasure Ω φ)) else 0 := by
  have hs : tsupport (densityTest φ a) ⊆ tsupport a := by
    apply closure_mono
    intro x hx ha
    exact hx (by simp [densityTest,ha])
  have h := hp.1.mono (subset_closure (s := (Ω : Set (Cn n))))
  have he := weakC1 h hub I.val (hc.of_isClosed_subset (isClosed_tsupport _) hs)
    (densityRegular hp hd hu) (hs.trans hu)
  rw [weightedIntegral h]
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    have e : antiCoord (q+1) ∅ I.val (b x) = b x I := by
      unfold antiCoord
      rw [dite_eq_left ⟨rfl,I.property⟩]; rfl
    simp only [densityTest,e]
    ring
  apply Finset.sum_congr rfl
  intro j _
  split
  · rw [weightedIntegral h]
    congr 2
    apply setIntegral_congr_fun Ω.isOpen.measurableSet
    intro z hz
    dsimp only
    rw [densityBar (hd.differentiable one_ne_zero z)
      (diffAt Ω.isOpen (lowerOrder hp (by norm_num)) hz)]
    ring
  rfl
end WeightedTests

section Indices
open FormCalculus

lemma sumErase (j : Fin n) (a : AntiIndex n (q+1) → ℂ) (b : AntiIndex n q → ℂ)
    (he : ∀ (I : AntiIndex n (q+1)) (J : AntiIndex n q),
      j ∈ I.val → J.val = I.val.erase j → a I = b J)
    (hz : ∀ J, j ∈ J.val → b J = 0) :
    (∑ I, if j ∈ I.val then a I else 0) = ∑ J, b J := by
  have h : (∑ J, b J) = ∑ J, if j ∉ J.val then b J else 0 := by
    apply Finset.sum_congr rfl
    intro J _
    split
    · rfl
    · exact hz _ (by tauto)
  rw [h,← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun I hI => ⟨I.val.erase j, by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hI).2,I.property,Nat.add_sub_cancel]⟩)
    (fun J hJ => ⟨insert j J.val,by
      rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hJ).2,J.property]⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp
  · intro J hJ
    simp
  · intro I hI
    exact Subtype.ext (Finset.insert_erase (Finset.mem_filter.mp hI).2)
  · intro J hJ
    exact Subtype.ext (Finset.erase_insert (Finset.mem_filter.mp hJ).2)
  · intro I hI
    exact he _ _ (Finset.mem_filter.mp hI).2 rfl

lemma scalarD (a : Cn n → ℂ) (ha : ContDiff ℝ 1 a) (φ : Cn n → ℝ)
    (c : ℂ) (j : Fin n) (x : Cn n) :
    weightedD φ j (fun z => c * a z) x = c * weightedD φ j a x := by
  have d := ha.differentiable one_ne_zero x
  simp only [weightedD,partialZ,partialX,partialY,(d.const_mul c).lineDeriv_eq_fderiv,
    d.lineDeriv_eq_fderiv,fderiv_const_mul d,_root_.smul_apply,smul_eq_mul]
  ring

lemma weightedReindex (u : Cn n → AntiFiber n q) (w : Cn n → AntiFiber n (q+1))
    (hw : ∀ I, ContDiff ℝ 1 (fun z => w z I)) (μ : Measure (Cn n)) (φ : Cn n → ℝ)
    (j : Fin n) :
    (∑ I : AntiIndex n (q+1), if j ∈ I.val then rankSign j I.val *
      (-(∫ z, conj (weightedD φ j (fun y => w y I) z) *
        antiCoord q ∅ (I.val.erase j) (u z) ∂μ)) else 0) =
    ∑ J : AntiIndex n q, ∫ z, conj (-weightedD φ j (fun y => signedCoeff j J (w y)) z) *
      u z J ∂μ := by
  apply sumErase
  · intro I J hj hJ
    have hj' : j ∉ J.val := by rw [hJ]; simp
    have e (y : Cn n) : signedCoeff j J (w y) = rankSign j I.val * w y I := by
      unfold signedCoeff
      rw [dite_eq_right hj']
      have hI : (⟨insert j J.val, by rw [Finset.card_insert_of_notMem hj',J.property]⟩ :
          AntiIndex n (q+1)) = I := Subtype.ext (by change insert j J.val = I.val; rw [hJ,Finset.insert_erase hj])
      rw [hI,← rankSign_erase j I.val,← hJ]
      rfl
    have c (z : Cn n) : antiCoord q ∅ (I.val.erase j) (u z) = u z J := by
      rw [← hJ,antiCoord,dite_eq_left ⟨rfl,J.property⟩]
      rfl
    rw [← integral_neg,← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    simp only [e,scalarD _ (hw I),c,map_neg,map_mul,rankSign,map_pow,map_one]
    ring
  intro J hj
  simp [signedCoeff,hj,weightedD,partialZ,partialX,partialY,lineDeriv]
end Indices

section Assembly

lemma productIntegrable {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : α → ℂ} (hu : MemLp u 2 μ)
    {a f : α → ℂ} (he : f =ᵐ[μ] a) (hm : AEStronglyMeasurable f μ)
    (C : ℝ) (hb : ∀ᵐ z ∂μ, ‖f z‖ ≤ C) :
    Integrable (fun z => conj (a z) * u z) μ := by
  have h : MemLp (fun z => conj (f z)) 2 μ := MemLp.of_bound
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable hm) C
    (by simpa using hb)
  refine (h.integrable_mul hu).congr ?_
  filter_upwards [he] with z hz
  simp only [Pi.mul_apply,hz]

lemma coordLp {α : Type} [MeasurableSpace α] {μ : Measure α} (u : Lp (AntiFiber n q) 2 μ) (J : AntiIndex n q) :
    MemLp (fun x => u x J) 2 μ := (EuclideanSpace.proj (𝕜 := ℂ) J).comp_memLp u

lemma coordIntegrable (hg : Bornology.IsBounded (Ω : Set (Cn n)))
    (hp : UpToClosure 2 Ω φ) (u : WeightedL2 Ω φ q) (J : AntiIndex n q)
    {a : Cn n → ℂ} (ha : ∃ f : Cn n → ℂ, ContinuousOn f (closure (Ω : Set (Cn n))) ∧
      EqOn f a Ω) :
    Integrable (fun z => conj (a z) * u z J) (weightedMeasure Ω φ) := by
  obtain ⟨f,hf,hfa⟩ := ha
  have h := hp.1.mono (subset_closure (s := (Ω : Set (Cn n))))
  have hm : ∀ᵐ x ∂weightedMeasure Ω φ, x ∈ Ω :=
    (Maximal.aeW h).mpr (ae_restrict_mem Ω.isOpen.measurableSet)
  have := weightedFinite hg hp.1
  obtain ⟨C,hC⟩ := hg.isCompact_closure.exists_bound_of_continuousOn hf
  have hac : weightedMeasure Ω φ ≪ volume.restrict (Ω : Set (Cn n)) :=
    withDensity_absolutelyContinuous _ _
  refine productIntegrable (coordLp u J) (f := f) ?_
    (((hf.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet).mono_ac hac)
    C ?_
  · filter_upwards [hm] with z hz using hfa hz
  filter_upwards [hm] with z hz using hC z (subset_closure hz)

lemma fiberInner (a b : AntiFiber n q) :
    inner ℂ a b = ∑ J, conj (a J) * b J := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [RCLike.inner_apply,mul_comm]

lemma interiorPairing (hg : Bornology.IsBounded (Ω : Set (Cn n))) (hp : UpToClosure 2 Ω φ) :
    InteriorPairing Ω φ q := by
  intro w hc hs hw u b hub
  let μ := weightedMeasure Ω φ
  have hd (I) : C1UpToClosure (Ω : Set (Cn n)) (fun z => w z I) :=
    ⟨(hw I).continuous.continuousOn,(hw I).contDiffOn,fun j hj =>
      ⟨_,((hw I).continuous_iteratedFDeriv hj).continuousOn,fun _ _ => rfl⟩⟩
  have hi (j : Fin n) (J : AntiIndex n q) :
      Integrable (fun z => conj (-weightedD φ j (fun y => signedCoeff j J (w y)) z) * u z J) μ := by
    obtain ⟨f,hf,he⟩ := signedExtension Ω.isOpen (lowerOrder hp (by norm_num)) hd J j
    exact coordIntegrable hg hp u J ⟨-f,hf.neg,fun z hz => congrArg Neg.neg (he hz)⟩
  have he (z : Cn n) : inner ℂ (formalAdjoint φ w z) (u z) =
      ∑ j, ∑ J : AntiIndex n q, conj (-weightedD φ j (fun y => signedCoeff j J (w y)) z) *
        u z J := by
    rw [fiberInner,Finset.sum_comm]
    simp only [formalAdjoint,WithLp.ofLp_toLp,← Finset.sum_neg_distrib,map_sum,Finset.sum_mul]
  have htest (I : AntiIndex n (q+1)) : tsupport (fun z => w z I) ⊆ tsupport w := by
    apply closure_mono
    intro z hz e
    exact hz (by simp [e])
  simp_rw [he,fiberInner]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun J _ => hi j J)),
    integral_finsetSum _ (fun I _ => coordIntegrable hg hp b I
      ⟨_,(hw I).continuous.continuousOn,fun _ _ => rfl⟩)]
  simp_rw [show ∀ I : AntiIndex n (q+1),
      (∫ z, conj (w z I) * b z I ∂weightedMeasure Ω φ) = _ from fun I =>
      weightedWeak hp hub I (hc.of_isClosed_subset (isClosed_tsupport _) (htest I))
        (hw I) ((htest I).trans hs)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (AntiIndex n (q+1))))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun J _ => hi j J)]
  exact (weightedReindex u w hw μ φ j).symm
end Assembly

lemma smoothSufficient (hG : SmoothBoundedDomain (n := n) Ω) (hr : IsDefiningFunction ∞ Ω r)
    (hp : UpToClosure 2 Ω φ)
    {w : Cn n → AntiFiber n (q+1)} (hw : ∀ I, UpToClosure ∞ Ω (fun z => w z I))
    (hz : adjointBoundary Ω r w)
    (hv : MemLp w 2 (weightedMeasure Ω φ)) (hd : MemLp (formalAdjoint φ w) 2 (weightedMeasure Ω φ)) :
    ∃ h : hv.toLp w ∈ (hilbertDelBarAdjoint Ω φ q).domain,
      hilbertDelBarAdjoint Ω φ q ⟨hv.toLp w,h⟩ = hd.toLp (formalAdjoint φ w) := by
  have h := hp.1.mono (subset_closure (s := (Ω : Set (Cn n))))
  exact (pairingOfGraphEq (maximalDelBar Ω φ q) (maximalGraph Ω φ q)
    (Maximal.graphEq h q) (Maximal.maximalProperties Ω φ h q).2.1
    (hv.toLp w) (hd.toLp _)).mpr
      (smoothPairing hG hr hp (interiorPairing hG.2.1 hp) hw hz hv hd)

end
open FormCalculus
variable {n q : ℕ} {G : Set (Cn n)} {r φ : Cn n → ℝ} {Ω : Opens (Cn n)}

def wedgeAxis (j : Fin n) (V : AntiFiber n q) : AntiFiber n (q+1) :=
  WithLp.toLp 2 fun I => if j ∈ I.val then
    rankSign j I.val * antiCoord q ∅ (I.val.erase j) V else 0

lemma axisCoord (j : Fin n) (V : AntiFiber n q) (I K : Finset (Fin n)) :
    antiCoord (q+1) I K (wedgeAxis j V) =
      if j ∈ K then ((-1 : ℂ)^I.card * rankSign j K) * antiCoord q I (K.erase j) V else 0 := by
  by_cases he : I = ∅ ∧ K.card = q+1
  · obtain ⟨rfl,hK⟩ := he
    unfold antiCoord
    rw [dite_eq_left ⟨rfl,hK⟩]
    simp [wedgeAxis,antiCoord]
  unfold antiCoord
  rw [dite_eq_right he,_root_.zero_apply]
  split
  next hj =>
    have h' : ¬ (I = ∅ ∧ (K.erase j).card = q) := by
      rw [Finset.card_erase_of_mem hj]
      have := Finset.card_pos.mpr ⟨j,hj⟩
      exact fun e => he ⟨e.1, by omega⟩
    simp [h']
  rfl

lemma axisInner (j : Fin n) (V : AntiFiber n q) (w : AntiFiber n (q+1)) :
    inner ℂ w (wedgeAxis j V) = ∑ J : AntiIndex n q, conj (signedCoeff j J w) * V J := by
  rw [fiberInner]
  simp only [wedgeAxis,WithLp.ofLp_toLp,mul_ite,mul_zero]
  apply sumErase
  · intro I J hj hJ
    have hj' : j ∉ J.val := by rw [hJ];simp
    have hI : (⟨insert j J.val, by rw [Finset.card_insert_of_notMem hj',J.property]⟩ :
        AntiIndex n (q+1)) = I := Subtype.ext (by change insert j J.val = I.val; rw [hJ,Finset.insert_erase hj])
    have e : signedCoeff j J w = rankSign j I.val * w I := by
      unfold signedCoeff
      rw [dite_eq_right hj',hI,← rankSign_erase j I.val,← hJ]
      rfl
    have c : antiCoord q ∅ (I.val.erase j) V = V J := by
      rw [← hJ,antiCoord,dite_eq_left ⟨rfl,J.property⟩]; rfl
    rw [e,c]
    simp only [rankSign,map_mul,map_pow,map_neg,map_one]
    ring
  intro J hj
  simp [signedCoeff,hj]

def exteriorColumn (V : AntiFiber n q) (a : Cn n → ℂ) (x : Cn n) : AntiFiber n (q+1) :=
  ∑ j, partialZBar j a x • wedgeAxis j V

variable {a : Cn n → ℂ}

lemma barCont (ha : ContDiff ℝ 1 a) (j : Fin n) : Continuous (partialZBar j a) := by
  have e : partialZBar j a = barJet j ∘ jet a :=
    funext fun z => (barJet_eq (ha.differentiable one_ne_zero z) j).symm
  rw [e]
  exact (show Continuous (barJet j) by unfold barJet;fun_prop).comp (jetContinuous ha)

lemma colCont (ha : ContDiff ℝ 1 a) (V : AntiFiber n q) : Continuous (exteriorColumn V a) := by
  unfold exteriorColumn
  exact continuous_finsetSum _ fun i _ => (barCont ha i).smul continuous_const

lemma testMulInt (t : SmoothTest Ω ℂ) {f : Cn n → ℂ} (hf : Continuous f) :
    Integrable (fun z => t z * f z) volume :=
  (t.continuous.mul hf).integrable_of_hasCompactSupport t.hasCompactSupport.mul_right

lemma ambientIBP (ha : ContDiff ℝ 1 a) (t : SmoothTest Ω ℂ) (j : Fin n) :
    (∫ z in Ω, t z * partialZBar j a z) = -(∫ z in Ω, testZBar j t z * a z) := by
  have d := t.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have ht (v : Cn n) : Continuous (fun x => fderiv ℝ t x v) :=
    (d.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi (v : Cn n) : Integrable (fun x => fderiv ℝ t x v * a x) volume :=
    ((ht v).mul ha.continuous).integrable_of_hasCompactSupport
      (t.hasCompactSupport.fderiv_apply ℝ v).mul_right
  have hj (v : Cn n) := testMulInt t ((ha.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := v)))
  have e (v : Cn n) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi v) (hj v)
    (testMulInt t ha.continuous) (fun z _ => d.differentiable one_ne_zero z)
    (fun z _ => ha.differentiable one_ne_zero z)
  have he (s : SmoothTest Ω ℂ) (b : Cn n → ℂ) :
      (∫ z in Ω, s z * b z) = ∫ z, s z * b z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [show s z = 0 from image_eq_zero_of_notMem_tsupport (fun h => hz (s.tsupport_subset h)),zero_mul]
  rw [he,he]
  simp only [testBarEval,← barJet_eq (ha.differentiable one_ne_zero _),barJet,jet,
    ← mul_div_assoc,div_mul_eq_mul_div,add_mul,mul_add]
  let X : Cn n := Pi.single j 1
  let Y : Cn n := Pi.single j Complex.I
  simp_rw [mul_left_comm (t _) Complex.I, mul_assoc Complex.I]
  rw [integral_div,integral_div, integral_add (hj X) ((hj Y).const_mul _),
    integral_add (hi X) ((hi Y).const_mul _),integral_const_mul,integral_const_mul,e X,e Y]
  ring

lemma embedLp (hp : ContinuousOn φ Ω) (w : Cn n → AntiFiber n q)
    (hw : MemLp w 2 (weightedMeasure Ω φ)) (I K : Finset (Fin n)) (t : SmoothTest Ω ℂ) :
    Maximal.embed hp (hw.toLp w) I K t = ∫ x in Ω, t x * antiCoord q I K (w x) := by
  rw [Maximal.evalEmbed]
  apply integral_congr_ae
  filter_upwards [(Maximal.aeW hp).mp hw.coeFn_toLp] with x hx
  rw [hx]

lemma columnGraph (hp : ContinuousOn φ Ω) (ha : ContDiff ℝ 1 a) (V : AntiFiber n q)
    (hu : MemLp (fun z => a z • V) 2 (weightedMeasure Ω φ))
    (hb : MemLp (exteriorColumn V a) 2 (weightedMeasure Ω φ)) :
    (hu.toLp _,hb.toLp _) ∈ maximalGraph Ω φ q := by
  rw [Maximal.graphIff hp]
  funext I K
  ext t
  rw [embedLp]
  have he (z) : t z * antiCoord (q+1) I K (exteriorColumn V a z) =
      ∑ j, (t z * partialZBar j a z) * antiCoord (q+1) I K (wedgeAxis j V) := by
    simp only [exteriorColumn,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simp only [he,distDelBar,formDerivative,Finset.sum_apply,createBar,_root_.sum_apply]
  rw [integral_finsetSum _ (fun j _ => ((testMulInt t (barCont ha j)).mul_const _).restrict)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const,axisCoord,ambientIBP ha]
  split
  · rw [_root_.smul_apply,smul_eq_mul,distBarTest,embedLp]
    simp only [map_smul,smul_eq_mul,← mul_assoc,integral_mul_const]
    ring
  simp

def singleVec (J : AntiIndex n q) : AntiFiber n q :=
  WithLp.toLp 2 (Pi.single J 1)

lemma innerSingle (J : AntiIndex n q) (v : AntiFiber n q) :
    inner ℂ v (singleVec J) = conj (v J) := by
  simp [fiberInner,singleVec]

lemma innerColumn (J : AntiIndex n q) (w : AntiFiber n (q+1)) (a : Cn n → ℂ) (x : Cn n) :
    inner ℂ w (exteriorColumn (singleVec J) a x) =
      ∑ j, partialZBar j a x * conj (signedCoeff j J w) := by
  simp [exteriorColumn,inner_sum,inner_smul_right,axisInner,singleVec]

lemma ambientLp (hg : Bornology.IsBounded (Ω : Set (Cn n))) (hp : UpToClosure 2 Ω φ)
    {w : Cn n → AntiFiber n q} (hw : Continuous w) : MemLp w 2 (weightedMeasure Ω φ) := by
  apply fiberLp Ω.isOpen hg hp.1
  intro I
  exact ⟨_,((EuclideanSpace.proj (𝕜 := ℂ) I).continuous.comp hw).continuousOn,fun _ _ => rfl⟩

lemma innerToLp {α E : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : α → E} (hf : MemLp f 2 μ)
    (u : Lp E 2 μ) :
    inner ℂ u (hf.toLp f) = ∫ z, inner ℂ (u z) (f z) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz]

def action (F : Fin n → Cn n → ℂ) (a : Cn n → ℂ) (z : Cn n) : ℂ :=
  ∑ j, partialZBar j a z * F j z

def CoefficientEquation (G : Set (Cn n)) (F : Fin n → Cn n → ℂ) : Prop :=
  ∃ H : Cn n → ℂ, IntegrableOn H G ∧
    ∀ a : Cn n → ℂ, ContDiff ℝ 1 a → (∫ x in G, action F a x) = ∫ x in G, a x * H x

def field (φ : Cn n → ℝ) (w : Cn n → AntiFiber n (q+1)) (J : AntiIndex n q)
    (j : Fin n) (x : Cn n) : ℂ := conj (signedCoeff j J (w x)) * Real.exp (-φ x)

lemma coefficientEquation (hg : Bornology.IsBounded (Ω : Set (Cn n))) (hp : UpToClosure 2 Ω φ)
    {w : Cn n → AntiFiber n (q+1)} (hv : MemLp w 2 (weightedMeasure Ω φ))
    (hy : hv.toLp w ∈ (hilbertDelBarAdjoint Ω φ q).domain) (J : AntiIndex n q) :
    CoefficientEquation Ω (field φ w J) := by
  let d := hilbertDelBarAdjoint Ω φ q ⟨hv.toLp w,hy⟩
  have h := hp.1.mono (subset_closure (s := (Ω : Set (Cn n))))
  have := weightedFinite hg hp.1
  have hi : Integrable (fun z => conj (d z J)) (weightedMeasure Ω φ) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp ((coordLp d J).integrable (by norm_num))
  have hh := (integrable_withDensity_iff_integrable_smul₀' (Maximal.meas h)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi
  refine ⟨fun z => conj (d z J) * Real.exp (-φ z), ?_,fun a ha => ?_⟩
  · simpa only [IntegrableOn,lebesgueVolume,ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Complex.real_smul,mul_comm] using hh
  have hu : MemLp (fun z => a z • singleVec J) 2 (weightedMeasure Ω φ) := ambientLp hg hp (ha.continuous.smul (continuous_const (y := singleVec J)))
  have hb := ambientLp hg hp (colCont ha (singleVec J))
  have e := (pairingOfGraphEq (maximalDelBar Ω φ q) (maximalGraph Ω φ q)
    (Maximal.graphEq h q) (Maximal.maximalProperties Ω φ h q).2.1 (hv.toLp w) d).mp
    ⟨hy,rfl⟩ _ _ (columnGraph h ha (singleVec J) hu hb)
  rw [innerToLp hu,innerToLp hb,weightedIntegral h,weightedIntegral h] at e
  refine Eq.trans ?_ (e.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [(Maximal.aeW h).mp hv.coeFn_toLp] with z hz
    simp only [action,field,hz,innerColumn,Finset.sum_mul,mul_assoc]
  · apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [inner_smul_right,innerSingle,mul_assoc]

section Scalar
variable {F : Fin n → Cn n → ℂ} {p x : Cn n} {a : Cn n → ℝ}
def liftReal (a : Cn n → ℝ) (x : Cn n) : ℂ := a x

lemma liftDiff (ha : DifferentiableAt ℝ a x) : DifferentiableAt ℝ (liftReal a) x :=
  Complex.ofRealCLM.differentiableAt.comp x ha

lemma liftSmooth (ha : ContDiff ℝ 1 a) : ContDiff ℝ 1 (liftReal a) :=
  Complex.ofRealCLM.contDiff.comp ha

lemma liftBar (ha : DifferentiableAt ℝ a x) (j : Fin n) :
    partialZBar j (liftReal a) x =
      ((fderiv ℝ a x (Pi.single j 1) : ℂ) +
        Complex.I * (fderiv ℝ a x (Pi.single j Complex.I) : ℂ)) / 2 := by
  change partialZBar j (Complex.ofRealCLM ∘ a) x = _
  simp only [partialZBar,partialX,partialY,
    (Complex.ofRealCLM.differentiableAt.comp x ha).lineDeriv_eq_fderiv,
    fderiv_comp x Complex.ofRealCLM.differentiableAt ha,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]

lemma actionContinuous (hF : ∀ j, ContinuousOn (F j) (closure G)) (ha : ContDiff ℝ 1 a) :
    ContinuousOn (action F (liftReal a)) (closure G) := by
  unfold action
  exact continuousOn_finsetSum _ fun j _ => (barCont (liftSmooth ha) j).continuousOn.mul (hF j)

def rise (k : ℕ) (s : ℝ) := Real.smoothTransition ((k : ℝ)*s + 2)

lemma riseSmooth (k : ℕ) : ContDiff ℝ 1 (rise k) := by
  unfold rise
  fun_prop

lemma riseMono (k : ℕ) (s : ℝ) : 0 ≤ deriv (rise k) s :=
  Monotone.deriv_nonneg (fun _ _ h =>
    Real.smoothTransition.monotone (add_le_add_left (mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg k)) _))

lemma riseLimit {s : ℝ} (hs : s < 0) : ∀ᶠ k in atTop, rise k s = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / (-s)))]
    with k hk
  apply Real.smoothTransition.zero_of_nonpos
  have h := (div_le_iff₀ (by linarith : 0 < -s)).mp hk
  linarith

def localTest (a r : Cn n → ℝ) (k : ℕ) (z : Cn n) := a z * rise k (r z)

lemma localDeriv (k : ℕ) (ha : DifferentiableAt ℝ a x)
    (hr : DifferentiableAt ℝ r x) (w : Cn n) :
    fderiv ℝ (localTest a r k) x w =
      rise k (r x) * fderiv ℝ a x w + a x * deriv (rise k) (r x) * fderiv ℝ r x w := by
  have h := ((riseSmooth k).differentiable one_ne_zero (r x)).hasDerivAt.comp_hasFDerivAt
    x hr.hasFDerivAt
  change fderiv ℝ (a * (rise k ∘ r)) x w = _
  rw [(ha.hasFDerivAt.mul h).fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,Function.comp_apply,smul_eq_mul]
  ring

lemma localAction (k : ℕ) (ha : DifferentiableAt ℝ a x) (hr : DifferentiableAt ℝ r x) :
    action F (liftReal (localTest a r k)) x =
      (rise k (r x) : ℂ) * action F (liftReal a) x +
      ((a x * deriv (rise k) (r x) : ℝ) : ℂ) * action F (liftReal r) x := by
  have h : DifferentiableAt ℝ (localTest a r k) x :=
    ha.mul (((riseSmooth k).differentiable one_ne_zero _).comp x hr)
  unfold action
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [liftBar h,liftBar ha,liftBar hr,localDeriv k ha hr,Complex.ofReal_add,Complex.ofReal_mul]
  ring

lemma globalDefining (hr : DefinesBoundaryAt 1 G r p) :
    ∃ s : Cn n → ℝ, ContDiff ℝ 1 s ∧ (∀ x ∈ G, s x < 0) ∧ s =ᶠ[𝓝 p] r := by
  obtain ⟨_,_,U,ho,hu,hd,he⟩ := hr
  obtain ⟨b,hb,_,hbd,_,hz⟩ := exists_contDiff_tsupport_subset (n := 1) (ho.mem_nhds hu)
  let η := fun x => Real.smoothTransition (2 * b x)
  have hη : ContDiff ℝ 1 η := by unfold η; fun_prop
  refine ⟨fun x => η x * r x - (1 - η x), ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hη.contDiffAt.mul (hd.contDiffAt (ho.mem_nhds hx))).sub
        (contDiffAt_const.sub hη.contDiffAt)
    apply (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hb h))] with y hy
    simp [η,hy]
  · intro x hx
    by_cases h : η x = 0
    · simp [h]
    have hy : x ∈ U := hb (subset_tsupport _ (fun e => h (by simp [η,e])))
    exact sub_neg.mpr (lt_of_lt_of_le (mul_neg_of_pos_of_neg
      (lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm h)) ((he x hy).mp hx))
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)))
  · have hl : 1/2 < b p := by rw [hz]; norm_num
    filter_upwards [hbd.continuous.continuousAt.eventually (lt_mem_nhds hl)] with y hy
    have e : η y = 1 := Real.smoothTransition.one_of_one_le (by change 1/2 < b y at hy;linarith)
    simp [e]

lemma riseIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ho : IsOpen G) (hr : ContDiff ℝ 1 r) (hn : ∀ x ∈ G, r x < 0)
    {g : Cn n → E} (hi : IntegrableOn g G) :
    Tendsto (fun k => ∫ z in G, rise k (r z) • g z) atTop (𝓝 0) := by
  have h : Tendsto (fun k => ∫ z in G, rise k (r z) • g z) atTop
      (𝓝 (∫ _z in G, (0 : E))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
      (fun k => (((riseSmooth k).continuous.comp hr.continuous).aestronglyMeasurable.smul hi.1))
      hi.norm ?_ ?_
    · intro k
      apply ae_of_all
      intro z
      rw [norm_smul,Real.norm_eq_abs,rise,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [riseLimit (hn z hz)] with k hk
    simp [hk]
  simpa using h

lemma derivativeIntegralZero (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (w : Cn n) :
    (∫ z, fderiv ℝ a z w) = 0 := by
  have h := (ha.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := w))
  have hi := h.integrable_of_hasCompactSupport (μ := volume) (hc.fderiv_apply ℝ w)
  have h' := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℝ)) (g := a) (v := w) (by simp)
    (by simpa using hi) (by simpa using ha.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => ha.differentiable one_ne_zero z)
  simpa using h'

lemma localSmooth (ha : ContDiff ℝ 1 a) (hr : ContDiff ℝ 1 r) (k : ℕ) :
    ContDiff ℝ 1 (localTest a r k) := ha.mul ((riseSmooth k).comp hr)

lemma localIntegral (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
    (hr : ContDiff ℝ 1 r) (he : ∀ z ∈ tsupport a, z ∉ G → 0 ≤ r z)
    (w : Cn n) (k : ℕ) :
    (∫ z in G, fderiv ℝ a z w) = ∫ z in G, fderiv ℝ (localTest a r k) z w := by
  let f := a - localTest a r k
  have df := ha.sub (localSmooth ha hr k)
  have hf : HasCompactSupport f := hc.sub (hc.mul_right (f' := rise k ∘ r))
  have hi (g : Cn n → ℝ) (d : ContDiff ℝ 1 g) (c : HasCompactSupport g) :
      Integrable (fun z => fderiv ℝ g z w) volume :=
    ((d.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (c.fderiv_apply ℝ w)
  have h0 : (∫ z in G, fderiv ℝ f z w) = 0 := by
    rw [← derivativeIntegralZero df hf w]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have h : f =ᶠ[𝓝 z] 0 := by
      by_cases hza : z ∈ tsupport a
      · have hlt : 1 < (k : ℝ) * r z + 2 := by
          linarith [mul_nonneg (Nat.cast_nonneg k) (he z hza hz)]
        have hd : Continuous (fun x => (k : ℝ) * r x + 2) := by fun_prop
        filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
        simp [f,localTest,rise,Real.smoothTransition.one_of_one_le hy.le]
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hza] with y hy
      simp [f,localTest,hy]
    simp [h.fderiv_eq]
  have e (z) : fderiv ℝ f z w = fderiv ℝ a z w - fderiv ℝ (localTest a r k) z w := by
    rw [show f = a - localTest a r k from rfl,fderiv_sub (ha.differentiable one_ne_zero z)
      ((localSmooth ha hr k).differentiable one_ne_zero z)]
    rfl
  simp_rw [e] at h0
  rw [integral_sub (hi a ha hc).restrict
    (hi _ (localSmooth ha hr k) (hc.mul_right (f' := rise k ∘ r))).restrict] at h0
  exact sub_eq_zero.mp h0

lemma localComparison (ha : ContDiff ℝ 1 a) (hr : ContDiff ℝ 1 r)
    (hn : ∀ z, 0 ≤ a z) (w : Cn n) (M : ℂ →L[ℝ] ℝ)
    (h : x ∈ tsupport a → fderiv ℝ r x w ≤ M (action F (liftReal r) x)) (k : ℕ) :
    fderiv ℝ (localTest a r k) x w ≤
      M (action F (liftReal (localTest a r k)) x) +
      rise k (r x) * (fderiv ℝ a x w - M (action F (liftReal a) x)) := by
  have da := ha.differentiable one_ne_zero x
  have dr := hr.differentiable one_ne_zero x
  rw [localDeriv k da dr,localAction k da dr,map_add,← Complex.real_smul,← Complex.real_smul,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have e : a x * deriv (rise k) (r x) * fderiv ℝ r x w ≤
      a x * deriv (rise k) (r x) * M (action F (liftReal r) x) := by
    by_cases hx : x ∈ tsupport a
    · exact mul_le_mul_of_nonneg_left (h hx) (mul_nonneg (hn x) (riseMono k _))
    simp [image_eq_zero_of_notMem_tsupport hx]
  linarith

lemma localRHS (ho : IsOpen G) (hg : Bornology.IsBounded G)
    (ha : ContDiff ℝ 1 a) (hr : ContDiff ℝ 1 r) (hn : ∀ x ∈ G, r x < 0)
    (he : CoefficientEquation G F) (M : ℂ →L[ℝ] ℝ) :
    Tendsto (fun k => M (∫ z in G, action F (liftReal (localTest a r k)) z)) atTop (𝓝 0) := by
  obtain ⟨H,hi,he⟩ := he
  have hA : IntegrableOn (fun z => liftReal a z * H z) G := by
    obtain ⟨C,hC⟩ := hg.isCompact_closure.exists_bound_of_continuousOn
      (liftSmooth ha).continuous.continuousOn
    exact hi.bdd_mul (c := C) (liftSmooth ha).continuous.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem ho.measurableSet] with z hz using hC z (subset_closure hz))
  have e (k) : (∫ z in G, action F (liftReal (localTest a r k)) z) =
      ∫ z in G, rise k (r z) • (liftReal a z * H z) := by
    rw [he _ (liftSmooth (localSmooth ha hr k))]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    simp only [liftReal,localTest,Complex.ofReal_mul,Complex.real_smul]
    ring
  simp_rw [e]
  simpa only [Function.comp_def,map_zero] using M.continuous.continuousAt.tendsto.comp (riseIntegral ho hr hn hA)

lemma localNonpos (ho : IsOpen G) (hg : Bornology.IsBounded G)
    (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (hna : ∀ z, 0 ≤ a z)
    (hr : ContDiff ℝ 1 r) (hn : ∀ x ∈ G, r x < 0)
    (hs : ∀ z ∈ tsupport a, z ∉ G → 0 ≤ r z)
    (hF : ∀ j, ContinuousOn (F j) (closure G)) (he : CoefficientEquation G F)
    (w : Cn n) (M : ℂ →L[ℝ] ℝ)
    (hm : ∀ z ∈ G, z ∈ tsupport a → fderiv ℝ r z w ≤ M (action F (liftReal r) z)) :
    (∫ z in G, fderiv ℝ a z w) ≤ 0 := by
  let g := fun z => fderiv ℝ a z w - M (action F (liftReal a) z)
  have cg : ContinuousOn g (closure G) :=
    ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.sub
      (M.continuous.comp_continuousOn (actionContinuous hF ha))
  have hg' : IntegrableOn g G :=
    (cg.integrableOn_compact hg.isCompact_closure).mono_set subset_closure
  have hlim := (localRHS ho hg ha hr hn he M).add (riseIntegral ho hr hn hg')
  rw [add_zero] at hlim
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  have ci := localSmooth ha hr k
  have hf : IntegrableOn (action F (liftReal (localTest a r k))) G :=
    ((actionContinuous hF ci).integrableOn_compact hg.isCompact_closure).mono_set subset_closure
  have hi : IntegrableOn (fun z => fderiv ℝ (localTest a r k) z w) G :=
    (((ci.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact
      hg.isCompact_closure).mono_set subset_closure
  have hm' : IntegrableOn (fun z => M (action F (liftReal (localTest a r k)) z)) G :=
    M.integrable_comp hf
  have hj : IntegrableOn (fun z => rise k (r z) • g z) G :=
    (((((riseSmooth k).continuous.comp hr.continuous).continuousOn).smul cg).integrableOn_compact
      hg.isCompact_closure).mono_set subset_closure
  rw [localIntegral ha hc hr hs w k,← M.integral_comp_comm hf,← integral_add hm' hj]
  exact integral_mono_ae hi (hm'.add hj) (by
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    exact localComparison ha hr hna w M (hm z hz) k)

def shifted (a : Cn n → ℝ) (w : Cn n) (s : ℝ) (z : Cn n) := a (z - s • w)

lemma shiftedSupport (hc : HasCompactSupport a) (w : Cn n) (s : ℝ) :
    tsupport (shifted a w s) ⊆ (fun x => x + s • w) '' tsupport a := by
  apply closure_minimal _ (hc.image (continuous_id.add continuous_const)).isClosed
  intro z hz
  exact ⟨z - s • w,subset_tsupport a hz,sub_add_cancel _ _⟩

lemma shiftedDiff (ha : ContDiff ℝ 1 a) (w : Cn n) (s : ℝ) :
    ContDiff ℝ 1 (shifted a w s) := ha.comp (contDiff_id.sub contDiff_const)

lemma shiftedIntegral (_ho : IsOpen G) (hg : Bornology.IsBounded G)
    (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (w : Cn n) (s : ℝ) :
    HasDerivAt (fun t => ∫ z in G, shifted a w t z)
      (-(∫ z in G, fderiv ℝ (shifted a w s) z w)) s := by
  let D := fun (t : ℝ) (z : Cn n) => -(fderiv ℝ a (z - t • w) w)
  have de (z : Cn n) : fderiv ℝ (shifted a w s) z w = fderiv ℝ a (z - s • w) w := by
    have h : HasFDerivAt (fun y => y - s • w) (ContinuousLinearMap.id ℝ (Cn n)) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).sub_const _
    exact DFunLike.congr_fun (((ha.differentiable one_ne_zero _).hasFDerivAt.comp z h).fderiv) w
  have ht (z : Cn n) (t : ℝ) : HasDerivAt (fun u => shifted a w u z) (D t z) t := by
    have h : HasDerivAt (fun u : ℝ => z - u • w) (-w) t := by
      simpa using ((hasDerivAt_id' t).smul_const w).const_sub z
    simpa only [Function.comp_def,map_neg,D,shifted] using
      (ha.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
  have cd : Continuous (fun z => fderiv ℝ a z w) :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C,hC⟩ := (hc.fderiv_apply ℝ w).exists_bound_of_continuousOn cd.continuousOn
  have hb (t : ℝ) (z : Cn n) : ‖D t z‖ ≤ max C 0 := by
    unfold D
    rw [norm_neg]
    by_cases h : z - t • w ∈ tsupport (fun y => fderiv ℝ a y w)
    · exact (hC _ h).trans (le_max_left _ _)
    simpa only [show fderiv ℝ a (z - t • w) w = 0 from image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ a y w) h,
      norm_zero] using le_max_right C 0
  have ci := (((shiftedDiff ha w s).continuous.continuousOn.integrableOn_compact
    (μ := volume) hg.isCompact_closure).mono_set (subset_closure (s := G)))
  have bi : IntegrableOn (fun _ => max C 0) G :=
    (continuousOn_const.integrableOn_compact hg.isCompact_closure).mono_set subset_closure
  have cm : Continuous (D s) := (cd.comp (continuous_id.sub continuous_const)).neg
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := shifted a w) (F' := D)
    (x₀ := s) univ_mem (Eventually.of_forall fun t =>
      (shiftedDiff ha w t).continuous.aestronglyMeasurable) ci cm.aestronglyMeasurable
      (ae_of_all _ fun z t _ => hb t z) bi (ae_of_all _ fun z t _ => ht z t)
  simp_rw [de]
  rw [← integral_neg]
  exact H.2

open Metric in
lemma testContradiction (ho : IsOpen G) (hg : Bornology.IsBounded G)
    (hp : p ∈ closure G) (hr : ContDiff ℝ 1 r) (hz : r p = 0)
    (hd : fderiv ℝ r p ≠ 0) (hn : ∀ z ∈ G, r z < 0)
    {U : Set (Cn n)} (hU : U ∈ 𝓝 p)
    (ht : ∀ (b : Cn n → ℝ), ContDiff ℝ 1 b → HasCompactSupport b →
      (∀ z, 0 ≤ b z) → tsupport b ⊆ U → ∀ w : Cn n, ‖w‖ ≤ 1 →
      (∫ z in G, fderiv ℝ b z w) ≤ 0) : False := by
  obtain ⟨s,hs,hu⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y,hy,hry⟩ : ∃ y ∈ ball p (min (s/2) 1), 0 < r y := by
    by_contra! h
    have hmax : IsLocalMax r p := by
      filter_upwards [ball_mem_nhds p (lt_min (half_pos hs) zero_lt_one)] with y hy
      rw [hz]
      exact h y hy
    exact hd hmax.fderiv_eq_zero
  let w := y - p
  have hw : ‖w‖ < min (s/2) 1 := by simpa only [w,← dist_eq_norm] using mem_ball.mp hy
  have hc : Continuous (fun z => r (z + w)) := hr.continuous.comp (continuous_id.add continuous_const)
  have hrp : 0 < r (p + w) := by simpa [w] using hry
  have hm : ball p (s/2) ∩ {z | 0 < r (z+w)} ∈ 𝓝 p :=
    inter_mem (ball_mem_nhds p (half_pos hs)) (hc.continuousAt (lt_mem_nhds hrp))
  obtain ⟨a,hsub,ha,hda,hb,he⟩ := exists_contDiff_tsupport_subset (n := 1) hm
  have hna (z) : 0 ≤ a z := (hb (mem_range_self z)).1
  let g := fun t => ∫ z in G, shifted a w t z
  have dg (t) := shiftedIntegral ho hg hda ha w t
  have mg : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (dg t).continuousAt.continuousWithinAt)
      (fun t _ => (dg t).differentiableAt.differentiableWithinAt)
    intro t ht'
    have ht0 := interior_subset ht'
    change 0 ≤ deriv (fun t => ∫ z in G, shifted a w t z) t
    rw [(dg t).deriv,neg_nonneg]
    have hts := shiftedSupport ha w t
    refine ht _ (shiftedDiff hda w t)
      ((ha.image (continuous_id.add continuous_const)).of_isClosed_subset
        (isClosed_tsupport _) hts) (fun z => hna _) ?_ w (hw.trans_le (min_le_right _ _)).le
    intro z hz'
    obtain ⟨x,hx,rfl⟩ := hts hz'
    apply hu
    rw [mem_ball]
    have hl : dist (x + t • w) x ≤ ‖w‖ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht0.2
    have hxp := mem_ball.mp (hsub hx).1
    exact (dist_triangle _ x _).trans_lt (by linarith [hw.trans_le (min_le_left _ _)])
  have h0 : 0 < g 0 := by
    have e : shifted a w 0 = a := by funext z; simp [shifted]
    unfold g
    rw [e]
    have hi : IntegrableOn a G := (hda.continuous.integrable_of_hasCompactSupport ha).restrict
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hna) hi).mpr
    have op := hda.continuous.isOpen_support
    exact (op.inter ho).measure_pos volume (mem_closure_iff.mp hp _ op (by
      change a p ≠ 0
      rw [he]; norm_num))
  have h1 : g 1 = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz'
    change a (z - (1 : ℝ) • w) = 0
    rw [one_smul]
    by_contra he'
    have h := (hsub (subset_tsupport a he')).2
    change 0 < r (z - w + w) at h
    rw [sub_add_cancel] at h
    exact h.not_gt (hn z hz')
  exact (h0.trans_le (mg (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one)).ne h1.symm

lemma zeroFluxGlobal (ho : IsOpen G) (hg : Bornology.IsBounded G)
    (hp : p ∈ closure G) (hr : ContDiff ℝ 1 r) (hz : r p = 0)
    (hd : fderiv ℝ r p ≠ 0) (hn : ∀ z ∈ G, r z < 0)
    (hdef : ∀ᶠ z in 𝓝 p, z ∈ G ↔ r z < 0)
    (hF : ∀ j, ContinuousOn (F j) (closure G)) (he : CoefficientEquation G F) :
    action F (liftReal r) p = 0 := by
  by_contra hne
  let c := action F (liftReal r) p
  let M : ℂ →L[ℝ] ℝ := (‖fderiv ℝ r p‖ + 1) •
    Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c⁻¹)
  have hm : ‖fderiv ℝ r p‖ < M (action F (liftReal r) p) := by
    change ‖fderiv ℝ r p‖ < (‖fderiv ℝ r p‖ + 1) * (c⁻¹ * c).re
    rw [inv_mul_cancel₀ (show c ≠ 0 from hne),Complex.one_re,mul_one]
    linarith
  have h1 : ContinuousWithinAt (fun z => ‖fderiv ℝ r z‖) (closure G) p :=
    (hr.continuous_fderiv one_ne_zero).norm.continuousWithinAt
  have h2 := M.continuous.comp_continuousOn (actionContinuous hF hr)
  obtain ⟨U,hU,hlt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (h1.tendsto.eventually_lt (h2 p hp) hm)
  apply testContradiction ho hg hp hr hz hd hn (inter_mem hU hdef)
  intro b hb hc hnb hs w hw
  apply localNonpos ho hg hb hc hnb hr hn _ hF he w M
  · intro z hgz hzs
    have hle : ‖fderiv ℝ r z‖ < M (action F (liftReal r) z) :=
      hlt ⟨(hs hzs).1,subset_closure hgz⟩
    exact (le_abs_self _).trans ((fderiv ℝ r z).le_opNorm w |>.trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans hle.le))
  · intro z hzs hzg
    exact le_of_not_gt fun h => hzg ((hs hzs).2.mpr h)

lemma zeroFlux (ho : IsOpen G) (hg : Bornology.IsBounded G) (hp : p ∈ frontier G)
    (hr : DefinesBoundaryAt 1 G r p)
    (hF : ∀ j, ContinuousOn (F j) (closure G)) (he : CoefficientEquation G F) :
    action F (liftReal r) p = 0 := by
  obtain ⟨s,hs,hn,e⟩ := globalDefining hr
  obtain ⟨hz,hd,U,hU,hpU,_,hdef⟩ := hr
  have ef : liftReal r =ᶠ[𝓝 p] liftReal s := e.symm.mono fun x hx => congrArg Complex.ofReal hx
  have eq : action F (liftReal r) p = action F (liftReal s) p := by
    simp only [action,partialZBar,partialX,partialY,ef.lineDeriv_eq (𝕜 := ℝ)]
  rw [eq]
  refine zeroFluxGlobal ho hg hp.1 hs (e.eq_of_nhds.trans hz) (by rw [e.fderiv_eq];exact hd)
    hn ?_ hF he
  filter_upwards [e,hU.mem_nhds hpU] with z he hz
  rw [he,hdef z hz]
end Scalar

lemma smoothNecessary (hG : SmoothBoundedDomain (n := n) Ω) (hr : IsDefiningFunction ∞ Ω r)
    (hp : UpToClosure 2 Ω φ)
    {w : Cn n → AntiFiber n (q+1)} (hw : ∀ I, UpToClosure ∞ Ω (fun z => w z I))
    (hv : MemLp w 2 (weightedMeasure Ω φ))
    (hy : hv.toLp w ∈ (hilbertDelBarAdjoint Ω φ q).domain) :
    adjointBoundary Ω r w := by
  intro p hpd J
  have hF (j) : ContinuousOn (field φ w J j) (closure (Ω : Set (Cn n))) :=
    (continuous_star.comp_continuousOn (signedData Ω.isOpen hw J j).1).mul
      (Complex.continuous_ofReal.comp_continuousOn hp.1.neg.rexp)
  obtain ⟨hz,hd,U,hU,hpU,hc,he⟩ := hr.2 p hpd
  have h1 := hc.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have d := (h1.differentiableOn one_ne_zero p hpU).differentiableAt (hU.mem_nhds hpU)
  have hf := zeroFlux Ω.isOpen hG.2.1 hpd ⟨hz,hd,U,hU,hpU,h1,he⟩ hF
    (coefficientEquation hG.2.1 hp hv hy J)
  have hconj (j : Fin n) :
      conj (partialZ j (liftReal r) p) = partialZBar j (liftReal r) p := by
    rw [liftBar d]
    change conj (partialZ j (Complex.ofRealCLM ∘ r) p) = _
    simp only [partialZ,partialX,partialY,
      (Complex.ofRealCLM.differentiableAt.comp p d).lineDeriv_eq_fderiv,
      fderiv_comp p Complex.ofRealCLM.differentiableAt d,ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]
    simp [map_ofNat]
  change ∑ j, partialZ j (liftReal r) p * signedCoeff j J (w p) = 0
  apply (starRingEnd ℂ).injective
  apply mul_right_cancel₀ (show (Real.exp (-φ p) : ℂ) ≠ 0 by exact_mod_cast (Real.exp_pos _).ne')
  simpa only [map_sum,map_mul,hconj,map_zero,zero_mul,Finset.sum_mul,mul_assoc,action,field] using hf

theorem smoothAdjoint : Expected.smoothAdjoint := by
  intro n q Ω r φ _ hG hr hp w hw
  obtain ⟨hv,hd⟩ := smoothLp Ω.isOpen hG.2.1 hp hw
  have nec := smoothNecessary hG hr hp hw hv
  have suff := fun hz => smoothSufficient hG hr hp hw hz hv hd
  refine ⟨hv,hd,⟨nec,fun hz => (suff hz).choose⟩,fun h => ?_⟩
  exact (suff (nec h)).choose_spec

end FourVolumes.AN05.BoundaryAdjoint
