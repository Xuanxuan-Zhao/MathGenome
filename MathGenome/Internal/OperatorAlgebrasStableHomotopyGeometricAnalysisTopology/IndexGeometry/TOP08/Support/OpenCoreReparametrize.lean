import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreReparametrize

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.OpenCoreReparametrize
open OpenCoreSpec CoreSpec NormalSpec NormalMapSpec
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open Metric
variable {k n : ℕ} {X : TopCat.{0}} {A : Oriented X}
  {R : Representative n A} {O : Set R.M} (ρ : SupportedRotation k)

private def spin (p : Coord k) : Coord k := (p.1, ρ.rot p.1 p.2)

private lemma smoothSpin : ContDiff ℝ ∞ (spin ρ) :=
  contDiff_fst.prodMk ρ.smooth

private lemma maps : Set.MapsTo (spin ρ) (region k) (region k) := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  simpa [spin, mem_closedBall] using (show p.2 ∈ closedBall (0 : E (k+1)) 1 from hp.2)

private lemma onto : spin ρ '' region k = region k := by
  refine Set.Subset.antisymm (maps ρ).image_subset ?_
  rintro ⟨x,v⟩ hv
  refine ⟨(x,(ρ.rot x).symm v),⟨hv.1,?_⟩,by simp [spin]⟩
  simpa [mem_closedBall] using (show v ∈ closedBall (0 : E (k+1)) 1 from hv.2)

private lemma vertical (x : E k) (y v : E (k+1)) :
    fderiv ℝ (spin ρ) (x,y) (0,v) = (0,ρ.rot x v) := by
  let T := (ρ.rot x).toContinuousLinearEquiv.toContinuousLinearMap
  have h := ((smoothSpin ρ).differentiable (by simp) (x,y)).hasFDerivAt
  have a := h.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  have b : HasFDerivAt (spin ρ ∘ fun z => (x,z))
      ((0 : E (k+1) →L[ℝ] E k).prod T) y :=
    (hasFDerivAt_const x y).prodMk T.hasFDerivAt
  exact DFunLike.congr_fun (a.unique b) v

private lemma rank (p : Coord k) : Function.Injective (fderiv ℝ (spin ρ) p) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ e
  have h := ((smoothSpin ρ).differentiable (by simp) p).hasFDerivAt
  let P := ContinuousLinearMap.fst ℝ (E k) (E (k+1))
  have d : P.comp (fderiv ℝ (spin ρ) p) = P :=
    (P.hasFDerivAt.comp p h).unique P.hasFDerivAt
  have eu : u = 0 := by
    calc
      u = P (u,v) := rfl
      _ = (P.comp (fderiv ℝ (spin ρ) p)) (u,v) := by rw [d]
      _ = 0 := by rw [ContinuousLinearMap.comp_apply,e,map_zero]
  subst u
  rw [vertical ρ p.1 p.2 v] at e
  have ev : ρ.rot p.1 v = 0 := congrArg Prod.snd e
  rw [(map_eq_zero_iff _ (ρ.rot p.1).injective).mp ev]
  rfl

private lemma onAxis (x : E k) (u : Coord k) :
    fderiv ℝ (spin ρ) (x,0) u = (u.1,ρ.rot x u.2) := by
  have h := ((smoothSpin ρ).differentiable (by simp) (x,0)).hasFDerivAt
  have a := h.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : E (k+1)))
  have b : HasFDerivAt (spin ρ ∘ fun z => (z,0))
      (ContinuousLinearMap.inl ℝ (E k) (E (k+1))) x := by
    simpa [Function.comp_def,spin] using
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : E (k+1)))
  have e : fderiv ℝ (spin ρ) (x,0) (u.1,0) = (u.1,0) := DFunLike.congr_fun (a.unique b) u.1
  conv_lhs => arg 2; rw [show u = (u.1,0) + (0,u.2) by simp]
  rw [map_add,e,vertical]
  simp

private lemma uniqueRegion : UniqueDiffOn ℝ (region k) := by
  have ball (i : ℕ) : UniqueDiffOn ℝ (closedBall (0 : E i) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0,mem_interior.mpr ⟨_,ball_subset_closedBall,isOpen_ball,mem_ball_self one_pos⟩⟩
  exact (ball k).prod (ball (k+1))

variable (h : Handle R O k)

private lemma chain (p : Coord k) (hp : p ∈ region k) :
    fderivWithin ℝ (R.b.emb ∘ (h.disk ∘ spin ρ)) (region k) p =
      (fderivWithin ℝ (R.b.emb ∘ h.disk) (region k) (spin ρ p)).comp
        (fderiv ℝ (spin ρ) p) := by
  have d := (smoothSpin ρ).differentiable (by simp) p
  exact (((h.smooth.1.differentiableOn (by simp) _ (maps ρ hp)).hasFDerivWithinAt).comp
    p d.hasFDerivAt.hasFDerivWithinAt (maps ρ)).fderivWithin (uniqueRegion p hp)

private lemma regularSpin : regular R (h.disk ∘ spin ρ) (region k) := by
  refine ⟨h.smooth.1.comp (smoothSpin ρ).contDiffOn (maps ρ),?_,?_⟩
  · let : CompactSpace (region k) :=
      isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : E k) 1).prod (isCompact_closedBall (0 : E (k+1)) 1))
    let f : region k → region k := fun p => ⟨spin ρ p.val,maps ρ p.property⟩
    have c : Continuous f := ((smoothSpin ρ).continuous.comp continuous_subtype_val).subtype_mk _
    have i : Function.Injective f := by
      rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨u,v⟩,hu⟩ e
      have eq : (x,ρ.rot x y) = (u,ρ.rot u v) := congrArg Subtype.val e
      obtain ⟨rfl,ev⟩ := Prod.mk.inj eq
      obtain rfl := (ρ.rot x).injective ev
      rfl
    exact h.smooth.2.1.comp (c.isClosedEmbedding i).isEmbedding
  · intro p hp
    rw [chain ρ h p hp]
    exact (h.smooth.2.2 _ (maps ρ hp)).comp (rank ρ p)

private lemma collar : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ p : Block k, r < ‖p.1.val‖ → h.disk (spin ρ (pos p)) = h.chart (roundAt p) := by
  obtain ⟨r,hr,hr',std⟩ := h.standard
  obtain ⟨K,cK,sub,supp⟩ := ρ.supported
  obtain ⟨s,hs,ub⟩ : ∃ s : ℝ, s < 1 ∧ ∀ x ∈ K, ‖x‖ ≤ s := by
    rcases K.eq_empty_or_nonempty with e|ne
    · exact ⟨r,hr',by simp [e]⟩
    obtain ⟨x,hx,m⟩ := cK.exists_isMaxOn ne continuous_norm.continuousOn
    exact ⟨‖x‖,(sub hx).2,fun _ hy => m hy⟩
  refine ⟨max r s,lt_max_of_lt_left hr,max_lt hr' hs,fun p hp => ?_⟩
  obtain ⟨a,b⟩ := max_lt_iff.mp hp
  have e := supp p.1.val (fun hx => b.not_ge (ub _ hx))
  simpa [spin,pos,e] using std p a

private def turned : Handle R O k where
  chart := h.chart
  coordinates := h.coordinates
  boundary := h.boundary
  disk := h.disk ∘ spin ρ
  smooth := regularSpin ρ h
  neat p := h.neat (p.1,⟨ρ.rot p.1.val p.2.val, (maps ρ (x := pos p)
    ⟨p.1.property,p.2.property⟩).2⟩)
  standard := collar ρ h

private lemma fixedAxis (x : E k) : (turned ρ h).disk (x,0) = h.disk (x,0) := by
  change h.disk (x,ρ.rot x 0) = _
  rw [map_zero]

private lemma fixedRef : Set.EqOn (refDisk (turned ρ h)) (refDisk h) (region k) := by
  intro p hp
  unfold refDisk
  rw [dite_eq_left hp.1,dite_eq_left hp.2,dite_eq_left hp.1,dite_eq_left hp.2]
  rfl

private lemma axisDerivative (x : Disk k) (u : Coord k) :
    fderivWithin ℝ (R.b.emb ∘ (turned ρ h).disk) (region k) (pos (axis x)) u =
    fderivWithin ℝ (R.b.emb ∘ h.disk) (region k) (pos (axis x)) (u.1,ρ.rot x.val u.2) := by
  have mem : (x.val,(0 : E (k+1))) ∈ region k := ⟨x.property,(center _).property⟩
  have e := DFunLike.congr_fun (chain ρ h _ mem) u
  rw [ContinuousLinearMap.comp_apply,onAxis,show spin ρ (x.val,0) = (x.val,0) by simp [spin]] at e
  exact e

private lemma retainedBound (x : Sphere (k+1)) (hx : 0 ≤ x.val 0) :
    ‖((2 * (1+x.val 0))⁻¹ : ℝ) • polar x‖ ≤ 1/2 := by
  have s := EuclideanSpace.real_norm_sq_eq x.val
  rw [mem_sphere_zero_iff_norm.mp x.property,one_pow,Fin.sum_univ_succ] at s
  have e : x.val 0 ^ 2 + ‖polar x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact s.symm
  have b : ‖polar x‖ ≤ 1 := by nlinarith [sq_nonneg (x.val 0)]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  linarith

private lemma normalSame {Z : Set X} (b : Move R O Z) (x : Disk k)
    (L L' : FrameChange R.b.ambient) (a : agrees b h (axis x) L)
    (a' : agrees b (turned ρ h) (axis x) L')
    (v : normal R.M R.b.emb (h.disk (pos (axis x)))) : L' v.val = L v.val := by
  let transports (p q : R.M) : Prop := ∀ u : normal R.M R.b.emb p,
    ∃ w : normal R.M R.b.emb q, L' u.val = w.val ∧
      (target R).point _ (b.carry p 1 (R.b.iso p u)) =
      (target R).point _ (b.carry q 1 (R.b.iso q w))
  have m : transports ((turned ρ h).disk (pos (axis x)))
      (refDisk (turned ρ h) (pos (axis x))) := a'.2
  have d : (turned ρ h).disk (pos (axis x)) = h.disk (pos (axis x)) := fixedAxis ρ h _
  have r := fixedRef ρ h (show pos (axis x) ∈ region k from ⟨x.property,(center _).property⟩)
  rw [d,r] at m
  obtain ⟨w,hw,ew⟩ := a.2 v
  obtain ⟨z,hz,ez⟩ := m v
  have eq : z = w := by
    apply (R.b.iso (refDisk h (pos (axis x)))).injective
    apply (b.carry (refDisk h (pos (axis x))) 1).injective
    let y := refDisk h (pos (axis x))
    let q := b.F (y,1)
    have et := eq_of_heq (Sigma.mk.inj (ez.symm.trans ew)).2
    exact Bundle.TotalSpace.mk_injective (E := ((target R).part ((target R).rank q)).E) ⟨q,rfl⟩ et
  rw [hz,hw,eq]

theorem reparametrize : OpenCoreSpec.reparametrize := by
  intro X A n k R O h ρ hd hc
  refine ⟨turned ρ h,rfl,fun _ => rfl,
    hd.comp (contMDiff_iff_contDiff.mpr (smoothSpin ρ)).contMDiffOn (maps ρ),
    hc,?_,fixedAxis ρ h,?_,rfl,fixedRef ρ h,?_,axisDerivative ρ h,?_⟩
  · change (h.disk ∘ spin ρ) '' region k = _
    rw [Set.image_comp,onto]
  · funext x
    unfold opened
    rw [fixedAxis]
    rfl
  · intro a ha x hx v
    obtain ⟨K,_,sub,supp⟩ := ρ.supported
    have e := supp _ (fun hm => (retainedBound x hx).not_gt (sub hm).1)
    rw [← ha x hx v]
    simp only [turned,Function.comp_apply,spin,e]
    rfl
  · intro Z b x L L' a a' j J tangent perp
    have ref : Set.EqOn (R.b.emb ∘ refDisk (turned ρ h)) (R.b.emb ∘ refDisk h) (region k) :=
      fun _ hp => congrArg R.b.emb (fixedRef ρ h hp)
    have mem : pos (axis x) ∈ region k := ⟨x.property,(center _).property⟩
    have t (u : Coord k) : L' (J ((u.1,ρ.rot x.val u.2),0)) = L (J (u,0)) := by
      rw [tangent,tangent,← axisDerivative ρ h x u,a'.1,a.1,fderivWithin_congr' ref mem]
    have s (w : V j) : L' (J (0,w)) = L (J (0,w)) :=
      normalSame ρ h b x L L' a a' ⟨_,perp w⟩
    apply LinearEquiv.ext
    intro y
    obtain ⟨p,rfl⟩ := J.surjective y
    obtain ⟨⟨u,w⟩,rfl⟩ := (twistColumns (j := j) ρ x.val).surjective p
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    have split (v : Coord k) : J (v,w) = J (v,0) + J (0,w) := by rw [← map_add]; simp
    change L' (J ((u.1,ρ.rot x.val u.2),w)) = L (J (u,w))
    rw [split,split u,map_add,map_add,t,s]

end IndexGeometry.TOP08.OpenCoreReparametrize
