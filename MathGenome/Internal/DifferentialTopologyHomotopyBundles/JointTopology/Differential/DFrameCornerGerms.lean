import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDiskCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFrameSheetTangency
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFrameCornerGerms

noncomputable section
namespace JointTopology.DFrameCornerGerms
open SmoothManifolds ModelData PairData DiskCollar FrameBoundary Set Filter Topology RegularLevelData
open DDiskCollar DFrameSheetTangency Module
open scoped ContDiff

variable {d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold (d+1) a M} {L : Axis} {T : Ambient (d+1)}
  {f : M → W d} {g h : SmoothMaps L S} {ψ : Plane → W d}

local notation "B" => DiskCollar.Block
private def vectors (d : ℕ) : Fin (d+1) → B (d+1) :=
  Fin.cons (1,0) (fun i => (0,Pi.single i 1))

private theorem independent (d : ℕ) : LinearIndependent ℝ (vectors d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_succ] at hc
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [vectors,Prod.fst_sum] using congrArg Prod.fst hc
  · simpa [vectors,Prod.snd_sum,Finset.sum_apply,Pi.single_apply] using
      congrArg (fun p : B (d+1) => p.2 j) hc

omit [TopologicalSpace M] in
private theorem split_derivative {X Y : B (d+1) → M} {z : W d} {x y : B (d+1)}
    (hs : ContDiffAt ℝ ∞ (productMap f X Y z) (x,y)) :
    ContDiffAt ℝ ∞ (f ∘ X) x ∧ ContDiffAt ℝ ∞ (f ∘ Y) y ∧
    fderiv ℝ (productMap f X Y z) (x,y) =
      (fderiv ℝ (f ∘ X) x).coprod (fderiv ℝ (f ∘ Y) y) := by
  have hx : ContDiffAt ℝ ∞ (f ∘ X) x := by
    have e : f ∘ X = fun u => productMap f X Y z (u,y) + z - f (Y y) := by
      funext u
      simp [productMap]
    rw [e]
    exact ((hs.comp x (contDiffAt_id.prodMk contDiffAt_const)).add contDiffAt_const).sub
      contDiffAt_const
  have hy : ContDiffAt ℝ ∞ (f ∘ Y) y := by
    have e : f ∘ Y = fun u => productMap f X Y z (x,u) + z - f (X x) := by
      funext u
      simp [productMap]
    rw [e]
    exact ((hs.comp y (contDiffAt_const.prodMk contDiffAt_id)).add contDiffAt_const).sub
      contDiffAt_const
  open ContinuousLinearMap in
    exact ⟨hx,hy, (show HasFDerivAt (productMap f X Y z)
      ((fderiv ℝ (f ∘ X) x).coprod (fderiv ℝ (f ∘ Y) y)) (x,y) from
      ((((hx.differentiableAt (by simp)).hasFDerivAt.comp
        (f := ⇑(fst ℝ (B (d+1)) (B (d+1)))) (g := f ∘ X) (x,y)
        (fst ℝ (B (d+1)) (B (d+1))).hasFDerivAt).add
        ((hy.differentiableAt (by simp)).hasFDerivAt.comp
        (f := ⇑(snd ℝ (B (d+1)) (B (d+1)))) (g := f ∘ Y) (x,y)
        (snd ℝ (B (d+1)) (B (d+1))).hasFDerivAt))).sub_const z).fderiv⟩

private def transverse (P : B (d+1) → W d) (t : ℝ) : Columns d :=
  fun i => fderiv ℝ P (t,0) (0,Pi.single i 1)

private theorem smooth_transverse {P : B (d+1) → W d} {t : ℝ}
    (hs : ContDiffAt ℝ ∞ P (t,0)) : ContDiffAt ℝ ∞ (transverse P) t := by
  apply contDiffAt_pi.mpr
  intro i
  exact ((hs.fderiv_right (m := ∞) (by simp)).comp t
    (show ContDiffAt ℝ ∞ (fun u : ℝ => (u, (0 : ModelData.Euclidean d))) t by fun_prop)).clm_apply
      contDiffAt_const

private def basisAt (T : Ambient (d+1)) (f : M → W d) (g : SmoothMaps L S)
    (t : ℝ) (A : Columns d) : Prop :=
  let b : Fin (d+1) → W d := Fin.cons (deriv (f ∘ arc g) t) A
  LinearIndependent ℝ b ∧ ∀ K, sheetRange S T f (arc g t) K →
    Submodule.span ℝ (range b) = K

private theorem sheet_basis (hd : 2 ≤ d) (ht : HasStandardEuclideanChart T)
    (hf : IsSmoothImmersion S T f) {X : OpenPartialHomeomorph (B (d+1)) M} {t : ℝ}
    (hx : (t,0) ∈ X.source) (ex : ∀ᶠ u in 𝓝 t, X (u,0) = arc g u)
    (hs : ContDiffAt ℝ ∞ (f ∘ X) (t,0))
    (hi : Function.Injective (fderiv ℝ (f ∘ X) (t,0))) :
    basisAt T f g t (transverse (f ∘ X) t) := by
  let D := fderiv ℝ (f ∘ X) (t,0)
  let l : ℝ → B (d+1) := fun u => (u,0)
  have hl : HasDerivAt l (1,0) t := (hasDerivAt_id' t).prodMk (hasDerivAt_const t 0)
  have he : f ∘ arc g =ᶠ[𝓝 t] (f ∘ X) ∘ l := ex.mono fun _ e => congrArg f e.symm
  have de : deriv (f ∘ arc g) t = D (1,0) := he.deriv_eq.trans
    (((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl).deriv)
  have eq : (Fin.cons (deriv (f ∘ arc g) t) (transverse (f ∘ X) t) : Fin (d+1) → W d) =
      D.toLinearMap ∘ vectors d := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [vectors] using de
    · simp [vectors,transverse,D]
  unfold basisAt
  dsimp only
  rw [eq]
  have li := (independent d).map' D.toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨li,fun K hk => ?_⟩
  rw [← ex.self_of_nhds] at hk
  obtain ⟨sub,dim⟩ := tangent_range hd ht hf (X.continuousAt hx) hs hk
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact sub ⟨vectors d i,rfl⟩
  · rw [finrank_span_eq_card li,dim,Fintype.card_fin]

/-- Invertibility along the diagonal gives injectivity on both coordinate blocks. -/
private theorem diagonal (hd : 2 ≤ d) (ht : HasStandardEuclideanChart T)
    (hf : IsSmoothImmersion S T f) {r : ℝ}
    {X Y : OpenPartialHomeomorph (B (d+1)) M} {z : W d}
    (hx : (r,0) ∈ X.source) (hy : (r,0) ∈ Y.source)
    (e : ∀ᶠ t in 𝓝 r, X (t,0) = arc g t ∧ Y (t,0) = arc h t)
    (hs : ∀ᶠ q in 𝓝 ((r,0),(r,0)), ContDiffAt ℝ ∞ (productMap f X Y z) q)
    (hi : Function.Bijective (fderiv ℝ (productMap f X Y z) ((r,0),(r,0)))) :
    ∀ᶠ t in 𝓝 r,
      (ContDiffAt ℝ ∞ (transverse (f ∘ X)) t ∧ ContDiffAt ℝ ∞ (transverse (f ∘ Y)) t) ∧
      basisAt T f g t (transverse (f ∘ X) t) ∧ basisAt T f h t (transverse (f ∘ Y) t) := by
  let D := fderiv ℝ (productMap f X Y z) ((r,0),(r,0))
  let E := (LinearEquiv.ofBijective D.toLinearMap hi).toContinuousLinearEquiv
  have hv := (hs.self_of_nhds.continuousAt_fderiv (by simp)).eventually
    (show D.IsInvertible from ⟨E,rfl⟩).eventually_nhds
  have hc : Continuous (fun t : ℝ => ((t,0) : B (d+1))) := by fun_prop
  filter_upwards [e.eventually_nhds, (hc.tendsto r).eventually (X.open_source.eventually_mem hx),
    (hc.tendsto r).eventually (Y.open_source.eventually_mem hy),
    ((hc.prodMk hc).tendsto r).eventually hs, ((hc.prodMk hc).tendsto r).eventually hv]
    with t he xt yt st vt
  obtain ⟨sx,sy,eq⟩ := split_derivative st
  have inj := vt.injective
  rw [eq] at inj
  refine ⟨⟨smooth_transverse sx,smooth_transverse sy⟩,
    sheet_basis hd ht hf xt (he.mono fun _ a => a.1) sx ?_,
    sheet_basis hd ht hf yt (he.mono fun _ a => a.2) sy ?_⟩
  · intro u v huv
    exact congrArg Prod.fst (inj (a₁ := (u,0)) (a₂ := (v,0)) (by
      simp [ContinuousLinearMap.coprod_apply,huv]))
  · intro u v huv
    exact congrArg Prod.snd (inj (a₁ := (0,u)) (a₂ := (0,v)) (by
      simp [ContinuousLinearMap.coprod_apply,huv]))

private def good (T : Ambient (d+1)) (f : M → W d) (g h : SmoothMaps L S)
    (ψ : Plane → W d) (r : ℝ) (G H : Plane → Columns d) : Prop :=
  cornerFrames f g h ψ G H r ∧
  (∀ᶠ p in 𝓝 (alpha r), ContDiffAt ℝ ∞ G p ∧ ContDiffAt ℝ ∞ H p) ∧
  ∀ᶠ t in 𝓝 r, basisAt T f g t (G (alpha t)) ∧ basisAt T f h t (H (beta t))

/-- Pull back the coordinate frames by the planar inverse. Only their germs matter. -/
private theorem local_germs (hd : 2 ≤ d) (ht : HasStandardEuclideanChart T)
    (hf : IsSmoothImmersion S T f) {r : ℝ} (hr : r = 0 ∨ r = 1)
    (hc : corner f g h ψ r) :
    ∃ A C : Plane → Columns d, ∀ G H : Plane → Columns d,
      G =ᶠ[𝓝 (alpha r)] A → H =ᶠ[𝓝 (alpha r)] C → good T f g h ψ r G H := by
  obtain ⟨X,Y,hx,hy,e,hs,hi,_,ep⟩ := hc
  obtain ⟨j,hj,ej⟩ := planar_inverse hr
  let A : Plane → Columns d := fun p => transverse (f ∘ X) (j p).1
  let C : Plane → Columns d := fun p => transverse (f ∘ Y) (j p).2
  have pl : Continuous (planar r) := by unfold planar alpha beta height; fun_prop
  have pe : planar r (r,r) = alpha r := by simp [planar,← end_eq r hr]
  have je : j (alpha r) = (r,r) := pe ▸ ej.self_of_nhds
  have jt : Tendsto j (𝓝 (alpha r)) (𝓝 (r,r)) :=
    je ▸ hj.self_of_nhds.continuousAt.tendsto
  have diag := diagonal hd ht hf hx hy e hs hi
  refine ⟨A,C,fun G H eg eh => ⟨?_,?_,?_⟩⟩
  · refine ⟨X,Y,hx,hy,e,hs,hi,fun _ => 1,fun _ => 1,fun _ => Or.inl rfl,
      fun _ => Or.inl rfl,?_⟩
    have pt : Tendsto (planar r) (𝓝 (r,r)) (𝓝 (alpha r)) := pe ▸ pl.tendsto (r,r)
    have cp : Continuous (fun p : Plane => (((p.1,0),(p.2,0)) : B (d+1) × B (d+1))) :=
      by fun_prop
    filter_upwards [ep,ej,pt.eventually eg,pt.eventually eh,(cp.tendsto (r,r)).eventually hs]
      with p hp jp gp kp sp
    refine ⟨hp,fun i => ?_⟩
    rw [gp,kp]
    simp [A,C,jp,transverse,(split_derivative sp).2.2,ContinuousLinearMap.coprod_apply]
  · filter_upwards [hj,eg.eventuallyEq_nhds,eh.eventuallyEq_nhds,
      ((continuous_fst.tendsto (r,r)).comp jt).eventually diag,
      ((continuous_snd.tendsto (r,r)).comp jt).eventually diag] with p sp gp kp dp dq
    exact ⟨(dp.1.1.comp p (contDiffAt_fst.comp p sp)).congr_of_eventuallyEq gp,
      (dq.1.2.comp p (contDiffAt_snd.comp p sp)).congr_of_eventuallyEq kp⟩
  · have ca : Continuous alpha := by unfold alpha; fun_prop
    have cb : Continuous beta := by unfold beta height; fun_prop
    have ct : Tendsto beta (𝓝 r) (𝓝 (alpha r)) := by rw [end_eq r hr]; exact cb.tendsto _
    have c₁ : Continuous (fun t : ℝ => (t,r)) := continuous_id.prodMk continuous_const
    have c₂ : Continuous (fun t : ℝ => (r,t)) := continuous_const.prodMk continuous_id
    filter_upwards [diag,(ca.tendsto r).eventually eg,ct.eventually eh,
      (c₁.tendsto r).eventually ej,(c₂.tendsto r).eventually ej] with t dt gt kt jt₁ jt₂
    rw [show planar r (t,r) = alpha t by simp [planar,← end_eq r hr]] at jt₁
    rw [show planar r (r,t) = beta t by simp [planar]] at jt₂
    rw [gt,kt]
    simpa only [A,C,jt₁,jt₂] using dt.2

theorem corner_germs : cornerGermsType := by
  intro d a M _ S L T _ hd _ ht f hf g h U ψ hc
  obtain ⟨_,_,_,_,_,_,_,_,h₀,h₁⟩ := hc
  obtain ⟨A,C,hac⟩ := local_germs hd ht hf (Or.inl rfl) h₀
  obtain ⟨D,E,hde⟩ := local_germs hd ht hf (Or.inr rfl) h₁
  let glue (X Y : Plane → Columns d) := fun p : Plane => if p.1 < 1/2 then X p else Y p
  refine ⟨glue A D,glue C E,?_⟩
  rintro r (rfl|rfl)
  · have he : ∀ᶠ p in 𝓝 (alpha 0), p.1 < 1/2 :=
      continuousAt_fst.eventually (gt_mem_nhds (by norm_num [alpha]))
    exact hac _ _ (he.mono fun _ hp => ite_eq_left hp) (he.mono fun _ hp => ite_eq_left hp)
  · have he : ∀ᶠ p in 𝓝 (alpha 1), 1/2 < p.1 :=
      continuousAt_fst.eventually (lt_mem_nhds (by norm_num [alpha]))
    exact hde _ _ (he.mono fun _ hp => ite_eq_right hp.not_gt) (he.mono fun _ hp => ite_eq_right hp.not_gt)

end JointTopology.DFrameCornerGerms
