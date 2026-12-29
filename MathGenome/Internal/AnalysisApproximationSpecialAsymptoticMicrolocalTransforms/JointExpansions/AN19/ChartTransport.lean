import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ChartTransport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_03
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Filter Topology
open scoped ContDiff Distributions
namespace JointExpansions.AN19.ChartTransport
open ProperAction Adjoint KernelLimit AmplitudeReduction CompactSymbolTransform
open JointAnalysis.AN07 (splitCoords)
open private stage_space from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
open private splitStage splitCompact from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_03
variable {n q : ℕ} {A : SmoothAtlas n} {i j l k m : A.Index}
  {D : FrameBundle A q} {f g : A.Base → ℂ}

private def joined (C : Compacts (Base n)) : Compacts (E (n+n)) :=
  ⟨(splitCoords n n).symm '' (C : Set _), C.isCompact.image (splitCoords n n).symm.continuous⟩

private abbrev Stage {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Compacts V) := ContDiffMapSupportedIn V ℂ ⊤ C

private def joinStage (C : Compacts (Base n)) : Stage C →L[ℂ] Stage (joined C) := by
  let e := splitCoords n n
  let L := e.toContinuousLinearMap
  let T : Stage C →ₗ[ℂ] Stage (joined C) := {
    toFun := fun u => ⟨u ∘ L, u.contDiff.comp L.contDiff, fun x hx =>
      image_eq_zero_of_notMem_tsupport (f := u) (x := L x)
        (fun h => hx ⟨L x,u.tsupport_subset h,e.symm_apply_apply x⟩)⟩
    map_add' := fun _ _ => by ext; rfl
    map_smul' := fun _ _ => by ext; rfl }
  refine ⟨T, WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
    (ContDiffMapSupportedIn.withSeminorms ..) T (.of_real fun r => ⟨{r},‖L‖^r,fun u => ?_⟩)⟩
  simp only [Finset.sup_singleton]
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (by positivity) r (T u)).mpr
  intro x _
  change ‖iteratedFDeriv ℝ r (u ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right u.contDiff x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ) (by positivity)

/-- On each compact stage the graph is the intersection of the closed equations
obtained by evaluating at every point. Both stages use concatenated coordinates. -/
private theorem continuous_transport {U V : Opens (Base n)}
    (T : TestFunction U ℂ ⊤ →ₗ[ℂ] TestFunction V ℂ ⊤)
    (Y : Compacts (Base n)) (hy : (Y : Set _) ⊆ V.carrier)
    (hs : ∀ u, tsupport (T u) ⊆ (Y : Set _))
    (h : ∀ z, ∃ (w : Base n) (c : ℂ), ∀ u, T u z = c * u w) :
    Continuous T := by
  apply (TestFunction.continuous_iff_continuous_comp T).mpr
  intro C hc
  let e := splitCoords n n
  have sub {B : Compacts (Base n)} : (splitCompact (joined B) : Set _) ⊆ B.carrier := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [(splitCoords n n).apply_symm_apply]; exact hx
  let I := (TestFunction.ofSupportedInCLM ℂ (sub.trans hc)).comp (splitStage (joined C))
  let J := (TestFunction.ofSupportedInCLM ℂ (sub.trans hy)).comp (splitStage (joined Y))
  let L : Stage (joined C) →ₗ[ℂ] Stage (joined Y) := {
    toFun := fun u => joinStage Y ⟨T (I u),(T (I u)).contDiff,fun z hz =>
      image_eq_zero_of_notMem_tsupport (fun hz' => hz (hs _ hz'))⟩
    map_add' := by
      intro u v
      ext x
      change T (I (u+v)) (e x) = T (I u) (e x) + T (I v) (e x)
      rw [map_add,map_add]; rfl
    map_smul' := by
      intro c u
      ext x
      change T (I (c • u)) (e x) = c • T (I u) (e x)
      rw [map_smul,map_smul]; rfl }
  have cont : Continuous L := by
    apply ExpandedFA.P1.FspaceOpenGraph.closed_graph ℂ _ _ (stage_space _) (stage_space _)
    have graph : {p : Stage (joined C) × Stage (joined Y) | p.2 = L p.1} =
        ⋂ x : E (n+n), {p | p.2 x = T (I p.1) (e x)} := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      exact ⟨fun hp x => by rw [hp]; rfl, fun hp => ContDiffMapSupportedIn.ext hp⟩
    rw [graph]
    apply isClosed_iInter
    intro x
    obtain ⟨w,c,hw⟩ := h (e x)
    simp only [hw]
    change IsClosed {p : Stage (joined C) × Stage (joined Y) | p.2 x = c * p.1 (e.symm w)}
    apply isClosed_eq <;> fun_prop
  refine (J.continuous.comp (cont.comp (joinStage C).continuous)).congr ?_
  intro u
  have hu : I (joinStage C u) = TestFunction.ofSupportedIn hc u := by
    ext z
    change u (e (e.symm z)) = u z
    rw [e.apply_symm_apply]
  ext z
  change T (I (joinStage C u)) (e (e.symm z)) = T (TestFunction.ofSupportedIn hc u) z
  rw [hu,e.apply_symm_apply]


private abbrev Rect (A : SmoothAtlas n) (j l : A.Index) :=
  RectangleTest (patch A j) (patch A l)

private theorem weighted (h : Weights A i f g) (φ : Rect A j l) :
    ∃ θ : Rect A j l, (∀ z, θ z = φ z * f ((A.chart j).symm z.1) *
      g ((A.chart l).symm z.2)) ∧ tsupport θ ⊆ overlap A i j ×ˢ overlap A i l := by
  let P := fun z : Base n => ((A.chart j).symm z.1,(A.chart l).symm z.2)
  let w := fun z : Base n => φ z * f (P z).1 * g (P z).2
  have cp : ContinuousOn P (tsupport φ) :=
    ((A.chart j).continuousOn_symm.comp continuous_fst.continuousOn
      (fun _ hz => (φ.tsupport_subset hz).1)).prodMk
    ((A.chart l).continuousOn_symm.comp continuous_snd.continuousOn
      (fun _ hz => (φ.tsupport_subset hz).2))
  have sub : tsupport w ⊆ tsupport φ ∩ P ⁻¹' (tsupport f ×ˢ tsupport g) := by
    apply closure_minimal _ (cp.preimage_isClosed_of_isClosed (isClosed_tsupport _)
      ((isClosed_tsupport f).prod (isClosed_tsupport g)))
    intro z hz
    change φ z * f (P z).1 * g (P z).2 ≠ 0 at hz
    simp only [ne_eq,mul_eq_zero,not_or] at hz
    exact ⟨subset_tsupport φ hz.1.1,subset_tsupport f hz.1.2,subset_tsupport g hz.2⟩
  have sm : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport w
    · have hφ := φ.tsupport_subset (sub hz).1
      exact (φ.contDiff.contDiffAt.mul (((h.2.2.2.2.1 j).contDiffAt
        ((patch A j).isOpen.mem_nhds hφ.1)).comp z contDiffAt_fst)).mul
          (((h.2.2.2.2.2 l).contDiffAt ((patch A l).isOpen.mem_nhds hφ.2)).comp z contDiffAt_snd)
    apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hz] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  refine ⟨⟨w,sm,φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (fun _ hz => (sub hz).1),fun _ hz => φ.tsupport_subset (sub hz).1⟩,fun _ => rfl,?_⟩
  intro z hz
  obtain ⟨hp,hf,hg⟩ := sub hz
  exact ⟨⟨(φ.tsupport_subset hp).1,h.2.1 hf⟩,⟨(φ.tsupport_subset hp).2,h.2.2.2.1 hg⟩⟩

private theorem inv {x : E n} (hx : x ∈ overlap A j i) :
    (A.chart j).symm (transition A j i x) = (A.chart i).symm x :=
  (A.chart j).left_inv hx.2

private theorem comp {x : E n} (hx : x ∈ overlap A j i) (k : A.Index) :
    transition A k j (transition A j i x) = transition A k i x :=
  congrArg (A.chart k) (inv hx)

private theorem through {x : E n} (hx : x ∈ overlap A j i) (hk : x ∈ overlap A k i) :
    transition A j i x ∈ overlap A k j :=
  ⟨(A.chart j).map_source hx.2,show (A.chart j).symm (transition A j i x) ∈ (A.chart k).source by rw [inv hx]; exact hk.2⟩

private theorem jac {x : E n} (hx : x ∈ overlap A j i) (hk : x ∈ overlap A k i) :
    absJacobian (transition A k i) x =
      absJacobian (transition A k j) (transition A j i x) * absJacobian (transition A j i) x := by
  have op (a b : A.Index) : IsOpen (overlap A a b) :=
    (A.chart b).isOpen_inter_preimage_symm (A.chart a).open_source
  have diff (a b : A.Index) (t : E n) (ht : t ∈ overlap A a b) :
      DifferentiableAt ℝ (transition A a b) t :=
    ((A.smooth a b).contDiffAt ((op a b).mem_nhds ht)).differentiableAt (by simp)
  have he : transition A k i =ᶠ[𝓝 x] transition A k j ∘ transition A j i := by
    filter_upwards [(op j i).mem_nhds hx] with t ht
    exact (comp ht k).symm
  unfold absJacobian
  rw [he.fderiv_eq, fderiv_comp x (diff k j _ (through hx hk)) (diff j i _ hx),
    ← abs_mul, ← LinearMap.det_comp]
  rfl



private def expr (D : FrameBundle A q) (i j l : A.Index) (f g : A.Base → ℂ)
    (a b c d : Fin q) (φ : Rect A j l) : Base n → ℂ :=
  (overlap A j i ×ˢ overlap A l i).indicator (fun z =>
    D.S j i z.1 a c * D.S i l (transition A l i z.2) d b *
    (φ (transition A j i z.1, transition A l i z.2) *
      f ((A.chart j).symm (transition A j i z.1)) *
      g ((A.chart l).symm (transition A l i z.2))) *
    (absJacobian (transition A j i) z.1 : ℂ))

/-- The reference kernel supplies compact smooth tests. Only their prescribed
values are used, so the resulting map is independent of the reference. -/
private theorem transport (h : Weights A i f g) (ref : BundleKernel D D)
    (j l : A.Index) (a b c d : Fin q) :
    ∃ L : Rect A j l →L[ℂ] KernelTest (patch A i), ∀ φ,
      ⇑(L φ) = expr D i j l f g a b c d φ := by
  have ex (φ : Rect A j l) : ∃ ψ : KernelTest (patch A i),
      ⇑ψ = expr D i j l f g a b c d φ := by
    obtain ⟨θ,ht,hs⟩ := weighted h φ
    obtain ⟨ψ,hψ,_⟩ := ref.glue j l i i a b θ hs
    refine ⟨ψ c d,?_⟩
    refine (hψ c d).trans ?_
    simp only [expr,ht]
  choose L hl using ex
  have ev (z : Base n) : ∃ (w : Base n) (r : ℂ), ∀ φ, L φ z = r * φ w := by
    refine ⟨(transition A j i z.1, transition A l i z.2),?_⟩
    by_cases hz : z ∈ overlap A j i ×ˢ overlap A l i
    · refine ⟨D.S j i z.1 a c * D.S i l (transition A l i z.2) d b *
        f ((A.chart j).symm (transition A j i z.1)) *
        g ((A.chart l).symm (transition A l i z.2)) *
        (absJacobian (transition A j i) z.1 : ℂ),fun φ => ?_⟩
      rw [hl,expr,Set.indicator_of_mem hz]
      ring
    · exact ⟨0,fun φ => by rw [hl,expr,Set.indicator_of_notMem hz,zero_mul]⟩
  let T : Rect A j l →ₗ[ℂ] KernelTest (patch A i) := {
    toFun := L
    map_add' := by
      intro u v
      ext z
      obtain ⟨w,r,hr⟩ := ev z
      change L (u+v) z = L u z + L v z
      rw [hr,hr,hr]
      exact mul_add r (u w) (v w)
    map_smul' := by
      intro r u
      ext z
      obtain ⟨w,s,hs⟩ := ev z
      change L (r • u) z = r * L u z
      rw [hs,hs]
      exact mul_left_comm s r (u w) }
  let Y : Compacts (Base n) := ⟨(A.chart i '' tsupport f) ×ˢ (A.chart i '' tsupport g),
    (IsCompact.image_of_continuousOn h.1 ((A.chart i).continuousOn.mono h.2.1)).prod
    (IsCompact.image_of_continuousOn h.2.2.1 ((A.chart i).continuousOn.mono h.2.2.2.1))⟩
  refine ⟨⟨T,continuous_transport T Y ?_ ?_ ev⟩,hl⟩
  · rintro ⟨_,_⟩ ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
    exact ⟨(A.chart i).map_source (h.2.1 hx),(A.chart i).map_source (h.2.2.2.1 hy)⟩
  intro φ
  apply closure_minimal _ Y.isCompact.isClosed
  intro z hz
  change L φ z ≠ 0 at hz
  rw [hl,expr] at hz
  by_cases ho : z ∈ overlap A j i ×ˢ overlap A l i
  · rw [Set.indicator_of_mem ho,inv ho.1,inv ho.2] at hz
    simp only [ne_eq,mul_eq_zero,not_or] at hz
    exact ⟨⟨_,subset_tsupport f hz.1.2.1.2,(A.chart i).right_inv ho.1.1⟩,
      ⟨_,subset_tsupport g hz.1.2.2,(A.chart i).right_inv ho.2.1⟩⟩
  · exact (hz (Set.indicator_of_notMem ho _)).elim


private theorem combine (B C H F : Matrix (Fin q) (Fin q) ℂ)
    (a b r : Fin q) (u v w t s : ℂ) :
    (B * C) a r * (H * F) r b * (u * v * w) * (t * s) =
    ∑ c, ∑ d, C c r * H r d * (B a c * F d b * u * t * v * w) * s := by
  simp only [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => by ring

private theorem back {x : E n} (hx : x ∈ overlap A j i)
    (hk : transition A j i x ∈ overlap A k j) : x ∈ overlap A k i := by
  refine ⟨hx.1,?_⟩
  have h : (A.chart j).symm (transition A j i x) ∈ (A.chart k).source := hk.2
  rw [inv hx] at h
  exact h

/-- Transport through an intermediate pair of charts gives the same weighted
test after summing the two intermediate frame indices. -/
private theorem compatible (φ : Rect A j l)
    (hs : tsupport φ ⊆ overlap A k j ×ˢ overlap A m l)
    (a b r : Fin q) (ψ : Fin q → Fin q → Rect A k m)
    (hp : ∀ c d, ⇑(ψ c d) = (overlap A j k ×ˢ overlap A l m).indicator (fun z =>
        D.S j k z.1 a c * D.S m l (transition A l m z.2) d b *
        φ (transition A j k z.1, transition A l m z.2) *
        (absJacobian (transition A j k) z.1 : ℂ))) (z : Base n) :
    expr D i j l f g a b r r φ z =
      ∑ c, ∑ d, expr D i k m f g c d r r (ψ c d) z := by
  by_cases h : z ∈ overlap A j i ×ˢ overlap A l i
  · by_cases h' : z ∈ overlap A k i ×ˢ overlap A m i
    · have hu : (transition A k i z.1, transition A m i z.2) ∈
          overlap A j k ×ˢ overlap A l m := ⟨through h'.1 h.1,through h'.2 h.2⟩
      have hS := D.cocycle i m l (transition A l i z.2) (through h.2 h'.2)
        (through h.2 (show z.2 ∈ overlap A i i from
          ⟨h.2.1,(A.chart i).map_target h.2.1⟩))
      rw [comp h.2] at hS
      simp only [expr,Set.indicator_of_mem h,Set.indicator_of_mem h',hp,
        Set.indicator_of_mem hu,comp h'.1,comp h'.2,inv h.1,inv h.2,inv h'.1,inv h'.2]
      rw [← D.cocycle j k i z.1 h'.1 h.1,← hS,jac h'.1 h.1,Complex.ofReal_mul]
      exact combine _ _ _ _ _ _ _ _ _ _ _ _
    · have hz : φ (transition A j i z.1, transition A l i z.2) = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht =>
          h' ⟨back h.1 (hs ht).1,back h.2 (hs ht).2⟩
      simp [expr,Set.indicator_of_mem h,Set.indicator_of_notMem h',hz]
  · rw [expr,Set.indicator_of_notMem h]
    symm
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    by_cases h' : z ∈ overlap A k i ×ˢ overlap A m i
    · have hu : (transition A k i z.1, transition A m i z.2) ∉
          overlap A j k ×ˢ overlap A l m :=
        fun ht => h ⟨back h'.1 ht.1,back h'.2 ht.2⟩
      rw [expr,Set.indicator_of_mem h',hp,Set.indicator_of_notMem hu]
      simp
    · exact Set.indicator_of_notMem h' _


theorem exists_lift : Expected.exists_lift := by
  intro n q A D i f g h ref K
  choose L hl using transport h ref
  let V (j l : A.Index) (a b : Fin q) : Rect A j l →L[ℂ] ℂ :=
    ∑ r, K.comp (L j l a b r r)
  have hv (j l : A.Index) (a b : Fin q) (φ : Rect A j l) :
      V j l a b φ = ∑ r, K (L j l a b r r φ) := by
    simp only [V,sum_apply,ContinuousLinearMap.comp_apply]
  refine ⟨⟨V,?_⟩,?_⟩
  · intro j l k m a b φ hs
    obtain ⟨ψ,hp,_⟩ := ref.glue j l k m a b φ hs
    refine ⟨ψ,hp,?_⟩
    have eq (r : Fin q) : L j l a b r r φ =
        ∑ c, ∑ d, L k m c d r r (ψ c d) := by
      ext z
      let ev : KernelTest (patch A i) →+ ℂ :=
        ⟨⟨fun u => u z,rfl⟩,fun _ _ => rfl⟩
      change _ = ev _
      simp only [map_sum]
      change L j l a b r r φ z = ∑ c, ∑ d, L k m c d r r (ψ c d) z
      simp only [hl]
      exact compatible φ hs a b r ψ hp z
    simp only [hv,eq,map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  · intro j l a b φ
    exact ⟨fun c d => L j l a b c d φ,fun c d => hl j l a b c d φ,hv j l a b φ⟩

end JointExpansions.AN19.ChartTransport
