import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GAreaMaximizer
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBlaschke
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyRows

open MeasureTheory Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
universe u
namespace A056.Geometry

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type} [Fintype ι]

private theorem offsetRadius (u : ι → V) (w : ι → ℝ)
    (hd : 2 ≤ Module.finrank ℝ V) (hs : Submodule.span ℝ (Set.range u) = ⊤)
    (hw : ∀ i, 0 < w i) (hz : ∑ i, w i • u i = 0) :
    Nonempty ι ∧ ∃ R : ℝ, ∀ a : ι → ℝ, (∀ i, w i * a i ≤ 1) →
      rowPolyhedron u a ⊆ closedBall 0 R := by
  classical
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  have dir (z : V) (hz' : ‖z‖ = 1) : ∃ i, 0 < w i * ⟪u i,z⟫ := by
    by_contra! h
    have sum : ∑ i, w i * ⟪u i,z⟫ = 0 := by
      simp_rw [← real_inner_smul_left, ← sum_inner, hz, inner_zero_left]
    have all := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp sum
    have le : Submodule.span ℝ (Set.range u) ≤ (ℝ ∙ z)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        ((mul_eq_zero.mp (all i (Finset.mem_univ i))).resolve_left (hw i).ne')
    rw [hs] at le
    have he := Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (le (show z ∈ (⊤ : Submodule ℝ V) from Submodule.mem_top))
    simp [real_inner_self_eq_norm_sq, hz'] at he
  have sne : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have ne : Nonempty ι := by
    obtain ⟨z,hz'⟩ := sne
    exact (dir z (by simpa using hz')).nonempty
  let F (z : V) := Finset.univ.sup' Finset.univ_nonempty fun i => w i * ⟪u i,z⟫
  have hc : Continuous F := Continuous.finset_sup'_apply
    (f := fun i (z : V) => w i * ⟪u i,z⟫) Finset.univ_nonempty
    fun i _ => continuous_const.mul (continuous_const.inner continuous_id)
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn sne hc.continuousOn
  obtain ⟨j,hj⟩ := dir v (by simpa using hv)
  have pos : 0 < F v := hj.trans_le (Finset.le_sup'
    (fun i => w i * ⟪u i,v⟫) (Finset.mem_univ j))
  refine ⟨ne,1 / F v, ?_⟩
  intro a ha x hx
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ pos]
  by_cases h : x = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  let z := ‖x‖⁻¹ • x
  have hzs : z ∈ sphere (0 : V) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => w i * ⟪u i,z⟫
  have hi : F v ≤ w i * ⟪u i,z⟫ := (hmin hzs).trans he.le
  unfold z at hi
  rw [real_inner_smul_right, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ hn, mul_comm] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (hx i) (hw i).le).trans (ha i))

variable [MeasurableSpace V] [BorelSpace V]

private theorem comparisonBall {s : ℝ} (hs : 0 < s) :
    volume (closedBall (0 : V) s⁻¹) =
      κ (Module.finrank ℝ V) / ENNReal.ofReal s ^ Module.finrank ℝ V := by
  have hb : volume (ball (0 : V) 1) = ω (Module.finrank ℝ V) := by
    unfold ω
    rw [← (volume_coordinates (V := V)).measure_preimage measurableSet_ball.nullMeasurableSet]
    congr 1
    ext x
    simp
  rw [Measure.addHaar_closedBall _ _ (by positivity), hb, κ_eq_ω,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hs, ← ENNReal.inv_pow,
    mul_comm, div_eq_mul_inv]

private theorem maximizeRows (u : ι → V) (w : ι → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hw : ∀ i, 0 < w i) (R : ℝ)
    (bound : ∀ a : ι → ℝ, (∀ i, w i * a i ≤ 1) → rowPolyhedron u a ⊆ closedBall 0 R)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hn : ∑ i, w i * c i = 1) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, w i * a i = 1 ∧
      IsCompact (rowPolyhedron u a) ∧
      ∀ b : ι → ℝ, (∀ i, 0 ≤ b i) → ∑ i, w i * b i = 1 →
        volume (rowPolyhedron u b) ≤ volume (rowPolyhedron u a) := by
  classical
  let A := Set.Icc (0 : ι → ℝ) (fun i => 1 / w i) ∩
    {a : ι → ℝ | ∑ i, w i * a i = 1}
  have ca : IsCompact A := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_apply i)) continuous_const)
  let B := {K : ConvexBody V | (K : Set V) ⊆ closedBall (0 : V) R}
  let S := (A ×ˢ B) ∩ {p : (ι → ℝ) × ConvexBody V | ∀ i, bodySupport p.2 (u i) ≤ p.1 i}
  have cs : IsCompact S := by
    apply (ca.prod (isCompact_bodies_closedBall (0 : V) R)).inter_right
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    have lip : LipschitzWith 1 (fun K : ConvexBody V => bodySupport K (u i)) := by
      apply LipschitzWith.of_dist_le_mul
      intro K L
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      exact (dist_le_iff_support K L _ dist_nonneg).mp le_rfl _ (hu i)
    exact isClosed_le (lip.continuous.comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)
  have pair (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hn' : ∑ i, w i * a i = 1) :
      ∃ K : ConvexBody V, (K : Set V) = rowPolyhedron u a ∧ (a,K) ∈ S := by
    have hle (i : ι) : w i * a i ≤ 1 :=
      (Finset.single_le_sum (f := fun j => w j * a j)
        (fun j _ => mul_nonneg (hw j).le (ha j)) (Finset.mem_univ i)).trans hn'.le
    have sub := bound a hle
    have hp : IsPolyhedron (rowPolyhedron u a) := ⟨ι,inferInstance,u,a,rfl⟩
    have cp := (isCompact_closedBall _ _).of_isClosed_subset hp.isClosed sub
    let K : ConvexBody V := ⟨_,hp.convex,cp,0,fun i => by simpa using ha i⟩
    refine ⟨K,rfl,⟨⟨⟨ha,fun i => (le_div_iff₀ (hw i)).mpr (by rw [mul_comm]; exact hle i)⟩,
      hn'⟩, sub⟩, ?_⟩
    intro i
    obtain ⟨x,hx,he⟩ := (support_max K (u i)).1
    exact he.ge.trans (by change ⟪x,u i⟫ ≤ a i; rw [real_inner_comm]; exact hx i)
  obtain ⟨L,_,hL⟩ := pair c hc hn
  obtain ⟨⟨a,K⟩,hk,hm⟩ := cs.exists_isMaxOn ⟨(c,L),hL⟩
    (continuous_body_volume.comp continuous_snd).continuousOn
  have ha : ∀ i, 0 ≤ a i := hk.1.1.1.1
  have hn' : ∑ i, w i * a i = 1 := hk.1.1.2
  obtain ⟨P,he,_⟩ := pair a ha hn'
  have sub : (K : Set V) ⊆ rowPolyhedron u a := by
    intro x hx i
    rw [real_inner_comm]
    exact (inner_le_bodySupport (K := K) hx _).trans (hk.2 i)
  refine ⟨a,ha,hn',he ▸ P.isCompact,?_⟩
  intro b hb hbn
  obtain ⟨Q,hQ,hmem⟩ := pair b hb hbn
  rw [← hQ]
  exact (show volume (Q : Set V) ≤ volume (K : Set V) from hm hmem).trans (measure_mono sub)
theorem areaMaximizer :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι] (u : ι → V) (w : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective u → (∀ i, ‖u i‖ = 1) →
    Submodule.span ℝ (Set.range u) = ⊤ → (∀ i, 0 < w i) → ∑ i, w i • u i = 0 →
    ∃ (a : ι → ℝ) (K : ConvexBody V), (∀ i, 0 < a i) ∧ ∑ i, w i * a i = 1 ∧
      (K : Set V) = rowPolyhedron u a ∧ (0 : V) ∈ interior (K : Set V) ∧
      (∀ b : ι → ℝ, (∀ i, 0 ≤ b i) → ∑ i, w i * b i = 1 →
        volume (rowPolyhedron u b) ≤ volume (K : Set V)) ∧
      κ (Module.finrank ℝ V) / (ENNReal.ofReal (∑ i, w i)) ^ Module.finrank ℝ V ≤
        volume (K : Set V) ∧ ∑ i, w i * bodySupport K (u i) ≤ 1 := by
  classical
  intro V _ _ _ _ _ ι _ u w hd _ hu hs hw hz
  obtain ⟨ne,R,bound⟩ := offsetRadius u w hd hs hw hz
  have sw : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  let r := (∑ i, w i)⁻¹
  have hr : 0 < r := inv_pos.mpr sw
  have hn : ∑ i, w i * r = 1 := by
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ sw.ne'
  obtain ⟨a,ha,han,cp,hm⟩ := maximizeRows u w hu hw R bound (fun _ => r) (fun _ => hr.le) hn
  have lower : volume (closedBall (0 : V) r) ≤ volume (rowPolyhedron u a) := by
    refine le_trans (measure_mono ?_) (hm (fun _ => r) (fun _ => hr.le) hn)
    intro x hx i
    rw [mem_closedBall, dist_zero_right] at hx
    exact (real_inner_le_norm (u i) x).trans (by simpa [hu] using hx)
  have hp : IsPolyhedron (rowPolyhedron u a) := ⟨ι,inferInstance,u,a,rfl⟩
  obtain ⟨p,hp'⟩ := (volume_pos_iff_interior_nonempty _ cp hp.convex).mp
    ((measure_ball_pos volume (0 : V) hr).trans_le
      ((measure_mono ball_subset_closedBall).trans lower))
  let b := fun i => a i - ⟪u i,p⟫
  have eq : rowPolyhedron u b = (fun x => x + p) ⁻¹' rowPolyhedron u a := by
    ext x
    simp [rowPolyhedron,b,inner_add_right,le_sub_iff_add_le]
  have io : (0 : V) ∈ interior (rowPolyhedron u b) := by
    rw [eq, mem_interior_iff_mem_nhds]
    exact (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp hp')
  have pos (i : ι) : 0 < b i := by
    obtain ⟨t,ht,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp io)
    have mem : (t/2) • u i ∈ ball (0 : V) t := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
      linarith
    have hi := sub mem i
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at hi
    linarith
  have normb : ∑ i, w i * b i = 1 := by
    simp only [b,mul_sub,Finset.sum_sub_distrib,han,← real_inner_smul_left,
      ← sum_inner,hz,inner_zero_left,sub_zero]
  have cb : IsCompact (rowPolyhedron u b) := by
    rw [eq, show (fun x => x + p) ⁻¹' rowPolyhedron u a =
        (fun x => x - p) '' rowPolyhedron u a by
          ext x
          exact ⟨fun h => ⟨x+p,h,add_sub_cancel_right x p⟩, by
            rintro ⟨y,hy,rfl⟩
            simpa using hy⟩]
    exact cp.image (continuous_id.sub continuous_const)
  have pb : IsPolyhedron (rowPolyhedron u b) := ⟨ι,inferInstance,u,b,rfl⟩
  let K : ConvexBody V := ⟨_,pb.convex,cb,0,interior_subset io⟩
  have vol : volume (K : Set V) = volume (rowPolyhedron u a) := by
    change volume (rowPolyhedron u b) = _
    rw [eq, measure_preimage_add_right]
  refine ⟨b,K,pos,normb,rfl,io,fun d h h' => (hm d h h').trans vol.ge,?_,?_⟩
  · rw [vol, ← comparisonBall (V := V) sw]
    exact lower
  · rw [← normb]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i).le
    obtain ⟨x,hx,he⟩ := (support_max K (u i)).1
    exact he.ge.trans (by change ⟪x,u i⟫ ≤ b i; rw [real_inner_comm]; exact hx i)

end A056.Geometry
