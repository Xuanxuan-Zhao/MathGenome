import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.EulerLimit
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.EulerWeak
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

noncomputable section
open Filter Topology MeasureTheory Set
namespace FourVolumeAnalysis.AN09
universe u
namespace EulerWeak
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {B : Set (H × H)} {x a : H} {p : ℕ → ℝ} {N i j : ℕ} {t b : ℝ}

private theorem mono (hp : EulerGrid p N) (h : i ≤ j) (hj : j ≤ N) : p i ≤ p j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (sub_pos.mp (hp.2 k hj)).le

private theorem nn (hp : EulerGrid p N) (hi : i ≤ N) : 0 ≤ p i :=
  hp.1 ▸ mono hp (Nat.zero_le i) hi

private theorem cell (hp : EulerGrid p N) (ht : t ∈ Ioc 0 (p N)) :
    ∃ i < N, t ∈ Ioc (p i) (p (i+1)) := by
  induction N with
  | zero => simp [hp.1] at ht
  | succ n ih =>
    rcases lt_or_ge (p n) t with h|h
    · exact ⟨n,by omega,h,ht.2⟩
    obtain ⟨i,hi,h'⟩ := ih ⟨hp.1,fun j hj => hp.2 j (by omega)⟩ ⟨ht.1,h⟩
    exact ⟨i,by omega,h'⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem steps (hp : EulerGrid p N) (c : H) (f : ℕ → H) :
    ∃ g : ℝ → H, StronglyMeasurable g ∧ g 0 = c ∧
      ∀ i < N, ∀ t ∈ Ioc (p i) (p (i+1)), g t = f i := by
  classical
  induction N with
  | zero => exact ⟨fun _ => c, stronglyMeasurable_const, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,h0,h⟩ := ih ⟨hp.1,fun j hj => hp.2 j (by omega)⟩
    refine ⟨(Iic (p n)).piecewise g (fun _ => f n),
      hg.piecewise measurableSet_Iic stronglyMeasurable_const,
      (piecewise_eq_of_mem _ _ _ (show 0 ∈ Iic (p n) from nn hp (by omega))).trans h0, ?_⟩
    intro i hi t ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr ht.1)
    exact (piecewise_eq_of_mem (Iic (p n)) g (fun _ => f n) (ht.2.trans (mono hp hl (by omega)))).trans (h i hl t ht)

theorem weak_subsequence (f : ℕ → H) (C : ℝ) (hf : ∀ n, ‖f n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : H), StrictMono φ ∧
      ∀ g : H, Tendsto (fun n => inner ℝ g (f (φ n))) atTop (𝓝 (inner ℝ g w)) := by
  let K := (Submodule.span ℝ (range f)).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hs : TopologicalSpace.IsSeparable (K : Set H) :=
    (countable_range f).isSeparable.span.closure
  have : TopologicalSpace.SeparableSpace K := hs.separableSpace
  let y : ℕ → K := fun n => ⟨f n, Submodule.le_topologicalClosure _
    (Submodule.subset_span (mem_range_self n))⟩
  let D := InnerProductSpace.toDual ℝ K
  let F : ℕ → WeakDual ℝ K := fun n => StrongDual.toWeakDual (D (y n))
  have hF (n : ℕ) : F n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ K) C := by
    change dist (D (y n)) 0 ≤ C
    rw [dist_zero_right, D.norm_map]
    exact hf n
  obtain ⟨l,_,φ,hφ,hl⟩ := WeakDual.isSeqCompact_closedBall ℝ K 0 C hF
  obtain ⟨w,hw⟩ := D.surjective (WeakDual.toStrongDual l)
  refine ⟨φ,w,hφ,fun g => ?_⟩
  have h := ((WeakDual.eval_continuous (𝕜 := ℝ) (K.orthogonalProjectionOnto g)).tendsto l).comp hl
  change Tendsto (fun n => inner ℝ (y (φ n)) (K.orthogonalProjectionOnto g)) atTop
    (𝓝 (WeakDual.toStrongDual l (K.orthogonalProjectionOnto g))) at h
  rw [← hw] at h
  simp only [D, InnerProductSpace.toDual_apply_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h
  simpa only [real_inner_comm g] using h

private structure Data (B : Set (H × H)) (x a : H) (p : ℕ → ℝ) (N : ℕ) where
  z : ℝ → H
  v : ℝ → H
  d : ℕ → H
  mz : StronglyMeasurable z
  mv : StronglyMeasurable v
  z0 : z 0 = x
  v0 : v 0 = a
  state : ∀ i < N, ∀ t ∈ Ioc (p i) (p (i+1)), z t = eulerValue B x p (i+1)
  slope : ∀ i < N, ∀ t ∈ Ioc (p i) (p (i+1)), v t = d i
  graph : ∀ i < N, (eulerValue B x p (i+1), d i) ∈ B
  eq : ∀ i < N, eulerValue B x p i = eulerValue B x p (i+1) + (p (i+1) - p i) • d i
  bound : ∀ i < N, ‖d i‖ ≤ ‖a‖

omit [CompleteSpace H] in
private theorem build (hB : MAccretive B) (ha : (x,a) ∈ B) (hp : EulerGrid p N) :
    Nonempty (Data B x a p N) := by
  choose! d hd using fun i hi => (euler_increment hB ha hp i hi).2
  obtain ⟨z,mz,hz,sz⟩ := steps hp x (fun i => eulerValue B x p (i+1))
  obtain ⟨v,mv,hv,sv⟩ := steps hp a d
  exact ⟨⟨z,v,d,mz,mv,hz,hv,sz,sv,fun i hi => (hd i hi).1,
    fun i hi => (hd i hi).2.1, fun i hi => (hd i hi).2.2⟩⟩

variable (D : Data B x a p N) (hp : EulerPartition p N b)
include hp

private theorem onCell (ht : t ∈ Ioc 0 b) : ∃ i < N, t ∈ Ioc (p i) (p (i+1)) := by
  exact cell hp.1 (hp.2.symm ▸ ht)

include D
omit [CompleteSpace H] in
private theorem inGraph (ha : (x,a) ∈ B) (ht : t ∈ Icc 0 b) :
    (D.z t,D.v t) ∈ B ∧ ‖D.v t‖ ≤ ‖a‖ := by
  rcases ht.1.eq_or_lt with h|h
  · subst t; rw [D.z0,D.v0]; exact ⟨ha,le_rfl⟩
  obtain ⟨i,hi,hs⟩ := onCell hp ⟨h,ht.2⟩
  rw [D.state i hi t hs, D.slope i hi t hs]
  exact ⟨D.graph i hi,D.bound i hi⟩

omit [CompleteSpace H] in
private theorem zbound (hB : MAccretive B) (ha : (x,a) ∈ B) (ht : t ∈ Ioc 0 b) :
    ‖D.z t‖ ≤ ‖x‖ + ‖a‖ * b := by
  obtain ⟨i,hi,hs⟩ := onCell hp ht
  have h := eulerValue_between hB ha hp.1 (Nat.zero_le (i+1)) hi
  rw [eulerValue_zero,hp.1.1,sub_zero] at h
  rw [D.state i hi t hs]
  exact (norm_le_insert' _ x).trans (by
    have := h.trans (mul_le_mul_of_nonneg_left ((mono hp.1 hi le_rfl).trans_eq hp.2) (norm_nonneg _))
    linarith)

omit [CompleteSpace H] in
private theorem zerror (hB : MAccretive B) (ha : (x,a) ∈ B) (ht : t ∈ Ioc 0 b) :
    ‖D.z t - eulerStep B x p N t‖ ≤ ‖a‖ * eulerMesh p N := by
  obtain ⟨i,hi,hs⟩ := onCell hp ht
  rw [D.state i hi t hs]
  have hl : i ≤ eulerIndex p N t :=
    Nat.le_findGreatest (P := fun j => p j ≤ t) hi.le hs.1.le
  have hu : eulerIndex p N t ≤ i+1 := by
    by_contra! h
    have g := sub_pos.mp (hp.1.2 (i+1) (h.trans_le (eulerIndex_le _ _ _)))
    exact (hs.2.trans_lt (g.trans_le (mono hp.1 h (eulerIndex_le _ _ _)))).not_ge
      (eulerIndex_time hp.1 ht.1.le)
  exact (eulerValue_between hB ha hp.1 hu hi).trans (mul_le_mul_of_nonneg_left
    ((sub_le_sub_left (mono hp.1 hl (eulerIndex_le _ _ _)) _).trans (eulerMesh_bound p hi))
    (norm_nonneg _))

private theorem primitive_add (hv : IntegrableOn D.v (Ioc 0 b)) (hi : i < N)
    (ht : t ∈ Ioc (p i) (p (i+1))) :
    (∫ s in Ioc 0 t, D.v s) = (∫ s in Ioc 0 (p i), D.v s) + (t - p i) • D.d i := by
  have hi0 := nn hp.1 hi.le
  have ht' := ht.2.trans ((mono hp.1 hi le_rfl).trans_eq hp.2)
  rw [← Ioc_union_Ioc_eq_Ioc hi0 ht.1.le, setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hv.mono_set (Ioc_subset_Ioc le_rfl (ht.1.le.trans ht')))
    (hv.mono_set (Ioc_subset_Ioc hi0 ht'))]
  rw [setIntegral_congr_fun (g := fun _ => D.d i) measurableSet_Ioc
    (show EqOn D.v _ (Ioc (p i) t) from fun s hs => D.slope i hi s ⟨hs.1,hs.2.trans ht.2⟩),
    setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr ht.1.le)]

private theorem primitive_node (hv : IntegrableOn D.v (Ioc 0 b)) (hi : i ≤ N) :
    (∫ s in Ioc 0 (p i), D.v s) = x - eulerValue B x p i := by
  induction i with
  | zero => simp [hp.1.1]
  | succ i ih =>
    rw [primitive_add D hp hv hi ⟨sub_pos.mp (hp.1.2 i hi),le_rfl⟩,ih (Nat.le_of_succ_le hi),
      D.eq i hi]
    abel

private theorem primitive_error (hv : IntegrableOn D.v (Ioc 0 b)) (ht : t ∈ Ioc 0 b) :
    ‖(∫ s in Ioc 0 t, D.v s) - (x - D.z t)‖ ≤ ‖a‖ * eulerMesh p N := by
  obtain ⟨i,hi,hs⟩ := onCell hp ht
  rw [primitive_add D hp hv hi hs,primitive_node D hp hv hi.le,D.state i hi t hs,D.eq i hi]
  have he : x - (eulerValue B x p (i+1) + (p (i+1) - p i) • D.d i) +
      (t - p i) • D.d i - (x - eulerValue B x p (i+1)) =
      -((p (i+1) - t) • D.d i) := by
    simp only [sub_smul]
    abel
  rw [he,norm_neg,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2),mul_comm]
  exact mul_le_mul (D.bound i hi) ((sub_le_sub_left hs.1.le _).trans (eulerMesh_bound p hi))
    (sub_nonneg.mpr hs.2) (norm_nonneg _)

omit hp D
omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem strong {μ : Measure ℝ} [IsFiniteMeasure μ] {Z : ℕ → Lp H 2 μ} {U : Lp H 2 μ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ t ∂μ, ‖Z n t - U t‖ ≤ ε) :
    Tendsto Z atTop (𝓝 U) := by
  let C : ℝ := (measureUnivNNReal μ : ℝ) ^ (ENNReal.toReal 2)⁻¹
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun n : ℕ => C * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds (x := C) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds he)).exists
  filter_upwards [h (1/((k:ℝ)+1)) (by positivity)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_of_ae_bound (by positivity : 0 ≤ 1/((k:ℝ)+1)) ?_) hk
  filter_upwards [Lp.coeFn_sub (Z n) U,hn] with t ht ht'
  rw [ht]
  exact ht'

private theorem test {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Ioc 0 b))
    {V : ℕ → Lp H 2 μ} {w : Lp H 2 μ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : ∀ g : Lp H 2 μ, Tendsto (fun n => inner ℝ g (V (φ n))) atTop (𝓝 (inner ℝ g w)))
    {v : ℕ → ℝ → H} (hv : ∀ n, V n =ᵐ[μ] v n) (ht : t ≤ b) {y : H}
    (hy : Tendsto (fun n => ∫ s in Ioc 0 t, v n s) atTop (𝓝 y)) :
    y = ∫ s in Ioc 0 t, w s := by
  apply ext_inner_left ℝ
  intro g
  have hr : μ.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) := by
    rw [hμ, Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl ht)]
  have hi (n : ℕ) : (∫ s in Ioc 0 t, V n s ∂μ) = ∫ s in Ioc 0 t, v n s := by
    exact (integral_congr_ae (ae_restrict_of_ae (hv n))).trans (by rw [hr])
  have h := hw (indicatorConstLp 2 measurableSet_Ioc (measure_ne_top μ (Ioc 0 t)) g)
  simp only [L2.inner_indicatorConstLp_eq_inner_setIntegral, hi] at h
  rw [hr] at h
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := g)).inner (hy.comp hφ.tendsto_atTop)) h

end EulerWeak
open EulerWeak

set_option maxHeartbeats 1000000 in
theorem euler_weak :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : Set (H × H)}, MaximalMonotone B → ∀ {x a : H}, (x,a) ∈ B →
    ∀ {b : ℝ}, 0 < b → ∀ (p : ℕ → ℕ → ℝ) (N : ℕ → ℕ),
    (∀ n, EulerPartition (p n) (N n) b) →
    Tendsto (fun n => eulerMesh (p n) (N n)) atTop (𝓝 0) →
    let μ := volume.restrict (Ioc (0:ℝ) b)
    ∃ (u : ℝ → H) (z v : ℕ → ℝ → H) (U : Lp H 2 μ) (Z V : ℕ → Lp H 2 μ),
      ContinuousOn u (Icc 0 b) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ q k, EulerPartition q k b → eulerMesh q k < δ → ∀ t ∈ Icc (0:ℝ) b,
          ‖eulerStep B x q k t - u t‖ < ε) ∧
      (∀ n, z n 0 = x ∧ v n 0 = a) ∧
      (∀ n i, i < N n → ∀ t ∈ Ioc (p n i) (p n (i+1)),
        z n t = eulerValue B x (p n) (i+1) ∧
        eulerValue B x (p n) i = z n t + (p n (i+1) - p n i) • v n t) ∧
      (∀ n, ∀ t ∈ Icc (0:ℝ) b, (z n t,v n t) ∈ B ∧ ‖v n t‖ ≤ ‖a‖) ∧
      U =ᵐ[μ] u ∧ (∀ n, Z n =ᵐ[μ] z n) ∧ (∀ n, V n =ᵐ[μ] v n) ∧
      Tendsto Z atTop (𝓝 U) ∧
      ∃ (φ : ℕ → ℕ) (w : Lp H 2 μ), StrictMono φ ∧
        (∀ g : Lp H 2 μ, Tendsto (fun n => inner ℝ g (V (φ n))) atTop (𝓝 (inner ℝ g w))) ∧
        ∀ t ∈ Icc (0:ℝ) b, u t = x - ∫ s in Ioc 0 t, w s := by
  intro H _ _ _ B hB x a ha b hb p N hp hm μ
  have hA := maximalMonotone_iff_mAccretive.mp hB
  obtain ⟨S,h0,_,_,_,hc,_,hu⟩ := exists_euler_limit hA
  have hx : x ∈ closure (graphDomain B) := subset_closure (show x ∈ graphDomain B from ⟨a,ha⟩)
  let u := fun t => S t x
  have cu : ContinuousOn u (Icc 0 b) := (hc x hx).mono Icc_subset_Ici_self
  let D := fun n => Classical.choice (build hA ha (hp n).1)
  have ae : ∀ᵐ t ∂μ, t ∈ Ioc 0 b := ae_restrict_mem measurableSet_Ioc
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cu
  have mu : MemLp u 2 μ := MemLp.of_bound
    ((cu.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
    (ae.mono fun t ht => hC t (Ioc_subset_Icc_self ht))
  have mz (n : ℕ) : MemLp (D n).z 2 μ := MemLp.of_bound
    (D n).mz.aestronglyMeasurable _ (ae.mono fun _ ht => zbound (D n) (hp n) hA ha ht)
  have mv (n : ℕ) : MemLp (D n).v 2 μ := MemLp.of_bound
    (D n).mv.aestronglyMeasurable ‖a‖
    (ae.mono fun _ ht => (inGraph (D n) (hp n) ha (Ioc_subset_Icc_self ht)).2)
  let U := mu.toLp u
  let Z := fun n => (mz n).toLp (D n).z
  let V := fun n => (mv n).toLp (D n).v
  have hV (n : ℕ) : V n =ᵐ[μ] (D n).v := (mv n).coeFn_toLp
  have hZ (n : ℕ) : Z n =ᵐ[μ] (D n).z := (mz n).coeFn_toLp
  have hU : U =ᵐ[μ] u := mu.coeFn_toLp
  have small : Tendsto (fun n => ‖a‖ * eulerMesh (p n) (N n)) atTop (𝓝 0) := by
    simpa using hm.const_mul ‖a‖
  have close (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ t ∈ Ioc 0 b, ‖(D n).z t - u t‖ < ε := by
    obtain ⟨δ,hd,h⟩ := hu x hx b hb.le (ε/2) (half_pos he)
    filter_upwards [hm.eventually (gt_mem_nhds hd),small.eventually (gt_mem_nhds (half_pos he))]
      with n hn hsmall
    intro t ht
    exact (norm_sub_le_norm_sub_add_norm_sub _ (eulerStep B x (p n) (N n) t) _).trans_lt
      ((add_lt_add ((zerror (D n) (hp n) hA ha ht).trans_lt hsmall)
        (h _ _ (hp n) hn t (Ioc_subset_Icc_self ht)).1).trans_eq (add_halves ε))
  refine ⟨u,fun n => (D n).z,fun n => (D n).v,U,Z,V,cu,?_,
    fun n => ⟨(D n).z0,(D n).v0⟩,?_,fun n _ ht => inGraph (D n) (hp n) ha ht,
    hU,hZ,hV,?_,?_⟩
  · intro ε he
    obtain ⟨δ,hd,h⟩ := hu x hx b hb.le ε he
    exact ⟨δ,hd,fun q k hq hk t ht => (h q k hq hk t ht).1⟩
  · intro n i hi t ht
    dsimp only
    rw [(D n).state i hi t ht,(D n).slope i hi t ht]
    exact ⟨rfl,(D n).eq i hi⟩
  · apply strong
    intro ε he
    filter_upwards [close ε he] with n hn
    filter_upwards [ae,hZ n,hU] with t ht hz hu'
    rw [hz,hu']
    exact (hn t ht).le
  · have bd (n : ℕ) : ‖V n‖ ≤ (measureUnivNNReal μ : ℝ) ^ (ENNReal.toReal 2)⁻¹ * ‖a‖ := by
      apply Lp.norm_le_of_ae_bound (norm_nonneg _)
      filter_upwards [ae,hV n] with t ht hv
      rw [hv]
      exact (inGraph (D n) (hp n) ha (Ioc_subset_Icc_self ht)).2
    obtain ⟨φ,w,hφ,hw⟩ := weak_subsequence V _ bd
    refine ⟨φ,w,hφ,hw,?_⟩
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t; simp [u,h0 x hx]
    have ht' : t ∈ Ioc 0 b := ⟨h,ht.2⟩
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
    symm
    apply test (b := b) (V := V) rfl hφ hw (v := fun n => (D n).v) hV ht.2
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [close (ε/2) (half_pos he),small.eventually (gt_mem_nhds (half_pos he))]
      with n hn hs
    refine (dist_triangle _ (x - (D n).z t) _).trans_lt ?_
    rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev (u t)]
    exact (add_lt_add ((primitive_error (D n) (hp n) ((mv n).integrable (by norm_num)) ht').trans_lt hs)
      (hn t ht')).trans_eq (add_halves ε)

end FourVolumeAnalysis.AN09
