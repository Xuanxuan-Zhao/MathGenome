import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.FixedAtlas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_01
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology
namespace IndexGeometry.GEO12.D04_02
open RicciFlow RicciBounds
open private barrier from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciBounds

variable {M : Manifold}

theorem lowerBound_of_continuation (extend : Spec.continuation) : Spec.lowerBound := by
  intro n
  obtain ⟨C,hC⟩ := all_energy moving_terms n
  have e : EnergyAt n 0 (C 0) :=
    ⟨hC.1 0,fun dim cl g I cv f => hC.2 dim cl g I cv f 0⟩
  let c := 4 * (C 0 + 1)
  have hc : 0 < c := by unfold c; linarith [e.1]
  refine ⟨c,hc,?_⟩
  intro M dim cl g T hT flow maximal a ha
  by_contra! small
  apply maximal
  apply extend cl g T hT flow
  let : CompactSpace M := cl.1
  have cv : Convex ℝ (Ico 0 T) := convex_Ico _ _
  have sub : Icc 0 a ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt ha.2⟩
  have cont := (e.2 dim cl g _ cv flow).1.mono
    (Set.prod_mono sub (Subset.rfl : (univ : Set M) ⊆ univ))
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).bddAbove_image cont
  have early (t : ℝ) (ht : t ∈ Icc 0 a) (x : M) : rmNorm (g t) x ≤ Real.sqrt A := by
    rw [← jetNorm_zero]
    exact Real.le_sqrt_of_sq_le (hA ⟨(t,x),⟨ht,mem_univ _⟩,rfl⟩)
  let B := peak (g a)
  have hb : 0 ≤ B := by
    apply le_csSup _ (mem_insert ..)
    refine ⟨Real.sqrt A,?_⟩
    rintro u (rfl | ⟨x,rfl⟩)
    · exact Real.sqrt_nonneg _
    exact early a ⟨ha.1,le_rfl⟩ x
  let k := c * B^2
  have hk : 0 ≤ k := mul_nonneg hc.le (sq_nonneg _)
  have hsmall : B * (c * (T-a)) < 1 :=
    (lt_div_iff₀ (mul_pos hc (sub_pos.mpr ha.2))).mp small
  have line (s : ℝ) (hs : s < T) : B + k*(s-a) ≤ 2*B := by
    have h := mul_le_mul_of_nonneg_left hsmall.le hb
    have h' := mul_le_mul_of_nonneg_left (sub_le_sub_right hs.le a) hk
    unfold k at *
    nlinarith only [h,h']
  refine ⟨max (Real.sqrt A) (2*B),?_⟩
  intro t ht x
  rcases le_total t a with h|h
  · exact le_max_of_le_left (early t ⟨ht.1,h⟩ x)
  have : Nonempty M := ⟨x⟩
  apply le_max_of_le_right
  refine ((peak_isGreatest (g t) cl).2 (mem_range_self x)).trans
    ((barrier e dim cl g _ cv flow a t ha ht h k hk ?_).trans (line t ht.2))
  intro s hs
  have hsq := pow_le_pow_left₀ (add_nonneg hb (mul_nonneg hk (sub_nonneg.mpr hs.1)))
    (line s (hs.2.trans_lt ht.2)) 2
  refine (mul_le_mul_of_nonneg_left hsq e.1).trans ?_
  change C 0 * (2*B)^2 ≤ 4 * (C 0 + 1) * B^2
  nlinarith only [sq_nonneg B]

open Geometry

lemma jets_eq (g : RiemannianMetric M) (m : ℕ) :
    FixedAtlas.jet g (FixedAtlas.curvatureForm g) m = jet g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [FixedAtlas.jet, ih]
    funext x v
    rw [jet]
    rfl

lemma operator_bound (g : RiemannianMetric M) (m : ℕ) (C : ℝ)
    (h : ∀ x, jetNorm g m x ≤ C) :
    FixedAtlas.Bound g (FixedAtlas.jet g (FixedAtlas.curvatureForm g) m)
      ((Fintype.card (Fin (4+m) → Fin M.dim) : ℝ) * C) := by
  classical
  rw [jets_eq]
  intro x v
  obtain ⟨b,hb⟩ := FixedAtlas.frame_dual g x
  have one : matAt (g.g x) b = 1 := by
    ext i j
    simp [matAt, ← hb, Module.Basis.coord_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have res : Resolves g x b := by
    intro F h₁ h₂
    have tr := trace_matAt g x (bilinearize F h₁ h₂) b (by rw [one]; simp)
    rw [one] at tr
    simpa [Matrix.one_apply, bilinearize] using tr
  have coord (i : Fin M.dim) (w : Tangent M x) :
      |b.coord i w| ≤ FixedAtlas.size g x w := by
    rw [hb]
    have u : FixedAtlas.size g x (b i) = 1 := by
      simp [FixedAtlas.size, ← hb, Module.Basis.coord_apply]
    simpa only [u,one_mul] using FixedAtlas.metric_pair g x (b i) w
  let L := (jets g m).val x
  have span : (fun i => ∑ j, b.coord j (v i) • b j) = v := funext fun i => b.sum_repr _
  rw [← jets_apply]
  change |L v| ≤ _
  conv_lhs => rw [← span]
  rw [L.map_sum (fun i j => b.coord j (v i) • b j)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_assoc, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [L.map_smul_univ (fun i => b.coord (I i) (v i)) (fun i => b (I i)),
    smul_eq_mul, abs_mul, Finset.abs_prod, mul_comm C]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => coord _ _))
    ?_ (abs_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  unfold L
  rw [jets_apply]
  exact (jet_component g res m I).trans (h x)

theorem tail_controls (cl : Closed M) (g : ℝ → RiemannianMetric M) {T a B : ℝ}
    (ha : 0 < a) (flow : IsFlow g (Ico 0 T))
    (bound : ∀ t ∈ Ico 0 T, ∀ x, rmNorm (g t) x ≤ B) :
    ∃ K, FixedAtlas.Controls g (Ico a T) K := by
  choose C hC using fun m => delayed M.dim m B a ha
  refine ⟨fun m => (Fintype.card (Fin (4+m) → Fin M.dim) : ℝ) * C m,?_⟩
  intro t ht m
  have hT := ha.trans_le ht.1 |>.trans ht.2
  exact operator_bound _ m _ (hC m rfl cl g _ (convex_Ico _ _) flow bound
    0 ⟨le_rfl,hT⟩ t ⟨ha.le.trans ht.1,ht.2⟩ (by simpa using ht.1))


open FixedAtlas

theorem tail_estimates (cl : Closed M) (g : ℝ → RiemannianMetric M) {T a B : ℝ}
    (ha : 0 < a) (hat : a < T) (flow : IsFlow g (Ico 0 T))
    (bound : ∀ t ∈ Ico 0 T, ∀ x, rmNorm (g t) x ≤ B) :
    ∃ (C : ℝ) (H : ℕ → ℕ → ℝ), 1 ≤ C ∧
      (∀ t ∈ Ico a T, Comparable (g a) (g t) C) ∧
      ∀ k, TimeBounds (g a) (Ico a T)
        (fun t => FixedAtlas.jet (g a) (metricForm (g t)) k) (H k) := by
  obtain ⟨K,hK⟩ := tail_controls cl g ha flow bound
  obtain ⟨C,A,H,hC,h⟩ := Support.fixedAtlas M.dim T K
  have sub : Ico a T ⊆ Ico 0 T := Ico_subset_Ico_left ha.le
  have f : IsFlow g (Ico a T) :=
    ⟨fun U ho X Y hx hy => (flow.1 U ho X Y hx hy).mono (Set.prod_mono sub Subset.rfl),
     fun t ht x v w => (flow.2 t (sub ht) x v w).mono sub⟩
  have length : ∀ s ∈ Ico a T, ∀ t ∈ Ico a T, |t-s| ≤ T := by
    rintro s ⟨hs,hs'⟩ t ⟨ht,ht'⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨cmp,_,tb⟩ := h M rfl g _ (convex_Ico _ _) length f hK a ⟨le_rfl,hat⟩
  exact ⟨C,H,hC,cmp,tb⟩

lemma form_limit {r : ℕ} {a T : ℝ} (hat : a < T) {b : RiemannianMetric M}
    {F : ℝ → Form M r} {H : ℕ → ℝ} (bounds : TimeBounds b (Ico a T) F H)
    (x : M) (v : Fin r → Tangent M x) :
    ∃ L : ℝ, Tendsto (fun t => F t x v) (𝓝[<] T) (𝓝 L) := by
  obtain ⟨D,rfl,hD⟩ := bounds
  let K := H 1 * ∏ i, size b x (v i)
  have lip : LipschitzOnWith (Real.toNNReal K) (fun t => D 0 t x v) (Ico a T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun u => D 1 u x v) (fun u hu => (hD 0 u hu).2 x v)
      (fun u hu => by rw [Real.norm_eq_abs]; exact (hD 1 u hu).1 x v)
      (convex_Ico _ _) ht hs
    rw [dist_eq_norm,dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (norm_nonneg _))
  obtain ⟨u,hu,he⟩ := lip.extend_real
  refine ⟨u T,hu.continuous.continuousWithinAt.tendsto.congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT hat] with t ht
  exact (he ht).symm


lemma form_limit_rate {r : ℕ} {a T : ℝ} (hat : a < T) {b : RiemannianMetric M}
    {F : ℝ → Form M r} {H : ℕ → ℝ} (bounds : TimeBounds b (Ico a T) F H) :
    ∃ L : Form M r, (∀ x v, Tendsto (fun t => F t x v) (𝓝[<] T) (𝓝 (L x v))) ∧
      ∀ t ∈ Ico a T, Bound b (fun x v => L x v - F t x v) (H 1 * (T-t)) := by
  choose L hl using form_limit hat bounds
  refine ⟨L,hl,?_⟩
  obtain ⟨D,rfl,hD⟩ := bounds
  intro t ht x v
  rw [mul_right_comm, ← abs_of_pos (sub_pos.mpr ht.2)]
  refine le_of_tendsto_of_tendsto ((hl x v).sub_const (D 0 t x v)).abs
    (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const t).abs.const_mul _) ?_
  filter_upwards [Ico_mem_nhdsLT hat] with s hs
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun u => D 1 u x v) (fun u hu => (hD 0 u hu).2 x v)
    (fun u hu => by rw [Real.norm_eq_abs]; exact (hD 1 u hu).1 x v)
    (convex_Ico _ _) ht hs
  simpa only [Real.norm_eq_abs,id] using h

theorem positive_limit (cl : Closed M) (g : ℝ → RiemannianMetric M) {T B : ℝ}
    (hT : 0 < T) (flow : IsFlow g (Ico 0 T))
    (bound : ∀ t ∈ Ico 0 T, ∀ x, rmNorm (g t) x ≤ B) :
    ∃ G : ∀ x : M, Tangent M x →ₗ[ℝ] Cotangent M x,
      (∀ x v w, G x v w = G x w v) ∧
      (∀ x v, v ≠ 0 → 0 < G x v v) ∧
      ∀ x v w, Tendsto (fun t => (g t).g x v w) (𝓝[<] T) (𝓝 (G x v w)) := by
  let a := T / 2
  have hat : a < T := half_lt_self hT
  obtain ⟨C,H,hC,cmp,hb⟩ := tail_estimates cl g (half_pos hT) hat flow bound
  obtain ⟨L,hl,_⟩ := form_limit_rate hat (hb 0)
  let F (x : M) (v w : Tangent M x) := L x ![v,w]
  have lim (x : M) (v w : Tangent M x) :
      Tendsto (fun t => (g t).g x v w) (𝓝[<] T) (𝓝 (F x v w)) :=
    hl x ![v,w]
  have sym (x : M) (v w : Tangent M x) : F x v w = F x w v :=
    tendsto_nhds_unique (lim x v w) ((lim x w v).congr' (Eventually.of_forall
      fun s => (g s).symm x w v))
  let linear (x : M) (v : Tangent M x) : Cotangent M x := {
    toFun := F x v
    map_add' := fun u w => tendsto_nhds_unique (lim x v (u+w))
      (((lim x v u).add (lim x v w)).congr' (Eventually.of_forall
        fun s => (map_add ((g s).g x v) u w).symm))
    map_smul' := fun c w => tendsto_nhds_unique (lim x v (c • w))
      (((lim x v w).const_smul c).congr' (Eventually.of_forall
        fun s => (map_smul ((g s).g x v) c w).symm)) }
  refine ⟨fun x => bilinearize (F x) (fun w => ⟨linear x w,fun v => sym x v w⟩)
    (fun v => ⟨linear x v,fun _ => rfl⟩),sym,?_,lim⟩
  intro x v hv
  have lower : (g a).g x v v ≤ C * F x v v := by
    apply ge_of_tendsto ((lim x v v).const_mul C)
    filter_upwards [Ico_mem_nhdsLT hat] with s hs
    exact (cmp s hs x v).2
  exact pos_of_mul_pos_right ((g a).positive x v hv |>.trans_le lower) (by linarith : 0 ≤ C)


lemma local_uniform {r : ℕ} {a T : ℝ} (hat : a < T) {b : RiemannianMetric M}
    {F : ℝ → Form M r} {L : Form M r} {K : ℝ}
    (rate : ∀ t ∈ Ico a T, Bound b (fun x v => L x v - F t x v) (K * (T-t)))
    {U : Set M} (ho : IsOpen U) (V : Fin r → TangentField M)
    (hv : ∀ i, VectorFieldOn M U (V i)) :
    TendstoLocallyUniformlyOn (fun t y => F t y (fun i => V i y))
      (fun y => L y (fun i => V i y)) (𝓝[<] T) U := by
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro x hx
  rw [tendstoUniformlyOnFilter_iff_tendsto,tendsto_uniformity_iff_dist_tendsto_zero]
  let P (y : M) := ∏ i, size b y (V i y)
  have cp : ContinuousOn P U := by
    apply continuousOn_finsetProd
    intro i _
    exact (b.smooth _ ho _ _ (hv i) (hv i)).continuousOn.sqrt
  let l := (𝓝[<] T) ×ˢ (𝓝[U] x)
  have ht : Tendsto Prod.fst l (𝓝 T) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hp : Tendsto (fun q : ℝ × M => P q.2) l (𝓝 (P x)) :=
    (cp x hx).tendsto.comp tendsto_snd
  have hu : Tendsto (fun q : ℝ × M => K * (T-q.1) * P q.2) l (𝓝 0) := by
    simpa using ((ht.const_sub T).const_mul K).mul hp
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [show ∀ᶠ q : ℝ × M in l, q.1 ∈ Ico a T from
    tendsto_fst.eventually (Ico_mem_nhdsLT hat)] with q hq
  rw [Real.dist_eq]
  exact rate q.1 hq q.2 (fun i => V i q.2)

theorem mixed_limits {r : ℕ} {a T : ℝ} (hat : a < T) {b : RiemannianMetric M}
    {F : ℝ → Form M r} {H : ℕ → ℝ} (bounds : TimeBounds b (Ico a T) F H) :
    ∃ (D : ℕ → ℝ → Form M r) (L : ℕ → Form M r), D 0 = F ∧
      (∀ j t, t ∈ Ico a T → ∀ x v,
        HasDerivWithinAt (fun s => D j s x v) (D (j+1) t x v) (Ico a T) t) ∧
      ∀ j (U : Set M), IsOpen U → ∀ V : Fin r → TangentField M,
        (∀ i, VectorFieldOn M U (V i)) →
        TendstoLocallyUniformlyOn (fun t y => D j t y (fun i => V i y))
          (fun y => L j y (fun i => V i y)) (𝓝[<] T) U := by
  obtain ⟨D,h0,hD⟩ := bounds
  have shifted (j : ℕ) : TimeBounds b (Ico a T) (D j) (fun i => H (j+i)) :=
    ⟨fun i => D (j+i),rfl,fun i => hD (j+i)⟩
  choose L _ hL using fun j => form_limit_rate hat (shifted j)
  exact ⟨D,L,h0,fun j t ht => (hD j t ht).2,
    fun j _ ho V hv => local_uniform hat (hL j) ho V hv⟩

open scoped _root_.Manifold ContDiff

theorem restart (cl : Closed M) (G : RiemannianMetric M) (T : ℝ) :
    ∃ S > T, ∃ k : ℝ → RiemannianMetric M, k T = G ∧ IsFlow k (Icc T S) := by
  obtain ⟨b,hb,_,_,k,_,_,_,_,_,hk,f⟩ := D04_01.existence cl G G
  have hm : MapsTo (fun t => t-T) (Icc T (T+b)) (Icc 0 b) := by
    rintro t ⟨ht,ht'⟩
    exact ⟨sub_nonneg.mpr ht,by dsimp; linarith⟩
  refine ⟨T+b,by linarith,fun t => k (t-T),by simpa using hk,?_,?_⟩
  · intro U ho X Y hx hy
    have ha : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => p.1-T) (Icc T (T+b) ×ˢ U) := contMDiffOn_fst.sub contMDiffOn_const
    exact (f.1 U ho X Y hx hy).comp (ha.prodMk contMDiffOn_snd)
      (fun p hp => ⟨hm hp.1,hp.2⟩)
  · intro t ht x v w
    have hd : HasDerivWithinAt (fun u => u-T) 1 (Icc T (T+b)) t :=
      (hasDerivWithinAt_id t _).sub_const T
    simpa only [mul_one, Function.comp_def] using (f.2 _ (hm ht) x v w).comp t hd hm

def joinAt (g k : ℝ → RiemannianMetric M) (T t : ℝ) := if t < T then g t else k t

/-- Smoothness of the joined path suffices. At the seam use the derivative on the right. -/
theorem extend_of_smooth_join {T S : ℝ} (ht : 0 < T) (hs : T < S)
    {g k : ℝ → RiemannianMetric M} (fg : IsFlow g (Ico 0 T)) (fk : IsFlow k (Icc T S))
    (sm : SmoothMetrics (joinAt g k T) (Icc 0 S)) : ExtendsPast g T := by
  let j := joinAt g k T
  have l : EqOn j g (Ico 0 T) := fun _ h => ite_eq_left h.2
  have r : EqOn j k (Icc T S) := fun _ h => ite_eq_right (not_lt.mpr h.1)
  refine ⟨S,hs,j,⟨fun U ho X Y hx hy =>
    (sm U ho X Y hx hy).mono (Set.prod_mono Ico_subset_Icc_self Subset.rfl),?_⟩,l⟩
  intro t h x v w
  let F (s : ℝ) := (j s).g x v w
  have d : HasDerivWithinAt F (derivWithin F (Icc 0 S) t) (Icc 0 S) t :=
    (Deturck.MetricBundle.eval_time (D04_01.smooth_path sm)
      (Ico_subset_Icc_self h) x v w).differentiableWithinAt.hasDerivWithinAt
  suffices derivWithin F (Icc 0 S) t = -2 * ricci (j t) x v w by
    rw [this] at d
    exact d.mono Ico_subset_Icc_self
  rcases lt_or_ge t T with hlt|hle
  · have h' : t ∈ Ico 0 T := ⟨h.1,hlt⟩
    have sub : Ico 0 T ⊆ Icc 0 S := fun _ u => ⟨u.1,(u.2.trans hs).le⟩
    have df : HasDerivWithinAt F (-2 * ricci (g t) x v w) (Ico 0 T) t :=
      (fg.2 t h' x v w).congr_of_mem (fun u hu => by unfold F; rw [l hu]) h'
    rw [l h']
    exact ((d.mono sub).derivWithin (uniqueDiffOn_Ico 0 T t h')).symm.trans
      (df.derivWithin (uniqueDiffOn_Ico 0 T t h'))
  · have h' : t ∈ Icc T S := ⟨hle,h.2.le⟩
    have sub : Icc T S ⊆ Icc 0 S := Icc_subset_Icc_left ht.le
    have df : HasDerivWithinAt F (-2 * ricci (k t) x v w) (Icc T S) t :=
      (fk.2 t h' x v w).congr_of_mem (fun u hu => by unfold F; rw [r hu]) h'
    rw [r h']
    exact ((d.mono sub).derivWithin (uniqueDiffOn_Icc hs t h')).symm.trans
      (df.derivWithin (uniqueDiffOn_Icc hs t h'))


/-- All fixed spatial jets converge on smooth local fields, locally uniformly. -/
theorem spatial_limits (cl : Closed M) (g : ℝ → RiemannianMetric M) {T a B : ℝ}
    (ha : 0 < a) (hat : a < T) (flow : IsFlow g (Ico 0 T))
    (bound : ∀ t ∈ Ico 0 T, ∀ x, rmNorm (g t) x ≤ B) (m : ℕ) :
    ∃ L : Form M (2+m), ∀ U : Set M, IsOpen U → ∀ V : Fin (2+m) → TangentField M,
      (∀ i, VectorFieldOn M U (V i)) →
      ContinuousOn (fun y => L y (fun i => V i y)) U ∧
      TendstoLocallyUniformlyOn
        (fun t y => FixedAtlas.jet (g a) (metricForm (g t)) m y (fun i => V i y))
        (fun y => L y (fun i => V i y)) (𝓝[<] T) U := by
  obtain ⟨_,_,_,_,hb⟩ := tail_estimates cl g ha hat flow bound
  obtain ⟨L,_,hr⟩ := form_limit_rate hat (hb m)
  refine ⟨L,fun U ho V hv => ?_⟩
  have hu := local_uniform hat hr ho V hv
  refine ⟨hu.continuousOn (Eventually.frequently (Eventually.of_forall fun t => ?_)),hu⟩
  have hs : SmoothForm (metricForm (g t)) :=
    fun W hw X hx => (g t).smooth W hw _ _ (hx 0) (hx 1)
  exact ((smooth_jet (g a) (metric_linear (g t)) hs m).2 U ho V hv).continuousOn

open TensorCalculus Transport.Native

/-- Local scalar evaluations of fixed covariant derivatives and their finite sums. -/
inductive Tested (g : ℝ → RiemannianMetric M) (a : ℝ) (U : Set M) :
    (ℝ → M → ℝ) → Prop
  | eval (m : ℕ) (V : Fin (2+m) → TangentField M) (hv : ∀ i, VectorFieldOn M U (V i)) :
      Tested g a U (fun t y => FixedAtlas.jet (g a) (metricForm (g t)) m y (fun i => V i y))
  | add {f h} : Tested g a U f → Tested g a U h → Tested g a U (fun t y => f t y + h t y)
  | sum {n : ℕ} (f : Fin n → ℝ → M → ℝ) (h : ∀ i, Tested g a U (f i)) :
      Tested g a U (fun t y => ∑ i, f i t y)
  | congr {f h : ℝ → M → ℝ} : Tested g a U f → (∀ t, EqOn (h t) (f t) U) → Tested g a U h

namespace Tested
variable {g : ℝ → RiemannianMetric M} {a : ℝ} {U : Set M} {f : ℝ → M → ℝ}

lemma smooth (hf : Tested g a U f) (ho : IsOpen U) (t : ℝ) : ScalarOn M U (f t) := by
  induction hf with
  | eval m V hv =>
    have hs : SmoothForm (metricForm (g t)) :=
      fun W hw X hx => (g t).smooth W hw _ _ (hx 0) (hx 1)
    exact (smooth_jet (g a) (metric_linear (g t)) hs m).2 U ho V hv
  | add _ _ ih ik => exact ih.add ik
  | sum _ _ ih => exact fun y hy => ContMDiffWithinAt.sum fun i _ => ih i y hy
  | congr _ he ih => exact ih.congr (he t)

lemma directional (hf : Tested g a U f) (ho : IsOpen U)
    {X : TangentField M} (hx : VectorFieldOn M U X) :
    Tested g a U (fun t y => d (f t) y (X y)) := by
  induction hf with
  | eval m V hv =>
    let W : Fin (2+m+1) → TangentField M := Fin.cons X V
    have hw : ∀ i, VectorFieldOn M U (W i) := by
      intro i
      cases i using Fin.cases
      · exact hx
      · exact hv _
    let A := fun i => Function.update V i (nabla (g a) X (V i))
    have hA (i) : ∀ j, VectorFieldOn M U (A i j) :=
      update_smooth hv i (nabla_smooth (g a) ho hx (hv i))
    refine congr (add (eval (m+1) W hw) (sum _ (fun i => eval m (A i) (hA i)))) ?_
    intro t y hy
    have hs : SmoothForm (metricForm (g t)) :=
      fun Z hz Y hY => (g t).smooth Z hz _ _ (hY 0) (hY 1)
    obtain ⟨hl,hm⟩ := smooth_jet (g a) (metric_linear (g t)) hs m
    have e := spatial_eval (g a) y hl hm ho hy hx hv
    have ew : (fun i => W i y) = Fin.cons (X y) (fun i => V i y) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [FixedAtlas.jet,A,update_value]
    unfold fieldD at e
    rw [← ew] at e
    exact sub_eq_iff_eq_add.mp e.symm
  | add h k ih ik =>
    exact congr (add ih ik) fun t y hy =>
      d_add (diff_scalar_on ho hy (h.smooth ho t)) (diff_scalar_on ho hy (k.smooth ho t)) _
  | sum F h ih =>
    exact congr (sum _ ih) fun t y hy =>
      d_sum Finset.univ (fun i => F i t) (fun i => diff_scalar_on ho hy ((h i).smooth ho t)) _
  | congr _ he ih =>
    exact congr ih fun t y hy => d_congr ((he t).eventuallyEq_of_mem (ho.mem_nhds hy)) _

lemma joint_limit (hf : Tested g a U f) (ho : IsOpen U) (cl : Closed M) {T B : ℝ}
    (ha : 0 < a) (hat : a < T) (flow : IsFlow g (Ico 0 T))
    (bound : ∀ t ∈ Ico 0 T, ∀ x, rmNorm (g t) x ≤ B) :
    ∃ l : M → ℝ, ContinuousOn l U ∧ ∀ x ∈ U,
      Tendsto (Function.uncurry f) ((𝓝[<] T) ×ˢ (𝓝 x)) (𝓝 (l x)) := by
  induction hf with
  | eval m V hv =>
    obtain ⟨L,hL⟩ := spatial_limits cl g ha hat flow bound m
    obtain ⟨hc,hu⟩ := hL U ho V hv
    refine ⟨_,hc,fun x hx => ?_⟩
    exact ((hc.continuousAt (ho.mem_nhds hx)).tendsto.comp tendsto_snd).congr_uniformity
      (ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hu x hx)
  | add _ _ ih ik =>
    obtain ⟨l,hl,tl⟩ := ih
    obtain ⟨k,hk,tk⟩ := ik
    exact ⟨fun y => l y + k y,hl.add hk,fun x hx => (tl x hx).add (tk x hx)⟩
  | sum F _ ih =>
    choose l hl tl using ih
    refine ⟨fun y => ∑ i, l i y,continuousOn_finsetSum _ (fun i _ => hl i),fun x hx => ?_⟩
    exact tendsto_finsetSum _ fun i _ => tl i x hx
  | congr _ he ih =>
    obtain ⟨l,hl,tl⟩ := ih
    refine ⟨l,hl,fun x hx => (tl x hx).congr' ?_⟩
    filter_upwards [tendsto_snd.eventually (ho.eventually_mem hx)] with q hq
    exact (he q.1 hq).symm

end Tested

namespace Spatial
open Sobolev Localization.Bundle
variable {c : M} {U : Set M} {g : ℝ → RiemannianMetric M} {T a B : ℝ}

def region (c : M) (U : Set M) := (chart c).target ∩ (chart c).symm ⁻¹' U

lemma opened (cl : Closed M) (c : M) (ho : IsOpen U) : IsOpen (region c U) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => inter_mem
    ((Deturck.MetricBundle.target_open cl c).mem_nhds hy.1) ?_
  exact ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) c).continuousOn.continuousAt
    ((Deturck.MetricBundle.target_open cl c).mem_nhds hy.1)).preimage_mem_nhds
      (ho.mem_nhds hy.2)

def localize (c : M) (f : M → ℝ) : X M → ℝ := f ∘ (chart c).symm

lemma localize_smooth {f : M → ℝ} (hf : ScalarOn M U f) (c : M) :
    ContDiffOn ℝ ∞ (localize c f) (region c U) :=
  (hf.comp ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) c).mono inter_subset_left) (fun _ h => h.2)).contDiffOn

def dx (c : M) (i : Fin M.dim) (f : M → ℝ) (x : M) := d f x (Parabolic.Systems.axis c x i)

lemma localize_dx (cl : Closed M) (ho : IsOpen U) {f : M → ℝ} (hf : ScalarOn M U f)
    {y : X M} (hy : y ∈ region c U) (i : Fin M.dim) :
    localize c (dx c i f) y = fderiv ℝ (localize c f) y (Pi.single i 1) := by
  have hd := ((localize_smooth hf c).contDiffAt ((opened cl c ho).mem_nhds hy)).differentiableAt
    (by simp)
  have e := chart_differential ((chart c).map_target hy.1) f (by
    rw [(chart c).right_inv hy.1]; exact hd) i
  rw [(chart c).right_inv hy.1] at e
  exact e

def proj (M : Manifold) (i : Fin M.dim) : X M →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma expand (L : X M →L[ℝ] ℝ) : L = ∑ i, L (Pi.single i 1) • proj M i := by
  apply ContinuousLinearMap.ext
  intro v
  have ev : ∑ i, v i • (Pi.single i 1 : X M) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← ev]
  simp [map_sum,proj,mul_comm]

structure Tail (g : ℝ → RiemannianMetric M) (a T B : ℝ) : Prop where
  cl : Closed M
  ha : 0 < a
  hat : a < T
  flow : IsFlow g (Ico 0 T)
  bound : ∀ t ∈ Ico 0 T, ∀ x, rmNorm (g t) x ≤ B

variable {f : ℝ → M → ℝ} {l : M → ℝ}

lemma joint (h : Tail g a T B) (ho : IsOpen U) (hf : Tested g a U f)
    (hl : ∀ x ∈ U, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (l x))) :
    ContinuousOn l U ∧ ∀ x ∈ U,
      Tendsto (Function.uncurry f) ((𝓝[<] T) ×ˢ (𝓝 x)) (𝓝 (l x)) := by
  obtain ⟨k,hk,hk'⟩ := hf.joint_limit ho h.cl h.ha h.hat h.flow h.bound
  have eq : EqOn l k U := fun x hx => tendsto_nhds_unique (hl x hx)
    ((hk' x hx).comp (tendsto_id.prodMk tendsto_const_nhds))
  exact ⟨hk.congr eq,fun x hx => by rw [eq hx]; exact hk' x hx⟩

lemma gradient_limit (h : Tail g a T B) (ho : IsOpen U) (sub : U ⊆ (chart c).source)
    (hf : Tested g a U f)
    (hl : ∀ x ∈ U, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (l x))) :
    ∃ L : Fin M.dim → M → ℝ,
      (∀ i x, x ∈ U → Tendsto (fun t => dx c i (f t) x) (𝓝[<] T) (𝓝 (L i x))) ∧
      ∀ y ∈ region c U, HasFDerivAt (localize c l)
        (∑ i, localize c (L i) y • proj M i) y := by
  have tested (i : Fin M.dim) : Tested g a U (fun t => dx c i (f t)) :=
    hf.directional ho ((axis_smooth c i).mono sub)
  choose L hc hj using fun i => (tested i).joint_limit ho h.cl h.ha h.hat h.flow h.bound
  let D (y : X M) := ∑ i, localize c (L i) y • proj M i
  let Dt (t : ℝ) (y : X M) := ∑ i, localize c (dx c i (f t)) y • proj M i
  have op := opened h.cl c ho
  have conv : TendstoLocallyUniformlyOn Dt D (𝓝[<] T) (region c U) := by
    rw [op.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro y hy
    have hy' : (chart c).target ∈ 𝓝 y := (Deturck.MetricBundle.target_open h.cl c).mem_nhds hy.1
    have hinv := ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) c).continuousOn.continuousAt hy').tendsto
    let p := (𝓝[<] T) ×ˢ (𝓝 y)
    have back : Tendsto (fun z : ℝ × X M => (chart c).symm z.2) p (𝓝 ((chart c).symm y)) :=
      hinv.comp tendsto_snd
    have s : Tendsto (fun z : ℝ × X M => D z.2) p (𝓝 (D y)) :=
      tendsto_finsetSum _ fun i _ =>
        (((hc i).continuousAt (ho.mem_nhds hy.2)).tendsto.comp back).smul tendsto_const_nhds
    have t : Tendsto (Function.uncurry Dt) p (𝓝 (D y)) :=
      tendsto_finsetSum _ fun i _ =>
        ((hj i _ hy.2).comp (tendsto_fst.prodMk back)).smul tendsto_const_nhds
    exact (Uniform.tendsto_nhds_left.mp s).uniformity_trans (Uniform.tendsto_nhds_right.mp t)
  refine ⟨L,fun i x hx => (hj i x hx).comp (tendsto_id.prodMk tendsto_const_nhds),?_⟩
  intro y hy
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f := fun t => localize c (f t)) op conv ?_
    (fun z hz => hl _ hz.2) hy
  intro t z hz
  have hs := hf.smooth ho t
  have hd := ((localize_smooth hs c).contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
  have he : Dt t z = fderiv ℝ (localize c (f t)) z := by
    unfold Dt
    simp_rw [localize_dx h.cl ho hs hz]
    exact (expand _).symm
  rw [he]
  exact hd.hasFDerivAt

lemma regular (h : Tail g a T B) (ho : IsOpen U) (sub : U ⊆ (chart c).source)
    (hf : Tested g a U f)
    (hl : ∀ x ∈ U, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (l x))) (n : ℕ) :
    ContDiffOn ℝ n (localize c l) (region c U) := by
  induction n generalizing f l with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (joint h ho hf hl).1.comp ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) c).continuousOn.mono
      inter_subset_left) (fun _ hy => hy.2)
  | succ n ih =>
    obtain ⟨L,ht,hd⟩ := gradient_limit h ho sub hf hl
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (opened h.cl c ho)]
    refine ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have hs (i : Fin M.dim) : ContDiffOn ℝ n (localize c (L i)) (region c U) :=
      ih (hf.directional ho ((axis_smooth c i).mono sub)) (ht i)
    exact (ContDiffOn.sum (s := Finset.univ) (fun i _ => (hs i).smul
      (contDiffOn_const (c := proj M i)))).congr (fun y hy => (hd y hy).fderiv)

lemma metric_test (g : ℝ → RiemannianMetric M) (a : ℝ)
    {V W : TangentField M} (hv : VectorFieldOn M U V) (hw : VectorFieldOn M U W) :
    Tested g a U (fun t x => (g t).g x (V x) (W x)) := by
  refine Tested.eval 0 ![V,W] ?_
  intro i
  fin_cases i
  · exact hv
  · exact hw

theorem endpoint_metric (h : Tail g a T B) :
    ∃ G : RiemannianMetric M, ∀ x v w,
      Tendsto (fun t => (g t).g x v w) (𝓝[<] T) (𝓝 (G.g x v w)) := by
  obtain ⟨G,hs,hp,hl⟩ := positive_limit h.cl g (h.ha.trans h.hat) h.flow h.bound
  refine ⟨⟨G,hs,hp,?_⟩,hl⟩
  intro U ho V W hv hw x hx
  let D := U ∩ (chart x).source
  have od : IsOpen D := ho.inter (isOpen_extChartAt_source x)
  have xx : x ∈ D := ⟨hx,mem_extChartAt_source x⟩
  have ht := metric_test g a (hv.mono (show D ⊆ U from inter_subset_left)) (hw.mono inter_subset_left)
  let L := fun y => G y (V y) (W y)
  have hc : ContDiffOn ℝ ∞ (localize x L) (region x D) :=
    contDiffOn_infty.mpr (regular h od inter_subset_right ht (fun y _ => hl y _ _))
  have hy : chart x x ∈ region x D := ⟨(chart x).map_source xx.2,show (chart x).symm (chart x x) ∈ D by
    rw [(chart x).left_inv xx.2]; exact xx⟩
  have hh := hc.contDiffAt ((opened h.cl x od).mem_nhds hy)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hh.contMDiffAt.comp x (chart_smooth xx.2)).congr_of_eventuallyEq
  filter_upwards [od.mem_nhds xx] with y hy'
  exact congrArg L ((chart x).left_inv hy'.2).symm


lemma dx_limit (h : Tail g a T B) (ho : IsOpen U) (sub : U ⊆ (chart c).source)
    (hf : Tested g a U f) (hs : ScalarOn M U l)
    (hl : ∀ x ∈ U, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (l x)))
    (i : Fin M.dim) (x : M) (hx : x ∈ U) :
    Tendsto (fun t => dx c i (f t) x) (𝓝[<] T) (𝓝 (dx c i l x)) := by
  obtain ⟨L,ht,hd⟩ := gradient_limit h ho sub hf hl
  have hy : chart c x ∈ region c U := ⟨(chart c).map_source (sub hx),
    show (chart c).symm (chart c x) ∈ U by rw [(chart c).left_inv (sub hx)]; exact hx⟩
  have e := localize_dx h.cl ho hs hy i
  rw [(hd _ hy).fderiv] at e
  have eq : dx c i l x = L i x := by
    unfold localize at e
    simp only [Function.comp_apply] at e
    rw [(chart c).left_inv (sub hx)] at e
    simpa [proj,Pi.single_apply] using e
  rw [eq]
  exact ht i x hx

open Support.SpatialTimeDerivative
abbrev Expr (M : Manifold) := RiemannianMetric M → M → ℝ

def partialX (c : M) (i : Fin M.dim) (F : Expr M) : Expr M := fun b => dx c i (F b)

def Joint (U : Set M) (I : Set ℝ) (k : ℝ → RiemannianMetric M) (F : Expr M) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => F (k p.1) p.2) (I ×ˢ U)

structure Matching (g : ℝ → RiemannianMetric M) (a T : ℝ) (G : RiemannianMetric M)
    (c : M) (F : Expr M) : Prop where
  test : Tested g a (chart c).source (fun t => F (g t))
  smooth : ∀ b, ScalarOn M (chart c).source (F b)
  limit : ∀ x ∈ (chart c).source, Tendsto (fun t => F (g t) x) (𝓝[<] T) (𝓝 (F G x))
  joint : ∀ k I, Convex ℝ I → IsFlow k I → Joint (chart c).source I k F

variable {G : RiemannianMetric M} {F : Expr M}

lemma Matching.next (m : Matching g a T G c F) (h : Tail g a T B) (i : Fin M.dim) :
    Matching g a T G c (partialX c i F) := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  exact ⟨m.test.directional ho (axis_smooth c i),
    fun b => directional_smooth ho (m.smooth b) (axis_smooth c i),
    dx_limit h ho Subset.rfl m.test (m.smooth G) m.limit i,
    fun k I cv fk => spatialSmooth (F := fun t => F (k t)) ho cv (m.joint k I cv fk) (axis_smooth c i)⟩

lemma Matching.continuous (m : Matching g a T G c F) (h : Tail g a T B)
    {k : ℝ → RiemannianMetric M} {S : ℝ} (fk : IsFlow k (Icc T S)) (he : k T = G) :
    ContinuousOn (fun p : ℝ × M => F (joinAt g k T p.1) p.2)
      (Icc 0 S ×ˢ (chart c).source) := by
  let u := fun p : ℝ × M => F (joinAt g k T p.1) p.2
  have left : EqOn u (fun p => F (g p.1) p.2) (Ico 0 T ×ˢ (chart c).source) := by
    intro p hp
    simp only [u,joinAt,ite_eq_left hp.1.2]
  have right : ContinuousOn u (Icc T S ×ˢ (chart c).source) := by
    refine (m.joint k _ (convex_Icc _ _) fk).continuousOn.congr ?_
    intro p hp
    simp only [u,joinAt,ite_eq_right (not_lt.mpr hp.1.1)]
  intro p hp
  change ContinuousWithinAt u _ p
  rcases lt_trichotomy p.1 T with lt|eq|gt
  · apply ((m.joint g _ (convex_Ico _ _) h.flow).continuousOn.congr left p
      ⟨⟨hp.1.1,lt⟩,hp.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuousAt_fst.preimage_mem_nhds (gt_mem_nhds lt))] with q hq hl
    exact ⟨⟨hq.1.1,hl⟩,hq.2⟩
  · have hb := (Spatial.joint h (isOpen_extChartAt_source c) m.test m.limit).2 p.2 hp.2
    have hu : ContinuousWithinAt u (Iio T ×ˢ (univ : Set M)) p := by
      rw [ContinuousWithinAt,nhdsWithin_prod_eq,nhdsWithin_univ,eq]
      have ep : u p = F G p.2 := by simp [u,joinAt,eq,he]
      rw [ep]
      refine hb.congr' ?_
      filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with q hq
      simp only [Function.uncurry,u,joinAt,ite_eq_left (show q.1 < T from hq)]
    apply (hu.union (right p ⟨⟨eq.ge,hp.1.2⟩,hp.2⟩)).mono
    intro q hq
    exact (lt_or_ge q.1 T).imp (fun hl => ⟨hl,mem_univ _⟩) (fun hl => ⟨⟨hl,hq.1.2⟩,hq.2⟩)
  · apply (right p ⟨⟨gt.le,hp.1.2⟩,hp.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuousAt_fst.preimage_mem_nhds (lt_mem_nhds gt))] with q hq hl
    exact ⟨⟨le_of_lt hl,hq.1.2⟩,hq.2⟩


section Seam
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {f : ℝ × E → ℝ} {L : ℝ × E → ℝ × E →L[ℝ] ℝ} {S : ℝ}

lemma across (ho : IsOpen D) (ht : 0 < T) (hs : T < S)
    (hc : ContinuousOn f (Icc 0 S ×ˢ D))
    (hl : ContinuousOn L (Ioo 0 S ×ˢ D))
    (hd : ∀ p ∈ Ioo 0 S ×ˢ D, p.1 ≠ T → HasFDerivAt f (L p) p)
    (p : ℝ × E) (hp : p ∈ Ioo 0 S ×ˢ D) : HasFDerivAt f (L p) p := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp.2)
  have aux (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ S) (huv : u < v) (side : v ≤ T ∨ T ≤ u) :
      HasFDerivWithinAt f (L p) (Icc u v ×ˢ Metric.closedBall p.2 r) p := by
    let A := Ioo u v ×ˢ Metric.ball p.2 r
    have he : closure A = Icc u v ×ˢ Metric.closedBall p.2 r := by
      rw [closure_prod_eq,closure_Ioo huv.ne,closure_ball _ hr.ne']
    have sd (q : ℝ × E) (hq : q ∈ A) : HasFDerivAt f (L q) q := by
      apply hd q ⟨⟨hu.trans_lt hq.1.1,hq.1.2.trans_le hv⟩,sub (Metric.ball_subset_closedBall hq.2)⟩
      rcases side with h|h
      · exact (hq.1.2.trans_le h).ne
      · exact (h.trans_lt hq.1.1).ne'
    rw [← he]
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun q hq => (sd q hq).differentiableAt.differentiableWithinAt)
      ((convex_Ioo _ _).prod (convex_ball _ _)) (isOpen_Ioo.prod Metric.isOpen_ball) ?_ ?_
    · have ss : closure A ⊆ Icc 0 S ×ˢ D := by
        rw [he]
        exact Set.prod_mono (Icc_subset_Icc hu hv) sub
      exact fun q hq => (hc q (ss hq)).mono (subset_closure.trans ss)
    · refine ((hl.continuousAt ((isOpen_Ioo.prod ho).mem_nhds hp)).continuousWithinAt.tendsto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (sd q hq).fderiv.symm
  apply ((aux 0 T le_rfl hs.le ht (.inl le_rfl)).union
    (aux T S ht.le le_rfl hs (.inr le_rfl))).hasFDerivAt
  refine mem_of_superset (prod_mem_nhds (isOpen_Ioo.mem_nhds hp.1)
    (Metric.closedBall_mem_nhds p.2 hr)) ?_
  intro q hq
  exact (le_total q.1 T).imp (fun h => ⟨⟨hq.1.1.le,h⟩,hq.2⟩)
    (fun h => ⟨⟨h,hq.1.2.le⟩,hq.2⟩)
end Seam

def pull (c : M) (k : ℝ → RiemannianMetric M) (F : Expr M) (p : ℝ × X M) :=
  F (k p.1) ((chart c).symm p.2)

def rate (U : Set M) (F R : Expr M) :=
  ∀ (k : ℝ → RiemannianMetric M) I, Convex ℝ I → IsFlow k I →
    ∀ t ∈ I, ∀ x ∈ U, HasDerivWithinAt (fun s => F (k s) x) (R (k t) x) I t

variable {R : Expr M}

lemma rate_next (m : Matching g a T G c F) (hr : rate (chart c).source F R)
    (i : Fin M.dim) : rate (chart c).source (partialX c i F) (partialX c i R) := by
  intro k I cv fk t ht
  exact (spatialRate (F := fun s => F (k s)) (R := R (k t)) (isOpen_extChartAt_source c)
    cv ht (m.joint k I cv fk) (axis_smooth c i) (hr k I cv fk t ht)).2

def timeProj (M : Manifold) : ℝ × X M →L[ℝ] ℝ := ContinuousLinearMap.fst _ _ _
def spaceProj (M : Manifold) (i : Fin M.dim) : ℝ × X M →L[ℝ] ℝ :=
  (proj M i).comp (ContinuousLinearMap.snd _ _ _)

def total (c : M) (k : ℝ → RiemannianMetric M) (F R : Expr M) (p : ℝ × X M) :=
  pull c k R p • timeProj M + ∑ i, pull c k (partialX c i F) p • spaceProj M i

lemma total_deriv (m : Matching g a T G c F) (cl : Closed M)
    (hr : rate (chart c).source F R) {k : ℝ → RiemannianMetric M} {I : Set ℝ}
    (cv : Convex ℝ I) (fk : IsFlow k I) {p : ℝ × X M} (ht : I ∈ 𝓝 p.1)
    (hy : p.2 ∈ (chart c).target) :
    HasFDerivAt (pull c k F) (total c k F R p) p := by
  have hs : ContDiffOn ℝ ∞ (pull c k F) (I ×ˢ (chart c).target) :=
    ((m.joint k I cv fk).comp (contDiffOn_fst.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm c).comp contDiffOn_snd.contMDiffOn (fun _ hz => hz.2)))
      (fun q hq => ⟨hq.1,(chart c).map_target hq.2⟩)).contDiffOn
  have hd := ((hs.contDiffAt (prod_mem_nhds ht
    ((Deturck.MetricBundle.target_open cl c).mem_nhds hy))).differentiableAt (by simp)).hasFDerivAt
  let L := fderiv ℝ (pull c k F) p
  have et : L (1,0) = pull c k R p := by
    have dt : HasDerivAt (fun s => pull c k F (s,p.2)) (L (1,0)) p.1 :=
      HasFDerivAt.comp_hasDerivAt (l := pull c k F) p.1 hd
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact dt.unique ((hr k I cv fk p.1 (mem_of_mem_nhds ht) _ ((chart c).map_target hy)).hasDerivAt ht)
  let J : X M →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ ℝ (X M))
  have de : HasFDerivAt (localize c (F (k p.1))) J p.2 :=
    hd.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have ex (i : Fin M.dim) : J (Pi.single i 1) = pull c k (partialX c i F) p := by
    have e := localize_dx cl (isOpen_extChartAt_source c) (m.smooth (k p.1))
      (show p.2 ∈ region c (chart c).source from ⟨hy,(chart c).map_target hy⟩) i
    rw [de.fderiv] at e
    exact e.symm
  suffices L = total c k F R p by rw [← this]; exact hd
  apply ContinuousLinearMap.ext
  intro v
  have e : L v = v.1 * L (1,0) + J v.2 := by
    rw [← smul_eq_mul,← map_smul]
    change L v = L _ + L (0,v.2)
    rw [← map_add]
    simp
  rw [e,et,expand J]
  simp [total,timeProj,spaceProj,ex,mul_comm]

open Deturck Deturck.OrdinaryJet
def entry (c : M) (i j : Fin M.dim) : Expr M := fun b => Deturck.component b c i j

inductive Atom (c : M) : Expr M → Prop
  | base (i j : Fin M.dim) : Atom c (entry c i j)
  | step {F : Expr M} : Atom c F → ∀ i, Atom c (partialX c i F)

lemma Atom.matching (hf : Atom c F) (h : Tail g a T B)
    (lim : ∀ x v w, Tendsto (fun t => (g t).g x v w) (𝓝[<] T) (𝓝 (G.g x v w))) :
    Matching g a T G c F := by
  induction hf with
  | base i j =>
    have hi := axis_smooth c i
    have hj := axis_smooth c j
    have ho := isOpen_extChartAt_source (I := M.model) c
    exact ⟨metric_test g a hi hj,fun b => b.smooth _ ho _ _ hi hj,
      fun x _ => lim x _ _,fun _ _ _ fk => fk.1 _ ho _ _ hi hj⟩
  | step _ i ih => exact ih.next h i

lemma Atom.smooth (hf : Atom c F) (b : RiemannianMetric M) :
    ScalarOn M (chart c).source (F b) := by
  induction hf with
  | base i j => exact b.smooth _ (isOpen_extChartAt_source c) _ _ (axis_smooth c i) (axis_smooth c j)
  | step _ i ih => exact directional_smooth (isOpen_extChartAt_source c) ih (axis_smooth c i)

inductive Formula (c : M) : Expr M → Prop
  | atom {F : Expr M} : Atom c F → Formula c F
  | inverse (i j : Fin M.dim) : Formula c (fun b => OrdinaryJet.inv b c i j)
  | const (r : ℝ) : Formula c (fun _ _ => r)
  | add {F H : Expr M} : Formula c F → Formula c H → Formula c (fun b x => F b x + H b x)
  | sub {F H : Expr M} : Formula c F → Formula c H → Formula c (fun b x => F b x - H b x)
  | mul {F H : Expr M} : Formula c F → Formula c H → Formula c (fun b x => F b x * H b x)
  | sum (F : Fin M.dim → Expr M) : (∀ i, Formula c (F i)) → Formula c (fun b x => ∑ i, F i b x)
  | congr {F H : Expr M} : Formula c F → (∀ b, EqOn (H b) (F b) (chart c).source) → Formula c H

namespace Formula
lemma diff (hf : Formula c F) (b : RiemannianMetric M) {x : M} (hx : x ∈ (chart c).source) :
    DiffScalar x (F b) := by
  induction hf with
  | atom h => exact diff_scalar_on (isOpen_extChartAt_source c) hx (h.smooth b)
  | inverse i j => exact inv_diff b c x hx i j
  | const _ => exact mdifferentiableAt_const
  | add _ _ ih ik => exact ih.add ik
  | sub _ _ ih ik => exact ih.sub ik
  | mul _ _ ih ik => exact ih.mul ik
  | sum F _ ih =>
    apply (MDifferentiableAt.sum (t := Finset.univ) (f := fun i => F i b) fun i _ => ih i).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => (Finset.sum_apply _ _ _).symm
  | congr _ e ih => exact ih.congr_of_eventuallyEq ((e b).eventuallyEq_of_mem
      ((isOpen_extChartAt_source c).mem_nhds hx))

lemma neg (hf : Formula c F) : Formula c (fun b x => -F b x) := by
  exact congr ((const 0).sub hf) (fun b x _ => (zero_sub _).symm)

lemma half (hf : Formula c F) : Formula c (fun b x => F b x / 2) :=
  congr (hf.mul (const (2:ℝ)⁻¹)) (fun _ _ _ => div_eq_mul_inv _ _)

lemma derivative (hf : Formula c F) (i : Fin M.dim) : Formula c (partialX c i F) := by
  induction hf with
  | atom h => exact atom (h.step i)
  | inverse j k =>
    refine congr (sum _ (fun r => (inverse j r).mul (neg (sum _ (fun s =>
      (inverse s k).mul (atom ((Atom.base r s).step i))))))) ?_
    exact fun b x hx => solve_derivative b c x hx i j k
  | const r =>
    refine congr (const 0) ?_
    intro b x _
    simp [partialX,dx,d]
    rfl
  | add hf hg ih ik =>
    exact congr (ih.add ik) fun b x hx => d_add (hf.diff b hx) (hg.diff b hx) _
  | sub hf hg ih ik =>
    exact congr (ih.sub ik) fun b x hx => d_sub (hf.diff b hx) (hg.diff b hx) _
  | mul hf hg ih ik =>
    exact congr ((hf.mul ik).add (hg.mul ih)) fun b x hx => d_mul (hf.diff b hx) (hg.diff b hx) _
  | sum F h ih =>
    exact congr (sum _ ih) fun b x hx =>
      d_sum Finset.univ (fun j => F j b) (fun j => (h j).diff b hx) _
  | congr _ e ih =>
    exact congr ih fun b x hx => d_congr ((e b).eventuallyEq_of_mem
      ((isOpen_extChartAt_source c).mem_nhds hx)) _
end Formula

open scoped Matrix

lemma ricci_formula (c : M) (i j : Fin M.dim) :
    Formula c (fun b x => ricci b x (coordField c i x) (coordField c j x)) := by
  have first (a b k : Fin M.dim) :
      Formula c (fun g x => (actual g g c x).2.1 a b k) :=
    Formula.atom ((Atom.base b k).step a)
  have second (a b k l : Fin M.dim) :
      Formula c (fun g x => chartHess g c x a b k l) :=
    (first b k l).derivative a
  have gam (a b k l : Fin M.dim) :
      Formula c (fun g x => Deturck.Symbol.gamma (chartHess g c x) a b k l) :=
    (((second a b k l).add (second a k b l)).sub (second a l b k)).half
  have low (a b k : Fin M.dim) : Formula c (fun g x => lower (actual g g c x) a b k) :=
    (((first a b k).add (first b k a)).sub (first k a b)).half
  have up (a b k : Fin M.dim) : Formula c (fun g x => upper (actual g g c x) a b k) :=
    Formula.sum _ (fun l => (Formula.inverse k l).mul (low a b l))
  have pr (a b k l : Fin M.dim) : Formula c (fun g x => Deturck.product g c x a b k l) :=
    Formula.congr (Formula.sum _ fun r => (up a b r).mul (low k l r))
      (fun g x hx => (pair_actual g g c x hx a b k l).symm)
  have rmf (a b : Fin M.dim) : Formula c (fun g x =>
      rm g x (coordField c a x) (coordField c i x) (coordField c j x) (coordField c b x)) :=
    Formula.congr ((((gam a i j b).sub (gam i a j b)).sub (pr i j a b)).add (pr a j i b))
      (fun g x hx => rm_chart g c x hx a i j b)
  exact Formula.congr (Formula.sum _ fun a => Formula.sum _ fun b =>
    (Formula.inverse a b).mul (rmf a b)) (fun g x hx => ricci_chart g c x hx _ _)

lemma Atom.evolution (hf : Atom c F) (h : Tail g a T B)
    (lim : ∀ x v w, Tendsto (fun t => (g t).g x v w) (𝓝[<] T) (𝓝 (G.g x v w))) :
    ∃ R, Formula c R ∧ rate (chart c).source F R := by
  induction hf with
  | base i j =>
    exact ⟨_,(Formula.const (-2)).mul (ricci_formula c i j),
      fun k _ _ fk t ht x _ => fk.2 t ht x _ _⟩
  | step hF i ih =>
    obtain ⟨R,hR,hr⟩ := ih
    exact ⟨_,hR.derivative i,rate_next (hF.matching h lim) hr i⟩

def slab (c : M) (S : ℝ) : Set (ℝ × X M) := Ioo 0 S ×ˢ (chart c).target

variable {S : ℝ} {k : ℝ → RiemannianMetric M} {n : ℕ}

def Regular (c : M) (S : ℝ) (k : ℝ → RiemannianMetric M) (n : ℕ) (F : Expr M) :=
  ContDiffOn ℝ n (pull c k F) (slab c S)

lemma inverse_regular (ha : ∀ H, Atom c H → Regular c S k n H) (i j : Fin M.dim) :
    Regular c S k n (fun b => OrdinaryJet.inv b c i j) := by
  let A := fun z : ℝ × X M => chartGram (k z.1) c ((chart c).symm z.2)
  let u := fun r => (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) r j
  have det (D : ℝ × X M → Matrix (Fin M.dim) (Fin M.dim) ℝ)
      (h : ∀ r s, ContDiffOn ℝ n (fun z => D z r s) (slab c S)) :
      ContDiffOn ℝ n (fun z => (D z).det) (slab c S) := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => h (σ r) r)
  have ha' (r s) : ContDiffOn ℝ n (fun z => A z r s) (slab c S) := ha _ (.base r s)
  have hc : ContDiffOn ℝ n (fun z => ((A z).updateCol i u).det) (slab c S) := by
    apply det
    intro r s
    by_cases e : s = i
    · subst s
      simp only [Matrix.updateCol_self]
      exact contDiffOn_const
    simp only [Matrix.updateCol_ne e]
    exact ha' _ _
  have hn (z) (hz : z ∈ slab c S) : (A z).det ≠ 0 :=
    (chart_positive _ _ _ ((chart c).map_target hz.2)).det_pos.ne'
  apply (((det A ha').inv hn).mul hc).congr
  intro z hz
  change (A z)⁻¹ i j = (A z).det⁻¹ * ((A z).updateCol i u).det
  have he : A z *ᵥ (fun r => (A z)⁻¹ r j) = u :=
    inverse_system (k z.1) c _ ((chart c).map_target hz.2) j
  rw [← Matrix.cramer_apply, ← he, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hn z hz)]

lemma Formula.regular (hf : Formula c F) (ha : ∀ H, Atom c H → Regular c S k n H) :
    Regular c S k n F := by
  unfold Regular
  induction hf with
  | atom h => exact ha _ h
  | inverse i j => exact inverse_regular ha i j
  | const _ => exact contDiffOn_const
  | add _ _ ih ik => exact ih.add ik
  | sub _ _ ih ik => exact ih.sub ik
  | mul _ _ ih ik => exact ih.mul ik
  | sum _ _ ih => exact ContDiffOn.sum fun i _ => ih i
  | congr _ e ih => exact ih.congr (fun z hz => e _ ((chart c).map_target hz.2))


structure Restart (g k : ℝ → RiemannianMetric M) (a T S B : ℝ) extends Tail g a T B where
  hs : T < S
  fk : IsFlow k (Icc T S)
  lim : ∀ x v w, Tendsto (fun t => (g t).g x v w) (𝓝[<] T) (𝓝 ((k T).g x v w))

namespace Restart
variable (h : Restart g k a T S B)
include h

lemma continuous (hf : Atom c F) :
    ContinuousOn (pull c (joinAt g k T) F) (Icc 0 S ×ˢ (chart c).target) := by
  have hc := (hf.matching h.toTail h.lim).continuous h.toTail h.fk rfl
  have hi : ContinuousOn (fun p : ℝ × X M => (p.1,(chart c).symm p.2))
      (Icc 0 S ×ˢ (chart c).target) :=
    continuousOn_fst.prodMk (((contMDiffOn_extChartAt_symm (I := M.model)
      (n := ∞) c).continuousOn).comp continuousOn_snd (fun _ hp => hp.2))
  exact hc.comp hi (fun _ hp => ⟨hp.1,(chart c).map_target hp.2⟩)

lemma off (hf : Atom c F) (hr : rate (chart c).source F R)
    (p : ℝ × X M) (hp : p ∈ slab c S) (hne : p.1 ≠ T) :
    HasFDerivAt (pull c (joinAt g k T) F) (total c (joinAt g k T) F R p) p := by
  have m := hf.matching h.toTail h.lim
  rcases hne.lt_or_gt with lt|gt
  · have ht : Ico 0 T ∈ 𝓝 p.1 := Ico_mem_nhds hp.1.1 lt
    have e : total c (joinAt g k T) F R p = total c g F R p := by
      simp only [total,pull,joinAt,ite_eq_left lt]
    rw [e]
    apply (total_deriv m h.cl hr (convex_Ico _ _) h.flow ht hp.2).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.preimage_mem_nhds (gt_mem_nhds lt)] with q hq
    simp only [pull,joinAt,ite_eq_left (show q.1 < T from hq)]
  · have ht : Icc T S ∈ 𝓝 p.1 := Icc_mem_nhds gt hp.1.2
    have e : total c (joinAt g k T) F R p = total c k F R p := by
      simp only [total,pull,joinAt,ite_eq_right (not_lt.mpr gt.le)]
    rw [e]
    apply (total_deriv m h.cl hr (convex_Icc _ _) h.fk ht hp.2).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.preimage_mem_nhds (lt_mem_nhds gt)] with q hq
    simp only [pull,joinAt,ite_eq_right (not_lt.mpr (le_of_lt (show T < q.1 from hq)))]

theorem bootstrap (c : M) (n : ℕ) :
    ∀ F, Atom c F → Regular c S (joinAt g k T) n F := by
  induction n with
  | zero =>
    intro F hf
    unfold Regular
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (h.continuous hf).mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  | succ n ih =>
    intro F hf
    obtain ⟨R,hR,hr⟩ := hf.evolution h.toTail h.lim
    let j := joinAt g k T
    have ht : ContDiffOn ℝ n (total c j F R) (slab c S) := by
      have rt : ContDiffOn ℝ n (pull c j R) (slab c S) := hR.regular ih
      have rx (i) : ContDiffOn ℝ n (pull c j (partialX c i F)) (slab c S) := ih _ (hf.step i)
      exact (rt.smul contDiffOn_const).add (ContDiffOn.sum fun i _ => (rx i).smul contDiffOn_const)
    have op := MetricBundle.target_open h.cl c
    have hd := across op (h.ha.trans h.hat) h.hs (h.continuous hf) ht.continuousOn (h.off hf hr)
    unfold Regular
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_Ioo.prod op)]
    exact ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,by simp,
      ht.congr fun p hp => (hd p hp).fderiv⟩

open Deturck.MetricBundle

lemma interior : SmoothMetrics (joinAt g k T) (Ioo 0 S) := by
  let j := joinAt g k T
  apply path_smooth (v := fun t => sectionOf (j t)) _ (fun _ _ => rfl)
  intro c
  apply contDiffOn_pi.mpr
  intro l
  obtain ⟨u,v,rfl⟩ := entry_surj (M := M) l
  have hc : ContDiffOn ℝ ∞ (pull c j (entry c u v)) (slab c S) :=
    contDiffOn_infty.mpr (fun n => h.bootstrap c n _ (.base u v))
  let D := Sobolev.domain (bundle M) c univ ×ˢ Ioo 0 S
  have ht (p : X M × ℝ) (hp : p ∈ D) : p.1 ∈ (chart c).target := by
    obtain ⟨x,hx,e⟩ := hp.1
    rw [← e]
    exact (chart c).map_source hx.1.1
  have sw : ContDiffOn ℝ ∞ (fun p : X M × ℝ => (p.2,p.1)) D :=
    contDiffOn_snd.prodMk contDiffOn_fst
  apply (hc.comp sw (fun p hp => ⟨hp.2,ht p hp⟩)).congr
  intro p hp
  exact coord_apply ((chart c).map_target (ht p hp)) (sectionOf (j p.2) _) u v

lemma smooth : SmoothMetrics (joinAt g k T) (Icc 0 S) := by
  intro U ho V W hv hw p hp
  rcases lt_trichotomy p.1 T with lt|eq|gt
  · 
    have l : SmoothMetrics (joinAt g k T) (Ico 0 T) := by
      intro D od A C ha hc
      refine (h.flow.1 D od A C ha hc).congr ?_
      intro q hq
      simp only [joinAt,ite_eq_left hq.1.2]
    apply (l U ho V W hv hw p ⟨⟨hp.1.1,lt⟩,hp.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuousAt_fst.preimage_mem_nhds (gt_mem_nhds lt))] with q hq hl
    exact ⟨⟨hq.1.1,hl⟩,hq.2⟩
  · have hi : p.1 ∈ Ioo 0 S := eq.symm ▸ (show T ∈ Ioo 0 S from ⟨h.ha.trans h.hat,h.hs⟩)
    apply (h.interior U ho V W hv hw).contMDiffAt
      ((isOpen_Ioo.prod ho).mem_nhds (show p ∈ Ioo 0 S ×ˢ U from ⟨hi,hp.2⟩))
      |>.contMDiffWithinAt
  · have r : SmoothMetrics (joinAt g k T) (Icc T S) := by
      intro D od A C ha hc
      refine (h.fk.1 D od A C ha hc).congr ?_
      intro q hq
      simp only [joinAt,ite_eq_right (not_lt.mpr hq.1.1)]
    apply (r U ho V W hv hw p ⟨⟨gt.le,hp.1.2⟩,hp.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuousAt_fst.preimage_mem_nhds (lt_mem_nhds gt))] with q hq hl
    exact ⟨⟨le_of_lt hl,hq.1.2⟩,hq.2⟩

end Restart
end Spatial

theorem continuation : Spec.continuation := by
  rintro M cl g T ht flow ⟨B,hB⟩
  have h : Spatial.Tail g (T/2) T B := ⟨cl,half_pos ht,half_lt_self ht,flow,hB⟩
  obtain ⟨G,lim⟩ := Spatial.endpoint_metric h
  obtain ⟨S,hs,k,hk,fk⟩ := restart cl G T
  have r : Spatial.Restart g k (T/2) T S B := ⟨h,hs,fk,by rw [hk]; exact lim⟩
  exact extend_of_smooth_join ht hs flow fk r.smooth

theorem lowerBound : Spec.lowerBound := lowerBound_of_continuation continuation

end IndexGeometry.GEO12.D04_02
