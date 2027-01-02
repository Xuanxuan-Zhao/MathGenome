import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NormalGraph
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Avoidance
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Filter Set
namespace IndexGeometry.GEO12.D0405
open MeanFlow Geometry
variable {M : Manifold} {m : ℕ}

open Support.Avoidance
open private second_nonneg variation accel identify plane mean_trace left_min
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Avoidance

set_option maxHeartbeats 1000000

private lemma second_local {f g : ℝ → ℝ} {d : ℝ}
    (h : IsLocalMin f 0) (hg : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t)
    (hd : HasDerivAt g d 0) : 0 ≤ d := by
  let k := fun t => max (f 0) (f t)
  have he : k =ᶠ[𝓝 0] f := h.mono fun _ ht => max_eq_right ht
  apply second_nonneg (f := k) (g := g) (fun t => by simp [k]) _ hd
  filter_upwards [hg, eventually_eventually_nhds.mpr he] with t ht et
  exact ht.congr_of_eventuallyEq et

variable {f : M → Ambient m} {x y : M}

private lemma pair_test (hf : hypersurface f) (he : Topology.IsEmbedding f)
    (h : ∀ᶠ p : M × M in 𝓝 (x,y), ‖f x - f y‖ ^ 2 ≤ ‖f p.1 - f p.2‖ ^ 2)
    (v : Tangent M x) (w : Tangent M y) :
    ⟪f x - f y, differential f x v - differential f y w⟫_ℝ = 0 ∧
    (differential f x v = differential f y w →
      ⟪accel f y w w, f x - f y⟫_ℝ ≤ ⟪accel f x v v, f x - f y⟫_ℝ) := by
  obtain ⟨p,V,hp,hv,hd,ha⟩ := variation hf x v
  obtain ⟨q,W,hq,hw,hd',ha'⟩ := variation hf y w
  have hp' : ContinuousAt p 0 := he.tendsto_nhds_iff.mpr hd.self_of_nhds.continuousAt
  have hq' : ContinuousAt q 0 := he.tendsto_nhds_iff.mpr hd'.self_of_nhds.continuousAt
  have hm : IsLocalMin (fun t => ‖f (p t) - f (q t)‖ ^ 2) 0 := by
    rw [← hp, ← hq] at h
    exact (hp'.prodMk_nhds hq').eventually h
  have hD := (hd.and hd').mono (fun t ht => (ht.1.sub ht.2).norm_sq)
  have eq := hm.hasDerivAt_eq_zero hD.self_of_nhds
  simp only [Pi.sub_apply,hp,hq,hv,hw] at eq
  refine ⟨(mul_eq_zero.mp eq).resolve_left (by norm_num), fun e => ?_⟩
  have H := second_local hm hD
    (((hd.self_of_nhds.sub hd'.self_of_nhds).inner ℝ (ha.sub ha')).const_mul 2)
  simp only [Pi.sub_apply,hp,hq,hv,hw,e,sub_self,inner_zero_left,add_zero,inner_sub_right] at H
  rw [real_inner_comm _ (accel f _ _ _), real_inner_comm _ (accel f _ _ _)]
  linarith

private lemma local_sign (hf : hypersurface f) (he : Topology.IsEmbedding f)
    (h : ∀ᶠ p : M × M in 𝓝 (x,y), ‖f x - f y‖ ^ 2 ≤ ‖f p.1 - f p.2‖ ^ 2)
    {U V : Ambient m}
    (hu : ∀ ν, unitNormal f x ν → ⟪U, ν⟫_ℝ = scalarMean f x ν)
    (hv : ∀ ν, unitNormal f y ν → ⟪V, ν⟫_ℝ = scalarMean f y ν) :
    0 ≤ ⟪f x - f y, U - V⟫_ℝ := by
  by_cases hz : f x - f y = 0
  · simp [hz]
  let ν := ‖f x - f y‖⁻¹ • (f x - f y)
  have hν : ‖ν‖ = 1 := by simp [ν, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hn : unitNormal f x ν := by
    refine ⟨hν, fun v => ?_⟩
    rw [real_inner_comm, real_inner_smul_left]
    have a := (pair_test hf he h v 0).1
    rw [show differential f y 0 = 0 from map_zero (mfderiv M.model 𝓘(ℝ, Ambient m) f y), sub_zero] at a
    exact mul_eq_zero_of_right _ a
  have hn' : unitNormal f y ν := by
    refine ⟨hν, fun w => ?_⟩
    rw [real_inner_comm, real_inner_smul_left]
    have a := (pair_test hf he h 0 w).1
    rw [show differential f x 0 = 0 from map_zero (mfderiv M.model 𝓘(ℝ, Ambient m) f x), zero_sub, inner_neg_right, neg_eq_zero] at a
    exact mul_eq_zero_of_right _ a
  obtain ⟨A,ha⟩ := identify hf hn
  obtain ⟨B,hb⟩ := identify hf hn'
  let e := stdOrthonormalBasis ℝ (plane ν)
  have hc : ⟪V, ν⟫_ℝ ≤ ⟪U, ν⟫_ℝ := by
    rw [hu ν hn,hv ν hn',mean_trace hf A ha e,mean_trace hf B hb e]
    apply Finset.sum_le_sum
    intro k _
    unfold ν
    rw [real_inner_smul_right, real_inner_smul_right]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (pair_test hf he h _ _).2
    rw [← ha, ← hb, A.apply_symm_apply, B.apply_symm_apply]
  have hp := sub_nonneg.mpr hc
  rw [← inner_sub_left, real_inner_comm] at hp
  unfold ν at hp
  rw [real_inner_smul_left] at hp
  exact nonneg_of_mul_nonneg_right hp (inv_pos.mpr (norm_pos_iff.mpr hz))

open private time_diff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Avoidance

/-- Separate the diagonal from all candidate double points by an open collar. -/
lemma diagonal_collar (hM : Closed M) (hf : hypersurface f) :
    ∃ V : Set (M × M), IsOpen V ∧ (∀ x, (x,x) ∈ V) ∧
      ∀ p ∈ closure V, f p.1 = f p.2 → p.1 = p.2 := by
  let := hM.1
  let U := {p : M × M | f p.1 = f p.2 → p.1 = p.2}
  have hi : diagonal M.carrier ⊆ interior U := by
    rintro ⟨x,y⟩ (e : x = y)
    subst y
    obtain ⟨r,_,hr⟩ := NormalGraph.local_retraction hM hf x
    have hx : ∀ᶠ y in 𝓝 x, r (f y) = y := by
      have ht : Tendsto (fun y : M => (y,(0 : Ambient m))) (𝓝 x) (𝓝 (x,0)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [ht.eventually hr] with y hy
      simpa using hy (Submodule.zero_mem _)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [((continuous_fst.tendsto (x,x)).eventually hx),
      ((continuous_snd.tendsto (x,x)).eventually hx)] with p h₁ h₂
    exact fun h => h₁.symm.trans ((congrArg r h).trans h₂)
  obtain ⟨V,ho,hs,hc,_⟩ := exists_open_between_and_isCompact_closure
    isClosed_diagonal.isCompact isOpen_interior hi
  exact ⟨V,ho,fun _ => hs rfl,fun _ hp => interior_subset (hc hp)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Work outside a neighborhood of the diagonal on which the limit has no
double points. A collision would force the minimum of squared distance
plus a small positive multiple of time below all parabolic boundary values
already before the endpoint. The local second variation rules this out. -/
lemma embedded_endpoint {T : ℝ} {F : ℝ → M → Ambient m}
    (hT : 0 < T) (hf : closedMCF (Ico 0 T) F)
    (he : ∀ t ∈ Ico 0 T, Topology.IsEmbedding (F t))
    (hl : hypersurface (F T))
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ)) :
    Topology.IsEmbedding (F T) := by
  let := hf.1.1
  obtain ⟨V,ho,hi,hv⟩ := diagonal_collar hf.1 hl
  let D := fun p : ℝ × M × M => ‖F p.1 p.2.1 - F p.1 p.2.2‖ ^ 2
  have hd : ContinuousOn D (Icc 0 T ×ˢ univ) := by
    have h₁ : ContinuousOn (fun p : ℝ × M × M => F p.1 p.2.1) (Icc 0 T ×ˢ univ) :=
      hc.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun _ h => ⟨h.1,trivial⟩)
    have h₂ : ContinuousOn (fun p : ℝ × M × M => F p.1 p.2.2) (Icc 0 T ×ˢ univ) :=
      hc.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn (fun _ h => ⟨h.1,trivial⟩)
    exact (h₁.sub h₂).norm.pow 2
  refine (hl.2.2.1.continuous.isClosedEmbedding ?_).isEmbedding
  intro x y eq
  by_contra hxy
  have hq : (x,y) ∈ Vᶜ := fun h => hxy (hv _ (subset_closure h) eq)
  let K := Icc 0 T ×ˢ Vᶜ
  have hk : IsCompact K := isCompact_Icc.prod ho.isClosed_compl.isCompact
  have hsub : K ⊆ Icc 0 T ×ˢ univ := prod_mono Subset.rfl (subset_univ _)
  let A := {p : ℝ × M × M | p.1 = 0 ∨ p.2 ∈ closure V}
  have ha : IsClosed A := (isClosed_eq continuous_fst continuous_const).union
    (isClosed_closure.preimage continuous_snd)
  obtain ⟨p,hp,hmin⟩ := (hk.inter_right ha).exists_isMinOn
    ⟨(0,x,y),⟨⟨le_rfl,hT.le⟩,hq⟩,Or.inl rfl⟩ (hd.mono (inter_subset_left.trans hsub))
  have hpos : 0 < D p := by
    apply pow_pos
    apply norm_sub_pos_iff.mpr
    intro e
    have ne : p.2.1 ≠ p.2.2 := fun h => hp.1.2 (by change (p.2.1,p.2.2) ∈ V; rw [h]; exact hi _)
    rcases hp.1.1.2.eq_or_lt with ht|ht
    · have hcl : p.2 ∈ closure V := Or.resolve_left hp.2 (ht.trans_ne hT.ne')
      exact ne (hv _ hcl (by rwa [← ht]))
    exact ne ((he _ ⟨hp.1.1.1,ht⟩).injective e)
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos hpos hT)
  let W := fun p : ℝ × M × M => D p + ε * p.1
  have hw : ContinuousOn W K := (hd.mono hsub).add (continuousOn_const.mul continuous_fst.continuousOn)
  have ht : (T,x,y) ∈ K := ⟨⟨hT.le,le_rfl⟩,hq⟩
  have hlt : W (T,x,y) < D p := by simpa [W,D,eq] using (lt_div_iff₀ hT).mp hε'
  have htend : Tendsto (fun t => W (t,x,y)) (𝓝[<] T) (𝓝 (W (T,x,y))) := by
    refine (hw _ ht).tendsto.comp (f := fun t : ℝ => (t,x,y)) ?_
    exact tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,
       (eventually_mem_set.mpr (Ico_mem_nhdsLT hT)) |>.mono fun _ h => ⟨⟨h.1,h.2.le⟩,hq⟩⟩
  obtain ⟨b,hb,hb'⟩ := (eventually_mem_set.mpr (Ico_mem_nhdsLT hT) |>.and
    (htend.eventually (gt_mem_nhds hlt))).exists
  have hkb : Icc 0 b ×ˢ Vᶜ ⊆ K := prod_mono (Icc_subset_Icc_right hb.2.le) Subset.rfl
  obtain ⟨⟨t,u,v⟩,⟨htb,hV⟩,hm⟩ := (isCompact_Icc.prod ho.isClosed_compl.isCompact).exists_isMinOn
    ⟨(b,x,y),⟨hb.1,le_rfl⟩,hq⟩ (hw.mono hkb)
  have hsmall : W (t,u,v) < D p := lt_of_le_of_lt
    (hm (show (b,x,y) ∈ Icc 0 b ×ˢ Vᶜ from ⟨⟨hb.1,le_rfl⟩,hq⟩)) hb'
  have hout : (t,u,v) ∉ A := fun h => hsmall.not_ge
    ((hmin (show (t,u,v) ∈ K ∩ A from ⟨hkb ⟨htb,hV⟩,h⟩)).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le htb.1)))
  have ht0 : 0 < t := htb.1.lt_of_ne fun h => hout (Or.inl h.symm)
  have hti : t ∈ Ico 0 T := ⟨htb.1,htb.2.trans_lt hb.2⟩
  have hloc : Vᶜ ∈ 𝓝 (u,v) := mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds (show (u,v) ∈ (closure V)ᶜ from fun h => hout (Or.inr h))) (compl_subset_compl.mpr subset_closure)
  obtain ⟨hs,hu⟩ := hf.2.2.2.2 t hti
  have hsign := local_sign hs (he t hti) (x := u) (y := v) (by
    filter_upwards [hloc] with q hq'
    have hqle : D (t,u,v) + ε*t ≤ D (t,q) + ε*t := hm (show (t,q) ∈ Icc 0 b ×ˢ Vᶜ from ⟨htb,hq'⟩)
    exact (add_le_add_iff_right (ε*t)).mp hqle)
    (hu u) (hu v)
  have sub := hf.2.1.out (show 0 ∈ Ico 0 T from ⟨le_rfl,hT⟩) hti
  have hder := ((time_diff hf hti u).sub (time_diff hf hti v)).norm_sq
  have hlin : HasDerivWithinAt (fun s => ε * s) ε (Icc 0 t) t := by
    simpa using ((hasDerivAt_id' t).const_mul ε).hasDerivWithinAt (s := Icc 0 t)
  have hle := left_min ht0 (f := fun s => W (s,u,v))
    (fun s h => hm (show (s,u,v) ∈ Icc 0 b ×ˢ Vᶜ from ⟨⟨h.1,h.2.trans htb.2⟩,hV⟩))
    ((hder.mono sub).add hlin)
  exact (not_lt_of_ge hle) (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hsign) hε)

lemma continuous_endpoint {X E : Type} [TopologicalSpace X] [UniformSpace E]
    {T : ℝ} {F : ℝ → X → E}
    (hc : ContinuousOn (Function.uncurry F) (Ico 0 T ×ˢ univ))
    (hl : TendstoUniformly F (F T) (𝓝[<] T)) (hs : Continuous (F T)) :
    ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  change t ∈ Icc 0 T at ht
  rcases ht.2.eq_or_lt with rfl|hlt
  · have hleft : ContinuousWithinAt (Function.uncurry F) (Ico 0 t ×ˢ univ) (t,x) := by
      have hfst : Tendsto Prod.fst (𝓝[Ico 0 t ×ˢ (univ : Set X)] (t,x)) (𝓝[<] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt,
          eventually_mem_nhdsWithin.mono fun _ h => h.1.2⟩
      have hlim : TendstoUniformly (fun p : ℝ × X => F p.1) (F t)
          (𝓝[Ico 0 t ×ˢ univ] (t,x)) :=
        fun _ hu => hfst.eventually (hl _ hu)
      exact hlim.tendsto_comp hs.continuousAt continuous_snd.continuousWithinAt
    have hright : ContinuousWithinAt (Function.uncurry F) ({t} ×ˢ univ) (t,x) := by
      apply (hs.comp continuous_snd).continuousWithinAt.congr
      · exact fun p h => congrFun (congrArg F (show p.1 = t from h.1)) _
      · rfl
    apply (hleft.union hright).mono
    rintro ⟨s,y⟩ ⟨h,_⟩
    exact h.2.eq_or_lt.elim (fun e => Or.inr ⟨e,trivial⟩) (fun l => Or.inl ⟨⟨h.1,l⟩,trivial⟩)
  · apply (hc (t,x) ⟨⟨ht.1,hlt⟩,trivial⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (gt_mem_nhds hlt))] with p h hp
    exact ⟨⟨h.1.1,hp⟩,trivial⟩

open MeanBounds

/-- The limiting immersion is embedded and the restarted solution has
the prescribed limiting spatial derivatives at every order. -/
theorem restart {T : ℝ} {F : ℝ → M → Ambient m}
    (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (he : ∀ t ∈ Ico 0 T, Topology.IsEmbedding (F t))
    (hb : BoundedForm F (Ico 0 T)) :
    ∃ b > T, ∃ G : ℝ → M → Ambient m, EqOn G F (Ico 0 T) ∧
      closedMCF (Icc T b) G ∧ normalParametrization (Icc T b) G ∧
      (∀ t ∈ Icc 0 b, Topology.IsEmbedding (G t)) ∧
      ∀ a : M, ∀ k : ℕ,
        let e := extChartAt M.model a
        TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (F t ∘ e.symm))
          (iteratedFDeriv ℝ k (G T ∘ e.symm)) (𝓝[<] T) e.target := by
  obtain ⟨a,ha⟩ := hf.2.2.1.nonempty
  have hT := ha.1.trans_lt ha.2
  obtain ⟨f,hs,hl⟩ := (continuation hf hp hb).2.2
  obtain ⟨g,_,hg⟩ := uniformPositionLimit hf.2 hp hb
  have eg : g = f := by
    funext x
    let e := extChartAt M.model x
    let L := (continuousMultilinearCurryFin0 ℝ (Model M) (Ambient m)).symm
    have hd := (hl x 0).tendsto_at (mem_extChartAt_target x)
    have h := (L.continuous.tendsto (g (e.symm (e x)))).comp (hg.tendsto_at (e.symm (e x)))
    have hh : g (e.symm (e x)) = f (e.symm (e x)) := L.injective (tendsto_nhds_unique h hd)
    rwa [e.left_inv (mem_extChartAt_source x)] at hh
  subst g
  let H := fun t => if t < T then F t else f
  have hx : EqOn H F (Ico 0 T) := fun _ ht => ite_eq_left ht.2
  have ht : H T = f := ite_eq_right (lt_irrefl _)
  have hH : closedMCF (Ico 0 T) H := ⟨hf.1,NormalGraph.smoothMCF_congr hf.2 hx⟩
  have hlim : TendstoUniformly H (H T) (𝓝[<] T) := by
    rw [ht]
    intro u hu
    filter_upwards [hg u hu,Ico_mem_nhdsLT hT] with t h h'
    rwa [hx h']
  have hhs : hypersurface (H T) := ht.symm ▸ hs
  have hem := embedded_endpoint hT hH (fun t h => by rw [hx h]; exact he t h)
    hhs (continuous_endpoint hH.2.2.2.1.continuousOn hlim hhs.2.2.1.continuous)
  rw [ht] at hem
  obtain ⟨b,hb',P,hP,hc,hi,hn⟩ := NormalGraph.shortTime f hf.1 hs hem T
  let G := fun t => if t < T then F t else P t
  have hr : EqOn G P (Icc T b) := fun _ h => ite_eq_right (not_lt.mpr h.1)
  refine ⟨b,hb',G,fun _ h => ite_eq_left h.2,⟨hf.1,NormalGraph.smoothMCF_congr hc.2 hr⟩,?_,?_,?_⟩
  · intro t h x
    rw [hr h]
    exact (hn t h x).congr (fun s hs => congrFun (hr hs) x) (congrFun (hr h) x)
  · intro t h
    by_cases l : t < T
    · simpa only [G,ite_eq_left l] using he t ⟨h.1,l⟩
    · rw [hr ⟨le_of_not_gt l,h.2⟩]
      exact hi t ⟨le_of_not_gt l,h.2⟩
  · rw [hr ⟨le_rfl,hb'.le⟩,hP]
    exact hl

section Spatial
set_option backward.isDefEq.respectTransparency false
open scoped Classical
variable {E B C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  {n : ℕ} {S : Set (ℝ × E)} {u : ℝ × E → B}

def dx (u : ℝ × E → B) (p : ℝ × E) := fderiv ℝ (fun z => u (p.1,z)) p.2
def jetX (u : ℝ × E → B) (k : ℕ) (p : ℝ × E) :=
  iteratedFDeriv ℝ k (fun z => u (p.1,z)) p.2

/-- Every spatial derivative is jointly Cⁿ, even at the joining time. -/
structure Spatial (S : Set (ℝ × E)) (n : ℕ) (u : ℝ × E → B) : Prop where
  smooth : ∀ p ∈ S, ContDiffAt ℝ ∞ (fun z => u (p.1,z)) p.2
  reg : ∀ k, ContDiffOn ℝ n (jetX u k) S

lemma Spatial.base (h : Spatial S n u) : ContDiffOn ℝ n u S :=
  (continuousMultilinearCurryFin0 ℝ E B).contDiff.comp_contDiffOn (h.reg 0)

lemma Spatial.next (h : Spatial S n u) : Spatial S n (dx u) := by
  refine ⟨fun p hp => (h.smooth p hp).fderiv_right (by simp), fun k => ?_⟩
  let R := continuousMultilinearCurryRightEquiv' ℝ k E B
  have hr : ContDiff ℝ n R := IsBoundedLinearMap.contDiff ⟨⟨R.map_add, R.map_smul⟩,1,one_pos,fun x => by rw [one_mul]; exact le_of_eq (R.norm_map x)⟩
  apply (hr.comp_contDiffOn (h.reg k.succ)).congr
  intro p _
  change jetX (dx u) k p = R (jetX u (k+1) p)
  unfold jetX
  rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
  exact (R.apply_symm_apply _).symm

lemma Spatial.pair {v : ℝ × E → C} (h : Spatial S n u) (g : Spatial S n v) :
    Spatial S n (fun p => (u p,v p)) := by
  refine ⟨fun p hp => (h.smooth p hp).prodMk (g.smooth p hp), fun k => ?_⟩
  let A := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) B (B × C)
  let D := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) C (B × C)
  apply (((A (ContinuousLinearMap.inl ℝ B C)).contDiff.comp_contDiffOn (h.reg k)).add
    ((D (ContinuousLinearMap.inr ℝ B C)).contDiff.comp_contDiffOn (g.reg k))).congr
  intro p hp
  unfold jetX
  rw [iteratedFDeriv_prodMk (h.smooth p hp) (g.smooth p hp) (by simp)]
  ext w <;> simp [A,D]

lemma Spatial.map (ho : IsOpen S) (h : Spatial S n u) {g : B → C}
    (hg : ∀ p ∈ S, ContDiffAt ℝ ∞ g (u p)) : Spatial S n (g ∘ u) := by
  refine ⟨fun p hp => (hg p hp).comp (f := fun z => u (p.1,z)) p.2 (h.smooth p hp), fun k => ?_⟩
  induction k generalizing B C with
  | zero =>
    have H : ContDiffOn ℝ n (g ∘ u) S := fun p hp =>
      ((hg p hp).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).comp_contDiffWithinAt p (h.base p hp)
    exact (continuousMultilinearCurryFin0 ℝ E C).symm.contDiff.comp_contDiffOn H
  | succ k ih =>
    let w := fun p => (u p, dx u p)
    let L := fun q : B × (E →L[ℝ] B) => (fderiv ℝ g q.1).comp q.2
    have H : ContDiffOn ℝ n (jetX (L ∘ w) k) S :=
      ih (h.pair h.next) (g := L) fun p hp =>
        (((hg p hp).fderiv_right (m := ∞) (by simp)).comp (w p) contDiffAt_fst).clm_comp contDiffAt_snd
    apply ((continuousMultilinearCurryRightEquiv' ℝ k E C).symm.contDiff.comp_contDiffOn H).congr
    intro p hp
    unfold jetX
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,Function.comp_apply]
    apply congrArg
    refine (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) ?_ k).eq_of_nhds
    have ht : ContinuousAt (fun z => (p.1,z)) p.2 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht.preimage_mem_nhds (ho.mem_nhds hp)] with z hz
    exact fderiv_comp z ((hg _ hz).differentiableAt (by simp))
      ((h.smooth _ hz).differentiableAt (by simp))

end Spatial

section Across
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {S : Set (ℝ × E)} {T : ℝ}
  {u : ℝ × E → B}

lemma across (ho : IsOpen S) (hc : ContinuousOn u S)
    {L : ℝ × E → (ℝ × E →L[ℝ] B)} (hl : ContinuousOn L S)
    (hd : ∀ p ∈ S, p.1 ≠ T → HasFDerivAt u (L p) p) :
    ∀ p ∈ S, HasFDerivAt u (L p) p := by
  intro p hp
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  let U := Metric.ball p r
  have hU : IsOpen U := Metric.isOpen_ball
  have sub : closure U ⊆ S := Metric.closure_ball_subset_closedBall.trans hs
  have side (A : Set ℝ) (ha : Convex ℝ A) (hoa : IsOpen A) (hne : T ∉ A) :
      HasFDerivWithinAt u (L p) (closure (U ∩ (A ×ˢ univ))) p := by
    let V := U ∩ (A ×ˢ (univ : Set E))
    have hv : IsOpen V := hU.inter (hoa.prod isOpen_univ)
    have hv' : closure V ⊆ S := (closure_mono inter_subset_left).trans sub
    have hvs : V ⊆ S := subset_closure.trans hv'
    have d (q : ℝ × E) (hq : q ∈ V) := hd q (hvs hq) (fun e => hne (e ▸ hq.2.1))
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv (s := V)
      (fun q hq => (d q hq).differentiableAt.differentiableWithinAt)
      ((convex_ball _ _).inter (ha.prod convex_univ)) hv
      (fun y hy => (hc y (hv' hy)).mono hvs) ?_
    exact ((hl p hp).mono hvs).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun q hq => (d q hq).fderiv.symm)
  have h := (side (Iio T) (convex_Iio _) isOpen_Iio (lt_irrefl T)).union
    (side (Ioi T) (convex_Ioi _) isOpen_Ioi (lt_irrefl T))
  apply h.hasFDerivAt
  apply mem_of_superset (Metric.ball_mem_nhds p hr)
  intro q hq
  rcases le_total q.1 T with l|l
  · exact Or.inl (hU.inter_closure ⟨hq,by rw [closure_prod_eq,closure_Iio]; exact ⟨l,subset_closure trivial⟩⟩)
  · exact Or.inr (hU.inter_closure ⟨hq,by rw [closure_prod_eq,closure_Ioi]; exact ⟨l,subset_closure trivial⟩⟩)

open private spaceSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanFixedChartBounds
lemma jet_smooth {p : ℝ × E} (hu : ContDiffAt ℝ ∞ u p) (k : ℕ) :
    ContDiffAt ℝ ∞ (jetX u k) p := by
  induction k generalizing B with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E B).symm.contDiff.contDiffAt.comp p hu
  | succ k ih =>
    have h : ContDiffAt ℝ ∞ (dx u) p := spaceSmooth (t := p.1) (z := p.2) hu
    change ContDiffAt ℝ ∞ (jetX u (k+1)) p
    let R := (continuousMultilinearCurryRightEquiv' ℝ k E B).symm
    have e : jetX u (k+1) = R ∘ jetX (dx u) k := by
      funext q
      unfold jetX
      rw [iteratedFDeriv_succ_eq_comp_right]
      rfl
    rw [e]
    exact R.contDiff.contDiffAt.comp p (ih h)

def totalD (u v : ℝ × E → B) (p : ℝ × E) : ℝ × E →L[ℝ] B :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight (v p) +
    (dx u p).comp (ContinuousLinearMap.snd ℝ ℝ E)

lemma totalD_at {p : ℝ × E} {v : ℝ × E → B}
    (h : DifferentiableAt ℝ u p)
    (ht : HasDerivAt (fun s => u (s,p.2)) (v p) p.1) :
    HasFDerivAt u (totalD u v p) p := by
  have hs : dx u p = (fderiv ℝ u p).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (h.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  have he : v p = fderiv ℝ u p (1,0) :=
    ht.unique (h.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)))
  suffices totalD u v p = fderiv ℝ u p by rw [this]; exact h.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro q
  change q.1 • v p + dx u p q.2 = _
  rw [he,hs,ContinuousLinearMap.comp_apply,← map_smul,← map_add]
  simp

/-- Away from the seam the time derivative of each spatial jet is the
corresponding jet of the velocity. Continuity on both sides extends the
full differential and gains one order of joint regularity. -/
lemma Spatial.gain {n : ℕ} {v : ℝ × E → B} (ho : IsOpen S)
    (h : Spatial S n u) (g : Spatial S n v)
    (hu : ∀ p ∈ S, p.1 ≠ T → ContDiffAt ℝ ∞ u p)
    (hv : ∀ p ∈ S, p.1 ≠ T → HasDerivAt (fun t => u (t,p.2)) (v p) p.1) :
    Spatial S (n+1) u := by
  refine ⟨h.smooth,fun k => ?_⟩
  let A := jetX u k
  let W := jetX v k
  have hx : ContDiffOn ℝ n (dx A) S := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) B
    have hc : ContDiff ℝ n L := IsBoundedLinearMap.contDiff ⟨⟨L.map_add,L.map_smul⟩,1,one_pos,fun x => by rw [one_mul]; exact le_of_eq (L.norm_map x)⟩
    exact hc.comp_contDiffOn (h.reg (k+1))
  have hl : ContDiffOn ℝ n (totalD A W) S :=
    (contDiffOn_const.smulRight (g.reg k)).add (hx.clm_comp contDiffOn_const)
  have d : ∀ p ∈ S, HasFDerivAt A (totalD A W p) p := by
    apply across (T := T) ho (h.reg k).continuousOn hl.continuousOn
    intro p hp he
    apply totalD_at ((jet_smooth (hu p hp he) k).differentiableAt (by simp))
    have hc : ContinuousAt (fun z => (p.1,z)) p.2 := continuousAt_const.prodMk continuousAt_id
    have hh := hc.preimage_mem_nhds (ho.mem_nhds hp)
    exact MeanFixedChartBounds.timeIterated (u := u) (V := fun z => v (p.1,z))
      (eventually_of_mem hh fun _ hy => hu _ hy he)
      (eventually_of_mem hh fun _ hy => hv _ hy he) k
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
  exact ⟨fun p hp => (d p hp).differentiableAt.differentiableWithinAt,by simp,
    hl.congr (fun p hp => (d p hp).fderiv)⟩
end Across

section Formula
open NormalGraph MeanFixedChartBounds Transport.Native
open private in_chart local_eq localMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Avoidance
set_option backward.isDefEq.respectTransparency false
variable {a : M} {z : Model M}
abbrev vec (M : Manifold) (i : Fin M.dim) : Model M := Pi.basisFun ℝ (Fin M.dim) i

lemma chart_first (hf : hypersurface f) (hx : x ∈ (extChartAt M.model a).source)
    (i : Fin M.dim) :
    differential f x (coordField a i x) =
      fderiv ℝ (f ∘ (extChartAt M.model a).symm) (extChartAt M.model a x) (vec M i) := by
  let e := extChartAt M.model a
  have h := contMDiffAt_iff_contDiffAt.mp ((hf.2.2.1 _).comp (e x)
    (inverseSmooth hf.2.1 (e.map_source hx)))
  have he : components a x (coordField a i x) = components a a (basis a i) :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
  rw [in_chart hx (local_eq f a x hx) (h.differentiableAt (by simp)),he,TensorCalculus.coord_basis]
  rfl

lemma chart_second (hf : hypersurface f) (hx : x ∈ (extChartAt M.model a).source)
    {ν} (hn : unitNormal f x ν) (i j : Fin M.dim) :
    flowSecondForm f x ν (coordField a i x) (coordField a j x) =
      ⟪fderiv ℝ (fderiv ℝ (f ∘ (extChartAt M.model a).symm)) (extChartAt M.model a x)
        (vec M i) (vec M j),ν⟫_ℝ := by
  let e := extChartAt M.model a
  let D := fderiv ℝ (f ∘ e.symm)
  have hh : DiffField x (coordField a j) :=
    ((extend_smooth a (basis a j)).contMDiffAt
      ((isOpen_extChartAt_source a).mem_nhds hx)).mdifferentiableAt (by simp)
  rw [← normalDerivative_eq (hf.2.2.1 x) hn _ hh]
  have he : alongField f (coordField a j) =ᶠ[𝓝 x] (fun z => D z (vec M j)) ∘ e :=
    eventually_of_mem ((isOpen_extChartAt_source a).mem_nhds hx) fun _ hy => chart_first hf hy j
  have hd : DifferentiableAt ℝ D (e x) :=
    ((contMDiffAt_iff_contDiffAt.mp ((hf.2.2.1 _).comp (e x)
      (inverseSmooth hf.2.1 (e.map_source hx)))).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hc : components a x (coordField a i x) = components a a (basis a i) :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
  change ⟪differential (alongField f (coordField a j)) x (coordField a i x),ν⟫_ℝ = _
  rw [in_chart hx he (hd.clm_apply (differentiableAt_const _)),hc,TensorCalculus.coord_basis,
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp [D,e,vec]

abbrev First (M : Manifold) (m : ℕ) := Model M →L[ℝ] Ambient m
abbrev Data (M : Manifold) (m : ℕ) := First M m × (Model M →L[ℝ] First M m)

def columns (w : Data M m) (i : Fin M.dim) := w.1 (vec M i)
/-- Project each second partial derivative onto the normal line and
take its metric trace. This formula uses no orientation. -/
def rhs (w : Data M m) :=
  ∑ i, ∑ j, ((Matrix.gram ℝ (columns w))⁻¹ i j) •
    transverse (M := M) (columns w) (w.2 (vec M i) (vec M j))

lemma formula (hf : hypersurface f) (hz : z ∈ (extChartAt M.model a).target) :
    let g := f ∘ (extChartAt M.model a).symm
    let w : Data M m := (fderiv ℝ g z, fderiv ℝ (fderiv ℝ g) z)
    (Matrix.gram ℝ (columns w)).det ≠ 0 ∧
      meanVector f ((extChartAt M.model a).symm z) = rhs w := by
  intro g w
  let e := extChartAt M.model a
  let y := e.symm z
  have hy : y ∈ e.source := e.map_target hz
  let b := chartBasis a y
  have hc (i) : columns w i = differential f y (b i) := by
    unfold b
    rw [← HeatCoordinateConnection.coord_eq a i y hy,chart_first hf hy,e.right_inv hz]
    rfl
  have hG : Matrix.gram ℝ (columns w) = inducedGram f y b := by
    ext i j
    rw [Matrix.gram_apply,hc,hc]
    rfl
  have hd : (Matrix.gram ℝ (columns w)).det ≠ 0 :=
    hG.symm ▸ (gram_det_iff f y b).mpr (hf.2.2.2 y)
  refine ⟨hd,?_⟩
  have hn := exists_unitNormal hf y
  let ν := hn.choose
  have hu : unitNormal f y ν := hn.choose_spec
  have ht (v : Ambient m) : transverse (M := M) (columns w) v = ⟪v,ν⟫_ℝ • ν := by
    let r := transverse (M := M) (columns w) v
    have hr : r ∈ normalSpace f y := by
      rintro _ ⟨u,rfl⟩
      let L := mvfderiv M.model f y
      change ⟪L u,r⟫_ℝ = 0
      rw [← b.sum_equivFun u,map_sum,sum_inner]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul,real_inner_smul_left]
      have hi : ⟪L (b i),r⟫_ℝ = 0 := by
        change ⟪differential f y (b i),r⟫_ℝ = 0
        rw [← hc]
        exact transverse_orthogonal (M := M) v hd i
      rw [hi,mul_zero]
    have hi := normal_reconstruct hf hu ⟨r,hr⟩
    change ⟪ν,r⟫_ℝ • ν = r at hi
    rw [real_inner_comm,show ⟪r,ν⟫_ℝ = ⟪v,ν⟫_ℝ from transverse_pair (M := M)
      (P := columns w) (fun i => by rw [hc]; exact hu.2 _)] at hi
    exact hi.symm
  have hs (i j) : flowSecondForm f y ν (b i) (b j) = ⟪w.2 (vec M i) (vec M j),ν⟫_ℝ := by
    unfold b
    rw [← HeatCoordinateConnection.coord_eq a i y hy,← HeatCoordinateConnection.coord_eq a j y hy,
      chart_second hf hy hu,e.right_inv hz]
  change meanVector f y = _
  unfold meanVector rhs
  rw [dite_eq_left hn,← trace_frame (hf.2.2.2 y) (hf.2.2.1 y) hu b,hG]
  simp only [hs,Finset.sum_smul,ht,smul_smul]
  rfl

open scoped Matrix.Norms.Operator

lemma rhs_smooth {w : Data M m} (hd : (Matrix.gram ℝ (columns w)).det ≠ 0) :
    ContDiffAt ℝ ∞ rhs w := by
  have hc (i) : ContDiffAt ℝ ∞ (fun p : Data M m => columns p i) w :=
    contDiffAt_fst.clm_apply contDiffAt_const
  let L : (Fin M.dim → Fin M.dim → ℝ) →L[ℝ] Matrix (Fin M.dim) (Fin M.dim) ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hG : ContDiffAt ℝ ∞ (fun p : Data M m => Matrix.gram ℝ (columns p)) w := by
    have h : ContDiffAt ℝ ∞ (fun p : Data M m => fun i j => ⟪columns p i,columns p j⟫_ℝ) w :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (hc i).inner ℝ (hc j)
    exact L.contDiff.contDiffAt.comp w h
  have hi (i j : Fin M.dim) : ContDiffAt ℝ ∞
      (fun p : Data M m => (Matrix.gram ℝ (columns p))⁻¹ i j) w := by
    let R : Matrix (Fin M.dim) (Fin M.dim) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap _ _ i j)
    have hinv : ContDiffAt ℝ ∞ Ring.inverse (Matrix.gram ℝ (columns w)) := by
      obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact R.contDiff.contDiffAt.comp w (ContDiffAt.comp (g := Ring.inverse)
      (f := fun p : Data M m => Matrix.gram ℝ (columns p)) w hinv hG)
  unfold rhs
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hi i j).smul ?_
  have hn : ContDiffAt ℝ ∞ (fun p : Data M m => p.2 (vec M i) (vec M j)) w :=
    (contDiffAt_snd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  unfold transverse Matrix.mulVec dotProduct
  exact hn.sub (ContDiffAt.sum (s := Finset.univ) fun l _ => (ContDiffAt.sum (s := Finset.univ)
    fun k _ => (hi l k).mul ((hc k).inner ℝ hn)).smul (hc l))
end Formula

section Joining
open MeanFixedChartBounds
variable {T b : ℝ} {G : ℝ → M → Ambient m}
def patchMap (G : ℝ → M → Ambient m) (a : M) (p : ℝ × Model M) :=
  G p.1 ((extChartAt M.model a).symm p.2)

lemma patch_smooth {I : Set ℝ} (hf : closedMCF I G) (a : M) :
    ContDiffOn ℝ ∞ (patchMap G a) (I ×ˢ (extChartAt M.model a).target) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  let e := extChartAt M.model a
  have h : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model M)) (𝓘(ℝ,ℝ).prod M.model) ∞
      (fun q : ℝ × Model M => (q.1,e.symm q.2)) (t,z) :=
    contMDiffAt_fst.prodMk ((inverseSmooth hf.1.2 hz).comp (f := Prod.snd) (t,z) contMDiffAt_snd)
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have hc := (hf.2.2.2.1 (t,e.symm z) ⟨ht,trivial⟩).comp (t,z)
    (h.contMDiffWithinAt (s := I ×ˢ e.target)) (fun q hq => And.intro hq.1 (mem_univ _))
  exact hc

lemma right_cont (hr : T < b) (hg : closedMCF (Icc T b) G) (a : M) (k : ℕ) :
    ContinuousOn (jetX (patchMap G a) k) (Icc T b ×ˢ (extChartAt M.model a).target) := by
  let U := (extChartAt M.model a).target
  have h : ContDiffOn ℝ ∞ (patchMap G a ∘ Prod.swap) (U ×ˢ Icc T b) :=
    (patch_smooth hg a).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun _ h => ⟨h.2,h.1⟩)
  have hh := Parabolic.C06_05.Extension.continuous_spatial (targetOpen hg.1.2 a)
    (uniqueDiffOn_Icc hr) k h
  exact hh.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ h => ⟨h.2,h.1⟩)

def Matches (G : ℝ → M → Ambient m) (T : ℝ) :=
  ∀ a : M, ∀ k : ℕ,
    let e := extChartAt M.model a
    TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (G t ∘ e.symm))
      (iteratedFDeriv ℝ k (G T ∘ e.symm)) (𝓝[<] T) e.target

lemma seam_cont (hr : T < b) (hg : closedMCF (Icc T b) G) (hl : Matches G T)
    (a : M) (k : ℕ) {z : Model M} (hz : z ∈ (extChartAt M.model a).target) :
    ContinuousAt (jetX (patchMap G a) k) (T,z) := by
  let U := (extChartAt M.model a).target
  let J := jetX (patchMap G a) k
  have hj := right_cont hr hg a k
  have hs : ContinuousWithinAt (fun y => J (T,y)) U z :=
    (hj (T,z) ⟨⟨le_rfl,hr.le⟩,hz⟩).comp (continuousWithinAt_const.prodMk continuousWithinAt_id)
      (fun _ h => And.intro (left_mem_Icc.mpr hr.le) h)
  have hleft : ContinuousWithinAt J (Iio T ×ˢ U) (T,z) := by
    let l := 𝓝[Iio T ×ˢ U] (T,z)
    have ht : Tendsto Prod.fst l (𝓝[<] T) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun _ h => h.1⟩
    have hx : Tendsto Prod.snd l (𝓝[U] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun _ h => h.2⟩
    have hu : TendstoLocallyUniformlyOn (fun p : ℝ × Model M => fun y => J (p.1,y))
        (fun y => J (T,y)) l U := by
      intro s h y hy
      obtain ⟨V,hV,h'⟩ := hl a k s h y hy
      exact ⟨V,hV,ht.eventually h'⟩
    exact hu.tendsto_comp hs hz hx
  apply (hleft.union (hj (T,z) ⟨⟨le_rfl,hr.le⟩,hz⟩)).continuousAt
  filter_upwards [prod_mem_nhds (gt_mem_nhds hr) ((targetOpen hg.1.2 a).mem_nhds hz)] with q hq
  rcases lt_or_ge q.1 T with h|h
  · exact Or.inl ⟨h,hq.2⟩
  · exact Or.inr ⟨⟨h,le_of_lt hq.1⟩,hq.2⟩

lemma joined_patch (hr : T < b) (hf : closedMCF (Ico 0 T) G)
    (hg : closedMCF (Icc T b) G)
    (hp : normalParametrization (Ico 0 T) G) (hq : normalParametrization (Icc T b) G)
    (hl : Matches G T) (a : M) :
    ContDiffOn ℝ ∞ (patchMap G a) (Ioo 0 b ×ˢ (extChartAt M.model a).target) := by
  let e := extChartAt M.model a
  let S := Ioo 0 b ×ˢ e.target
  have ho : IsOpen S := isOpen_Ioo.prod (targetOpen hf.1.2 a)
  let u := patchMap G a
  let v := fun p : ℝ × Model M => rhs (M := M) (m := m) (dx u p,dx (dx u) p)
  have hs (p : ℝ × Model M) (h : p ∈ S) : hypersurface (G p.1) := by
    rcases lt_or_ge p.1 T with l|l
    · exact (hf.2.2.2.2 _ ⟨h.1.1.le,l⟩).1
    · exact (hg.2.2.2.2 _ ⟨l,h.1.2.le⟩).1
  have hu (p : ℝ × Model M) (h : p ∈ S) (hne : p.1 ≠ T) : ContDiffAt ℝ ∞ u p := by
    have hz := (targetOpen hf.1.2 a).mem_nhds h.2
    rcases hne.lt_or_gt with l|l
    · exact (patch_smooth hf a).contDiffAt (prod_mem_nhds (Ico_mem_nhds h.1.1 l) hz)
    · exact (patch_smooth hg a).contDiffAt (prod_mem_nhds (Icc_mem_nhds l h.1.2) hz)
  have hv (p : ℝ × Model M) (h : p ∈ S) (hne : p.1 ≠ T) :
      HasDerivAt (fun t => u (t,p.2)) (v p) p.1 := by
    have he : meanVector (G p.1) (e.symm p.2) = v p := (formula (hs p h) h.2).2
    rw [← he]
    rcases hne.lt_or_gt with l|l
    · exact (hp _ ⟨h.1.1.le,l⟩ (e.symm p.2)).hasDerivAt (Ico_mem_nhds h.1.1 l)
    · exact (hq _ ⟨l.le,h.1.2.le⟩ (e.symm p.2)).hasDerivAt (Icc_mem_nhds l h.1.2)
  have reg (n : ℕ) : Spatial S n u := by
    induction n with
    | zero =>
      refine ⟨fun p h => contMDiffAt_iff_contDiffAt.mp (((hs p h).2.2.1 _).comp p.2
        (inverseSmooth hf.1.2 h.2)),fun k => ?_⟩
      rw [Nat.cast_zero,contDiffOn_zero]
      rintro ⟨t,z⟩ h
      by_cases ht : t = T
      · subst t
        exact (seam_cont hr hg hl a k h.2).continuousWithinAt
      exact (jet_smooth (hu _ h ht) k).continuousAt.continuousWithinAt
    | succ n ih =>
      have hw : Spatial S n v := Spatial.map ho (ih.next.pair ih.next.next) (g := rhs)
        (fun p h => rhs_smooth (formula (hs p h) h.2).1)
      exact ih.gain ho hw hu hv
  exact contDiffOn_infty.mpr fun n => (reg n).base

lemma joined_smooth (ht : 0 < T) (hr : T < b) (hf : closedMCF (Ico 0 T) G)
    (hg : closedMCF (Icc T b) G)
    (hp : normalParametrization (Ico 0 T) G) (hq : normalParametrization (Icc T b) G)
    (hl : Matches G T) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞ (Function.uncurry G)
      (Icc 0 b ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨h,_⟩
  rcases lt_trichotomy t T with l|rfl|l
  · apply (hf.2.2.2.1 (t,x) ⟨⟨h.1,l⟩,trivial⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (gt_mem_nhds l))] with p h hp
    exact ⟨⟨h.1.1,hp⟩,trivial⟩
  · let e := extChartAt M.model x
    have hc : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model M)) 𝓘(ℝ,Ambient m) ∞
        (patchMap G x) (t,e x) := by
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact contMDiffAt_iff_contDiffAt.mpr ((joined_patch hr hf hg hp hq hl x).contDiffAt
        (prod_mem_nhds (Ioo_mem_nhds ht hr) ((targetOpen hf.1.2 x).mem_nhds (mem_extChartAt_target x))))
    have he : ContMDiffAt (𝓘(ℝ,ℝ).prod M.model) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model M)) ∞
        (fun p : ℝ × M => (p.1,e p.2)) (t,x) :=
      contMDiffAt_fst.prodMk ((contMDiffAt_extChartAt (I := M.model) (x := x)).comp
        (f := Prod.snd) (t,x) contMDiffAt_snd)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hc.comp (t,x) he).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x))] with p hp
    exact congrArg (G p.1) (e.left_inv hp).symm
  · apply (hg.2.2.2.1 (t,x) ⟨⟨l.le,h.2⟩,trivial⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (lt_mem_nhds l))] with p h hp
    exact ⟨⟨le_of_lt hp,h.1.2⟩,trivial⟩

lemma join (ht : 0 < T) (hr : T < b) (hf : closedMCF (Ico 0 T) G)
    (hg : closedMCF (Icc T b) G)
    (hp : normalParametrization (Ico 0 T) G) (hq : normalParametrization (Icc T b) G)
    (hl : Matches G T) :
    closedMCF (Icc 0 b) G ∧ normalParametrization (Icc 0 b) G := by
  have hc := joined_smooth ht hr hf hg hp hq hl
  have h (t : ℝ) (ht' : t ∈ Icc 0 b) :
      ∃ I ⊆ Icc 0 b, t ∈ I ∧ UniqueDiffOn ℝ I ∧ smoothMCF I G ∧ normalParametrization I G := by
    rcases lt_or_ge t T with l|l
    · exact ⟨Ico 0 T, fun _ h => ⟨h.1,(h.2.trans hr).le⟩,
        ⟨ht'.1,l⟩,uniqueDiffOn_Ico 0 T,hf.2,hp⟩
    exact ⟨Icc T b,Icc_subset_Icc_left ht.le,⟨l,ht'.2⟩,uniqueDiffOn_Icc hr,hg.2,hq⟩
  have hn : normalParametrization (Icc 0 b) G := by
    intro t h' x
    obtain ⟨I,hs,hi,hu,_,hn⟩ := h t h'
    have hh : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Ambient m) ∞ (fun s => G s x) (Icc 0 b) :=
      hc.comp (f := fun s => (s,x)) (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun _ hs => ⟨hs,trivial⟩)
    have hd := (hh.contDiffOn.differentiableOn (by simp) t h').hasDerivWithinAt
    rw [← (hn t hi x).derivWithin (hu t hi),(hd.mono hs).derivWithin (hu t hi)]
    exact hd
  have h0 := ht.trans hr
  refine ⟨⟨hf.1,inferInstance,⟨0,left_mem_Icc.mpr h0.le,b,right_mem_Icc.mpr h0.le,h0.ne⟩,hc,?_⟩,hn⟩
  intro t h'
  obtain ⟨I,_,hi,_,hs,_⟩ := h t h'
  refine ⟨(hs.2.2.2 t hi).1,fun x ν hν => ?_⟩
  rw [(hn t h' x).derivWithin (uniqueDiffOn_Icc h0 t h')]
  exact NormalGraph.pairing_meanVector hs hi hν

end Joining

theorem extension : Specs.IndexGeometry.GEO12.D0405.extension := by
  intro M m T F hf hp he hb
  obtain ⟨a,ha⟩ := hf.2.2.1.nonempty
  have ht := ha.1.trans_lt ha.2
  obtain ⟨b,hr,G,hg,hc,hq,hi,hl⟩ := restart hf hp he hb
  have hs : closedMCF (Ico 0 T) G := ⟨hf.1,NormalGraph.smoothMCF_congr hf.2 hg⟩
  have hn : normalParametrization (Ico 0 T) G := by
    intro t h x
    rw [hg h]
    exact (hp t h x).congr (fun s hs => congrFun (hg hs) x) (congrFun (hg h) x)
  have hm : Matches G T := by
    intro a k e u hu y hy
    obtain ⟨V,hV,h⟩ := hl a k u hu y hy
    refine ⟨V,hV,?_⟩
    filter_upwards [h,Ico_mem_nhdsLT ht] with t ht' ht''
    rwa [hg ht'']
  obtain ⟨hf',hn'⟩ := join ht hr hs hc hn hq hm
  exact ⟨b,hr,G,hg,hf',hn',hi⟩


section Change
open NormalGraph _root_.IndexGeometry.GEO12.Pullback
set_option backward.isDefEq.respectTransparency false
open private chart_smooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Avoidance

lemma dual_pair (hi : Function.Injective (differential f x)) (e b : Frame M x)
    (A B : Tangent M x →ₗ[ℝ] ℝ) :
    (∑ i, A (e i) * B (dualFrame f x e i)) =
      ∑ i, A (b i) * B (dualFrame f x b i) := by
  have h (i : Fin M.dim) : B (dualFrame f x e i) =
      ∑ j, e.equivFun (b j) i * B (dualFrame f x b j) := by
    conv_lhs => rw [← dualFrame_decomp hi b (dualFrame f x e i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,real_inner_comm,dualFrame_coord hi,smul_eq_mul]
  simp_rw [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => lhs; rw [← e.sum_equivFun (b j),map_sum]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul]; ring

def sizeIn (f : M → Ambient m) (x : M) (ν : Ambient m) (e : Frame M x) :=
  let G := (inducedGram f x e)⁻¹
  let h := fun i j => flowSecondForm f x ν (e i) (e j)
  ∑ i, ∑ j, G i j * (∑ a, ∑ c, G a c * (h i a * h j c))

lemma size_dual (hf : hypersurface f) (ν : Ambient m) (e : Frame M x) :
    sizeIn f x ν e =
    ∑ i, ∑ j, formLinear f x ν (e i) (e j) *
      formLinear f x ν (dualFrame f x e i) (dualFrame f x e j) := by
  have he (u v : Tangent M x) : formLinear f x ν u v = flowSecondForm f x ν u v :=
    formLinear_eq ((chart_smooth hf x).of_le (by simp)) ν u v
  unfold sizeIn dualFrame
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

lemma size_frame (hf : hypersurface f) (ν : Ambient m) (e b : Frame M x) :
    sizeIn f x ν e = sizeIn f x ν b := by
  rw [size_dual hf,size_dual hf]
  let A := formLinear f x ν
  let D := dualFrame f x
  trans ∑ i, ∑ j, A (e i) (b j) * A (D e i) (D b j)
  · exact Finset.sum_congr rfl fun i _ => dual_pair (hf.2.2.2 x) e b (A (e i)) (A (D e i))
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    dual_pair (hf.2.2.2 x) e b (A.flip (b j)) (A.flip (D b j))

lemma bounded_comp {I : Set ℝ} {F : ℝ → M → Ambient m}
    (hf : smoothMCF I F) (hb : BoundedForm F I) (φ : ℝ → Auto M) :
    BoundedForm (fun t => F t ∘ φ t) I := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨B,fun t ht x ν hn => ?_⟩
  have h := (hf.2.2.2 t ht).1
  have hu := (unitNormal_comp h (φ t)).mp hn
  let e := (basis x).map (dPush (φ t) x).toLinearEquiv
  have he : inducedGram (F t ∘ φ t) x (basis x) = inducedGram (F t) (φ t x) e := by
    ext i j
    simp only [inducedGram,Matrix.of_apply,differential_comp h]
    rfl
  change sizeIn (F t ∘ φ t) x ν (basis x) ≤ B
  have heq : sizeIn (F t ∘ φ t) x ν (basis x) = sizeIn (F t) (φ t x) ν e := by
    simp only [sizeIn,he,secondForm_comp h (φ t) hu]
    rfl
  rw [heq,size_frame h ν e (basis _)]
  exact hB _ ht _ ν hu
end Change

section Gauge
open _root_.IndexGeometry.GEO12.Pullback NormalGraph
variable {T : ℝ} {F : ℝ → M → Ambient m}

lemma correction_restrict (hf : closedMCF (Ico 0 T) F) {b : ℝ} (hb : 0 < b)
    (hs : Icc 0 b ⊆ Ico 0 T) :
    EqOn (cancellingField hf.2) (cancellingField (smoothMCF_restrict hf.2 hb hs)) (Icc 0 b) := by
  intro t ht
  funext x
  have hh := cancellingField_eq hf.2 (hs ht) x
  rw [← ((time_diff hf (hs ht) x).mono hs).derivWithin (uniqueDiffOn_Icc hb t ht)] at hh
  exact (hf.2.2.2.2 t (hs ht)).1.2.2.2 x (add_left_cancel
    (hh.trans (cancellingField_eq (smoothMCF_restrict hf.2 hb hs) ht x).symm))

lemma strip_gauge (hf : closedMCF (Ico 0 T) F) (b : Ioo 0 T) :
    ∃ φ : ℝ → Auto M, (∀ x, φ 0 x = x) ∧
      (∀ x, Solves (Icc 0 b.val) (cancellingField hf.2) (fun t => φ t x)) ∧
      closedMCF (Icc 0 b.val) (fun t => F t ∘ φ t) ∧
      normalParametrization (Icc 0 b.val) (fun t => F t ∘ φ t) := by
  have sub : Icc 0 b.val ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt b.property.2⟩
  have h : closedMCF (Icc 0 b.val) F := ⟨hf.1,smoothMCF_restrict hf.2 b.property.1 sub⟩
  obtain ⟨φ,hφ,h0,_,hs,hd⟩ := integrate_correction b.property.1 h (smooth_cancellingField b.property.1 h)
  have hn : normalParametrization (Icc 0 b.val) (fun t => F t ∘ φ t) := by
    intro t ht x
    dsimp only
    rw [meanVector_comp (h.2.2.2.2 t ht).1]
    exact hd t ht x
  refine ⟨φ,h0,?_,⟨hf.1,h.2.1,h.2.2.1,hs,?_⟩,hn⟩
  · intro x
    refine ⟨hφ.1.comp (f := fun t => (t,x)) (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ ht => ⟨ht,trivial⟩),fun t ht => ?_⟩
    rw [correction_restrict hf b.property.1 sub ht]
    exact hφ.2 t ht x
  intro t ht
  have ht' := (h.2.2.2.2 t ht).1
  refine ⟨hypersurface_comp ht' (φ t),fun x ν hν => ?_⟩
  have hu := (unitNormal_comp ht' (φ t)).mp hν
  change ⟪derivWithin (fun s => F s (φ s x)) (Icc 0 b.val) t,ν⟫_ℝ = _
  rw [(hd t ht x).derivWithin (uniqueDiffOn_Icc b.property.1 t ht),scalarMean_comp ht' _ hu]
  exact pairing_meanVector h.2 ht hu

lemma coherent (hf : closedMCF (Ico 0 T) F) {b c : Ioo 0 T} {u v : ℝ → M}
    (hu : Solves (Icc 0 b.val) (cancellingField hf.2) u)
    (hv : Solves (Icc 0 c.val) (cancellingField hf.2) v) (h0 : u 0 = v 0)
    {t : ℝ} (hb : t ∈ Icc 0 b.val) (hc : t ∈ Icc 0 c.val) : u t = v t := by
  let r := min b.val c.val
  have hr : 0 < r := lt_min b.property.1 c.property.1
  have sub : Icc 0 r ⊆ Ico 0 T := fun _ h =>
    ⟨h.1,(h.2.trans (min_le_left _ _)).trans_lt b.property.2⟩
  have hh : closedMCF (Icc 0 r) F := ⟨hf.1,smoothMCF_restrict hf.2 hr sub⟩
  have hX : SmoothField (Icc 0 r) (cancellingField hf.2) := by
    apply (smooth_cancellingField hr hh).within.congr
    intro p hp
    rw [correction_restrict hf hr sub hp.1]
  have hu' := hu.restrict_interval hr (Icc_subset_Icc_right (min_le_left _ _))
  have hv' := hv.restrict_interval hr (Icc_subset_Icc_right (min_le_right _ _))
  have h : t ∈ Icc 0 r := ⟨hb.1,le_min hb.2 hc.2⟩
  have h' : 0 ∈ Icc 0 r := left_mem_Icc.mpr hr.le
  exact (hu'.patch ordConnected_Icc).agree (hv'.patch ordConnected_Icc)
    (local_uniqueness hf.1.2 hr hX) (s := 0) ⟨h',h'⟩ h0 ⟨h,h⟩

/-- Exhaust the half-open interval by closed strips. Uniqueness for the
correction ODE makes the chosen diffeomorphisms agree on overlaps. -/
lemma gauge (hf : closedMCF (Ico 0 T) F) :
    ∃ φ : ℝ → Auto M, (∀ x, φ 0 x = x) ∧
      closedMCF (Ico 0 T) (fun t => F t ∘ φ t) ∧
      normalParametrization (Ico 0 T) (fun t => F t ∘ φ t) := by
  obtain ⟨a,ha⟩ := hf.2.2.1.nonempty
  have ht := ha.1.trans_lt ha.2
  choose ψ h0 hs hc hn using strip_gauge hf
  have ex (t : ℝ) : ∃ b : Ioo 0 T, t ∈ Ico 0 T → t < b.val := by
    by_cases h : t ∈ Ico 0 T
    · obtain ⟨b,hb,hb'⟩ := exists_between h.2
      exact ⟨⟨b,h.1.trans_lt hb,hb'⟩,fun _ => hb⟩
    exact ⟨⟨a/2+T/2, by constructor <;> linarith [ha.1,ha.2]⟩,fun he => (h he).elim⟩
  choose r hr using ex
  let φ := fun t => ψ (r t) t
  let G := fun t => F t ∘ φ t
  have agree (b : Ioo 0 T) : EqOn G (fun t => F t ∘ ψ b t) (Icc 0 b.val) := by
    intro t h
    have h' : t ∈ Ico 0 T := ⟨h.1,h.2.trans_lt b.property.2⟩
    funext x
    exact congrArg (F t) (coherent hf (hs (r t) x) (hs b x)
      ((h0 _ _).trans (h0 _ _).symm) ⟨h.1,(hr _ h').le⟩ h)
  have sm (b : Ioo 0 T) := smoothMCF_congr (hc b).2 (agree b)
  have norm (b : Ioo 0 T) : normalParametrization (Icc 0 b.val) G := by
    intro t h x
    rw [agree b h]
    exact (hn b t h x).congr (fun s h' => congrFun (agree b h') x) (congrFun (agree b h) x)
  have hg : normalParametrization (Ico 0 T) G := by
    intro t h x
    apply (norm (r t) t ⟨h.1,(hr t h).le⟩ x).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hr t h))]
      with s hs' h'
    exact ⟨hs'.1,le_of_lt h'⟩
  refine ⟨φ,h0 _,⟨hf.1,hf.2.1,hf.2.2.1,?_,?_⟩,hg⟩
  · rintro ⟨t,x⟩ ⟨h,_⟩
    apply ((sm (r t)).2.2.1 (t,x) ⟨⟨h.1,(hr t h).le⟩,trivial⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (gt_mem_nhds (hr t h)))] with p h' h''
    exact ⟨⟨h'.1.1,le_of_lt h''⟩,trivial⟩
  intro t h
  have hi : t ∈ Icc 0 (r t).val := ⟨h.1,(hr t h).le⟩
  refine ⟨((sm (r t)).2.2.2 t hi).1, fun x ν hν => ?_⟩
  change ⟪derivWithin (fun s => G s x) (Ico 0 T) t,ν⟫_ℝ = _
  rw [(hg t h x).derivWithin (uniqueDiffOn_Ico 0 T t h)]
  exact pairing_meanVector (sm (r t)) hi hν

theorem geometricExtension : Specs.IndexGeometry.GEO12.D0405.geometricExtension := by
  intro M m T F hf he hb
  obtain ⟨φ,h0,hg,hn⟩ := gauge hf
  obtain ⟨b,hr,G,hG,hc,hp,hi⟩ := extension hg hn
    (fun t h => (he t h).comp (φ t).toHomeomorph.isEmbedding) (bounded_comp hf.2 hb φ)
  obtain ⟨t,ht⟩ := hf.2.2.1.nonempty
  refine ⟨b,hr,G,?_,?_,hc,hp,hi⟩
  · rw [hG (show 0 ∈ Ico 0 T from ⟨le_rfl,ht.1.trans_lt ht.2⟩)]
    exact funext fun x => congrArg (F 0) (h0 x)
  intro s hs
  rw [hG hs]
  exact (φ s).surjective.range_comp _

end Gauge

theorem result : Specs.IndexGeometry.GEO12.D0405.result :=
  ⟨NormalGraph.shortTime,NormalGraph.uniqueness,MeanVariation.densityLaw,
   Support.Avoidance.disjoint,extension,geometricExtension⟩

end IndexGeometry.GEO12.D0405
