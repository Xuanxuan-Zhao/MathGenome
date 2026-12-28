import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSumArc
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DStraighten
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Filter Topology ContDiff Metric
open scoped InnerProductSpace RealInnerProductSpace
namespace JointTopology.SumArc
noncomputable section

set_option maxHeartbeats 600000
variable {S U : Set E} {p q : E} {P : Submodule ℝ E} {h : E → E}

private lemma normal (g : GraphAt S p P h)
    (hm : ∀ x ∈ S, dist p q ≤ dist x q) : q - p ∈ Pᗮ := by
  obtain ⟨_, ⟨W, hw, hs⟩, hz, hd, hp, hg⟩ := g
  apply (P.mem_orthogonal _).2
  intro v hv
  let a : ℝ → E := fun t => t • v
  have az : a 0 = 0 := zero_smul _ _
  have ad : HasDerivAt a v 0 := by
    simpa [a] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have dh : HasFDerivAt h (0 : E →L[ℝ] E) (a 0) := by
    rw [az, ← hd]
    exact ((hs.contDiffAt hw).differentiableAt (by simp)).hasFDerivAt
  let b := fun t => a t + h (a t)
  have bd : HasDerivAt b v 0 := by
    have H := ad.add (dh.comp_hasDerivAt 0 ad)
    simp only [zero_apply, add_zero] at H
    exact H
  have bz : b 0 = 0 := by simp [b, az, hz]
  have ha : Tendsto a (𝓝 0) (𝓝 0) := az ▸ ad.continuousAt.tendsto
  have hb : Tendsto b (𝓝 0) (𝓝 0) := bz ▸ bd.continuousAt.tendsto
  have hmin : IsLocalMin (fun t => ‖q - (p + b t)‖ ^ 2) 0 := by
    filter_upwards [ha.eventually hg, hb.eventually hg] with t ht ht'
    have av := P.smul_mem t hv
    have pr : P.starProjection (b t) = a t :=
      Submodule.eq_starProjection_of_mem_orthogonal av (by simpa [b] using ht.1)
    have eq : h (b t) = h (a t) := by rw [← hp (b t), pr]
    have mem := ht'.2.mpr (by rw [eq]; simpa [b, a] using av)
    simp only [bz, add_zero]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [dist_comm p q, dist_comm (p + b t) q, dist_eq_norm] using hm _ mem
  have he := hmin.hasDerivAt_eq_zero ((bd.const_add p).const_sub q).norm_sq
  simp only [bz, add_zero, inner_neg_right] at he
  rw [real_inner_comm]
  linarith


private lemma flatten (g : GraphAt S p P h) (hu : IsOpen U) (pu : p ∈ U)
    (hn : q - p ∈ Pᗮ) :
    ∃ D, FlatEnd S U p q D ∧ ∀ t : ℝ, D (p + t • (q - p)) = p + t • (q - p) := by
  obtain ⟨dim, ⟨W, hw, hs⟩, hz, hd, hp, hg⟩ := g
  let A := W ∩ (fun v => v + p) ⁻¹' U
  have ha : A ∈ 𝓝 (0 : E) :=
    inter_mem hw ((continuous_id.add (continuous_const (y := p))).continuousAt.preimage_mem_nhds
      (hu.mem_nhds (by simpa using pu)))
  obtain ⟨B, ba, bo, bz⟩ := _root_.mem_nhds_iff.mp ha
  obtain ⟨V, C, δ, vo, vz, _, _, dpos, _, cut⟩ :=
    Straightening.straighten (0 : E →L[ℝ] E) (by simp) {0} B
      isCompact_singleton bo (singleton_subset_iff.mpr bz)
      (by simp) h (hs.mono (ba.trans inter_subset_left))
      (by intro x _ hx; simp only [zero_apply] at hx
          subst x; simp [hz, hd]) (-1)
  obtain ⟨r, hr, rd⟩ := exists_between dpos
  obtain ⟨β, L, _, _, _, supp, one, formula, smooth, inv, _⟩ := cut r hr rd
  let R := Homeomorph.addRight p
  let D := (R.symm.trans L).trans R
  have applyD (x : E) : D x = L (x - p) + p := rfl
  have fix (t : ℝ) : D (p + t • (q - p)) = p + t • (q - p) := by
    have proj : P.starProjection (t • (q - p)) = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (P.zero_mem)
        (by simpa using Pᗮ.smul_mem t hn)
    rw [applyD, add_sub_cancel_left, formula, ← hp, proj, hz]
    simp [add_comm]
  refine ⟨D, ⟨?_, ?_, ?_, by simpa using fix 0, P, dim, hn, ?_⟩, fix⟩
  · exact (smooth.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  · exact (inv.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  · intro x hx
    have zero : β (x - p) = 0 := by
      by_contra ne
      have hB := (supp (subset_tsupport β ne)).1
      exact hx (by simpa using (show x - p + p ∈ U from (ba hB).2))
    rw [applyD, formula, zero, zero_smul, add_zero, sub_add_cancel]
  · have vg : V ∈ 𝓝 (0 : E) := vo.mem_nhds (vz rfl)
    have localEq : ∀ᶠ y in 𝓝 p, y ∈ S ↔ D y - p ∈ P := by
      have tr : Tendsto (fun y => y - p) (𝓝 p) (𝓝 0) := by
        have c : Continuous (fun y : E => y - p) := continuous_id.sub continuous_const
        simpa only [sub_self] using c.tendsto p
      have small : ∀ᶠ x : E in 𝓝 0, ‖x‖ < r := by
        exact Metric.eventually_nhds_iff.mpr ⟨r,hr,fun {x} hx => by simpa only [dist_zero_right] using hx⟩
      filter_upwards [tr.eventually hg, tr vg, tr.eventually small] with y hy hv hr'
      have eq := one (y-p) hv (by rw [zero_apply, sub_zero]; exact hr'.le)
      rw [applyD, add_sub_cancel_right, formula, eq, one_smul, neg_one_smul, ← sub_eq_add_neg]
      simpa using hy.2
    have dp : D p = p := by simpa using fix 0
    have ti : Tendsto D.symm (𝓝 p) (𝓝 p) := by
      simpa [D.symm_apply_eq.mpr dp.symm] using D.symm.continuous.tendsto p
    obtain ⟨s, sp, hh⟩ := Metric.eventually_nhds_iff.mp (ti.eventually localEq)
    refine ⟨s, sp, fun x hx => ?_⟩
    rw [D.image_eq_preimage_symm, mem_preimage]
    simpa using hh (mem_ball.mp hx)




private lemma avoid (D : E ≃ₜ E) (fix : ∀ t : ℝ, D (p + t • (q - p)) = p + t • (q - p))
    (hne : q ≠ p) (hm : ∀ x ∈ S, dist p q ≤ dist x q)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : p + t • (q - p) ∉ D '' S := by
  rintro ⟨x, hx, eq⟩
  have ex := D.injective (eq.trans (fix t).symm)
  subst x
  have le := hm _ hx
  rw [dist_comm p q, dist_comm _ q, dist_eq_norm, dist_eq_norm,
    show q - (p + t • (q - p)) = (1 - t) • (q - p) by
      rw [sub_smul, one_smul]; abel,
    norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2)] at le
  exact (not_lt_of_ge le) (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (sub_lt_self _ ht.1))

private lemma closest {X : Type} [MetricSpace X] {S T : Set X} (sc : IsCompact S) (tc : IsCompact T) (sn : S.Nonempty) (tn : T.Nonempty) :
    ∃ p ∈ S, ∃ q ∈ T, (∀ x ∈ S, dist p q ≤ dist x q) ∧
      (∀ x ∈ T, dist q p ≤ dist x p) := by
  obtain ⟨⟨p,q⟩, ⟨ps,qt⟩, hm⟩ := (sc.prod tc).exists_isMinOn (sn.prod tn)
    (continuous_fst.dist continuous_snd).continuousOn
  have mp : ∀ x ∈ S, dist p q ≤ dist x q := fun x hx =>
    hm (show (x,q) ∈ S ×ˢ T from ⟨hx,qt⟩)
  have mq : ∀ x ∈ T, dist q p ≤ dist x p := by
    intro x hx
    rw [dist_comm q p, dist_comm x p]
    exact hm (show (p,x) ∈ S ×ˢ T from ⟨ps,hx⟩)
  exact ⟨p,ps,q,qt,mp,mq⟩

set_option maxHeartbeats 200000 in
theorem join : joinType := by
  intro S T U V s t u v su tv dis
  obtain ⟨p,ps,q,qt,mp,mq⟩ := closest s.2.1 t.2.1 s.1 t.1
  have ne : q ≠ p := fun e => Set.disjoint_left.mp dis (su ps) (e ▸ tv qt)
  obtain ⟨P,h,g⟩ := s.2.2 p ps
  obtain ⟨Q,k,j⟩ := t.2.2 q qt
  obtain ⟨D,d,df⟩ := flatten g u (su ps) (normal g mp)
  obtain ⟨F,f,ff⟩ := flatten j v (tv qt) (normal j mq)
  refine ⟨p,ps,q,qt,D,F,fun a : ℝ => p + a • (q-p),d,f,fun _ => rfl,
    ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro a b hab
    apply smul_left_injective ℝ (sub_ne_zero.mpr ne)
    exact add_left_cancel hab
  · intro a
    rw [(((hasDerivAt_id' a).smul_const (q-p)).const_add p).deriv, one_smul]
    exact sub_ne_zero.mpr ne
  · intro a ha
    refine fun hmem => hmem.elim (avoid D df ne mp a ha) ?_
    change p + a • (q-p) ∉ F '' T
    rw [show p + a • (q-p) = q + (1-a) • (p-q) by
      rw [sub_smul, one_smul, ← neg_sub q p, smul_neg]; abel]
    exact avoid F ff ne.symm mq (1-a) ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩

open SmoothManifolds
open SmoothManifolds.InteriorInverse

private lemma graph_of_param {x : Euclidean 2} {W : Set (Euclidean 2)}
    (g : Euclidean 2 → E) (L : Euclidean 2 →L[ℝ] E)
    (wo : IsOpen W) (xw : x ∈ W) (gs : ContDiffOn ℝ ∞ g W)
    (gz : g x = 0) (gd : HasFDerivAt g L x) (li : Function.Injective L)
    (inside : ∀ᶠ y in 𝓝 x, p + g y ∈ S)
    (cover : ∀ A ∈ 𝓝 x, ∀ᶠ v in 𝓝 (0 : E), p + v ∈ S → v ∈ g '' A) :
    ∃ P h, GraphAt S p P h := by
  let P := L.toLinearMap.range
  let e : Euclidean 2 ≃L[ℝ] P :=
    (LinearEquiv.ofInjective L.toLinearMap li).toContinuousLinearEquiv
  let B := e.symm.toContinuousLinearMap.comp P.orthogonalProjectionOnto
  have pr (v : E) : L (B v) = P.starProjection v := by
    change (e (e.symm (P.orthogonalProjectionOnto v))).val = _
    rw [e.apply_symm_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  have bl (y : Euclidean 2) : B (L y) = y :=
    li ((pr _).trans (Submodule.starProjection_eq_self_iff.mpr ⟨y,rfl⟩))
  have bc : B.comp L = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext bl
  have bd := B.hasFDerivAt.comp x gd
  rw [bc] at bd
  obtain ⟨j,jx,je,js⟩ := euclidean_inverse ⊤ le_top (B ∘ g) W wo
    (B.contDiff.comp_contDiffOn gs) x xw _ bd (Function.bijective_id)
  have jz : j x = 0 := by rw [je, Function.comp_apply, gz, map_zero]
  have zt : (0 : Euclidean 2) ∈ j.target := jz ▸ j.map_source jx
  let k := j.symm ∘ B
  have kz : k 0 = x := by
    simp only [k, Function.comp_apply, map_zero]
    exact jz ▸ j.left_inv jx
  have ks : ContDiffOn ℝ ∞ k (B ⁻¹' j.target) := js.comp_continuousLinearMap B
  have kn : B ⁻¹' j.target ∈ 𝓝 (0 : E) :=
    B.continuous.continuousAt.preimage_mem_nhds (j.open_target.mem_nhds (by simpa using zt))
  have kt : Tendsto k (𝓝 0) (𝓝 x) := kz ▸ (ks.continuousOn.continuousAt kn).tendsto
  let r := fun y => g y - P.starProjection (g y)
  have rs : ContDiffOn ℝ ∞ r W := gs.sub (P.starProjection.contDiff.comp_contDiffOn gs)
  have rd : HasFDerivAt r (0 : Euclidean 2 →L[ℝ] E) x := by
    have h := gd.sub (P.starProjection.hasFDerivAt.comp x gd)
    have eq : L - P.starProjection.comp L = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      exact sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr
        (show L y ∈ P from ⟨y,rfl⟩)).symm
    rw [eq] at h
    exact h
  refine ⟨P,r ∘ k,?_,?_,?_,?_,?_,?_⟩
  · rw [← e.toLinearEquiv.finrank_eq]
    exact (Module.finrank_pi ℝ).trans (Fintype.card_fin 2)
  · exact ⟨(B ⁻¹' j.target) ∩ k ⁻¹' W, inter_mem kn (kt (wo.mem_nhds xw)),
      rs.comp (ks.mono inter_subset_left) (fun _ hy => hy.2)⟩
  · simp [r,kz,gz]
  · have d := ((ks.contDiffAt kn).differentiableAt (by simp)).hasFDerivAt
    have d' : HasFDerivAt r (0 : Euclidean 2 →L[ℝ] E) (k 0) := by rwa [kz]
    simpa using (d'.comp 0 d).fderiv
  · intro v
    have eq : B (P.starProjection v) = B v := by rw [← pr, bl]
    simp only [k,Function.comp_apply,eq]
  · filter_upwards [cover _ (j.open_source.mem_nhds jx), kt.eventually inside, kn]
      with v hv hi ht
    refine ⟨Submodule.sub_starProjection_mem_orthogonal _, ?_, ?_⟩
    · intro mem
      obtain ⟨y,hy,rfl⟩ := hv mem
      have ky : k (g y) = y := by
        change j.symm ((B ∘ g) y) = y
        rw [← je, j.left_inv hy]
      simp only [Function.comp_apply,ky,r,sub_sub_cancel]
      exact P.starProjection_apply_mem _
    · intro mem
      have eq : B (g (k v)) = B v := by
        change (B ∘ g) (j.symm (B v)) = B v
        rw [← je,j.right_inv ht]
      have proj : P.starProjection (g (k v)) = P.starProjection v := by rw [← pr,eq,pr]
      have h := Submodule.starProjection_eq_self_iff.mpr mem
      simp only [Function.comp_apply,r,map_sub,proj,
        Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem v),
        sub_self,sub_zero] at h
      have ve : v = g (k v) := by
        calc
          v = (v - (g (k v) - P.starProjection v)) + (g (k v) - P.starProjection v) := by abel
          _ = g (k v) := by rw [← h]; abel
      exact ve.symm ▸ hi

universe u

private lemma local_cover {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (f : M → E) (fc : Continuous f) (fi : Function.Injective f)
    (z : M) (c : OpenPartialHomeomorph M (Euclidean 2)) (cz : z ∈ c.source)
    (g : Euclidean 2 → E) (he : ∀ᶠ y in 𝓝 z, g (c y) = f y - f z) :
    ∀ A ∈ 𝓝 (c z), ∀ᶠ v in 𝓝 (0 : E), f z + v ∈ range f → v ∈ g '' A := by
  intro A ha
  obtain ⟨D,ds,do',dz⟩ := _root_.mem_nhds_iff.mp
    (he.and ((c.continuousAt cz).preimage_mem_nhds ha))
  have outside : f z ∉ f '' Dᶜ := by
    rintro ⟨y,hy,eq⟩
    exact hy (fi eq ▸ dz)
  have hn := (do'.isClosed_compl.isCompact.image fc).isClosed.isOpen_compl.mem_nhds outside
  have ht : Tendsto (fun v : E => f z + v) (𝓝 0) (𝓝 (f z)) := by
    have h : Continuous (fun v : E => f z + v) := continuous_const.add continuous_id
    simpa only [add_zero] using h.tendsto 0
  filter_upwards [ht hn] with v hv
  rintro ⟨y,hy⟩
  have yd : y ∈ D := by
    by_contra no
    exact hv ⟨y,no,hy⟩
  exact ⟨c y,(ds yd).2, by rw [(ds yd).1,hy,add_sub_cancel_left]⟩

theorem closedSurface_range : closedSurface_rangeType.{u} := by
  intro M _ _ a S T f closed std emb
  let _ : CompactSpace M := closed.1
  let C := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  let F := C ∘ f
  have fc : Continuous F := C.continuous.comp (continuous_iff_continuousAt.mpr
    (fun y => (emb.1 y).1))
  have fi : Function.Injective F := C.injective.comp emb.2.1
  refine ⟨range_nonempty F,isCompact_range fc,?_⟩
  rintro _ ⟨z,rfl⟩
  have iz : z ∈ manifoldInterior S := by
    rw [← compl_intrinsicBoundary]
    change z ∉ JointTopology.boundary S
    rw [show JointTopology.boundary S = ∅ from closed.2]
    simp
  obtain ⟨e,he,hz,hi⟩ := iz
  let c := ambientChart e
  have cz : z ∈ c.source := ⟨hz,hi⟩
  obtain ⟨d,hd,du,de⟩ := std
  have dz : f z ∈ d.source := by rw [du]; trivial
  obtain ⟨W,wo,xw,b,bs,be⟩ := (emb.1 z).2 e he d hd hz dz
  have bd := ((bs.contDiffAt (wo.mem_nhds xw)).differentiableAt (by simp)).hasFDerivAt
  have eq : FiniteRegularityData.chartDerivative e d f z = fderiv ℝ b (c z) :=
    FiniteRegularity.coordinateDerivative_eq e _ z hz _ ⟨b,bd,be⟩
  obtain ⟨A,B,L,hL,inj⟩ := (emb.2.2.1 z).2
  have bi := (MapClasses.differential_chart_invariants S T f z A B
    e d he hd hz dz L hL).2.1.mp inj
  rw [eq] at bi
  let g := fun y => C (b y) - F z
  have ge : ∀ᶠ y in 𝓝 z, g (c y) = F y - F z := by
    filter_upwards [be] with y hy
    change b (c y) = (d (f y)).val at hy
    simp only [g,hy,de,F,Function.comp_apply]
  have gs : ContDiffOn ℝ ∞ g W :=
    (C.contDiff.comp_contDiffOn bs).sub contDiffOn_const
  have gd := (C.toContinuousLinearMap.hasFDerivAt.comp (c z) bd).sub_const (F z)
  refine graph_of_param (p := F z) g _ wo xw gs (ge.self_of_nhds.trans (sub_self _))
    gd (C.injective.comp bi) ?_ (local_cover F fc fi z c cz g ge)
  have ct : Tendsto c.symm (𝓝 (c z)) (𝓝 z) := by
    simpa only [c.left_inv cz] using (c.symm.continuousAt (c.map_source cz)).tendsto
  filter_upwards [ct.eventually ge,c.open_target.mem_nhds (c.map_source cz)] with y hy yt
  rw [c.right_inv yt] at hy
  exact ⟨c.symm y,by rw [hy, add_sub_cancel]⟩

end
end JointTopology.SumArc
