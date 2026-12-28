import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Bundle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMorseFields
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCriticalTracks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.HadamardLocal
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Batteries.Tactic.OpenPrivate

namespace JointTopology.MorseFields
open SmoothManifolds MorseData MorseOpen Filter Topology Set Metric
open scoped ContDiff
open private coordMap extendAt mix mixExt canonical back coord equivH from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCriticalTracks
open private nearby smoothAt from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
noncomputable section
universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {x : M} {c : ModelChart n a M}

private abbrev T := Icc (0:ℝ) 1
private abbrev J := Ioo (-1:ℝ) 2

private lemma along (f : Functions S) {p : ℝ → M}
    (hc : c ∈ S.smoothStructure.val) (hp : MapsTo p J c.source)
    (hd : ContDiffOn ℝ ∞ (fun t => (c (p t)).val) J) :
    ContDiffOn ℝ ∞ (fun t => f.val (p t)) J := by
  intro t ht
  have h := hd.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have ht' : ContinuousAt p t := by
    have hq : ContinuousAt (fun s => c (p s)) t :=
      IsInducing.subtypeVal.tendsto_nhds_iff.mpr h.continuousAt
    apply ((c.symm.continuousAt (c.map_source (hp ht))).comp (f := fun s => c (p s)) hq).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (c.left_inv (hp hs)).symm
  obtain ⟨F,e⟩ := extendAt f hc (hp ht)
  apply ContDiffAt.contDiffWithinAt
  apply ((smoothAt e).comp t h).congr_of_eventuallyEq
  filter_upwards [ht'.eventually e.2.2.choose_spec.2.2.2] with y hy
  exact hy.symm

private lemma line {I : Type u} [Finite I] (v r : I → ℝ → ℝ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) J) (hr : ∀ i, ContDiffOn ℝ ∞ (r i) J)
    {δ : ℝ} (hδ : 0 < δ)
    (sep : ∀ t ∈ T, Pairwise (fun i j => δ ≤ dist (v i t) (v j t))) :
    ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      ∀ t ∈ T, ∀ i, A (t,v i t) = r i t := by
  classical
  let := Fintype.ofFinite I
  let b : ContDiffBump (0:ℝ) := ⟨δ/4,δ/2,by linarith,by linarith⟩
  let d : ContDiffBump (1/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let A := fun z : ℝ × ℝ => d z.1 * ∑ i, r i z.1 * b (z.2 - v i z.1)
  have sub : tsupport d ⊆ J := by
    rw [d.tsupport_eq]
    intro t ht
    change dist t (1/2:ℝ) ≤ 1 at ht
    rw [Real.dist_eq, abs_le] at ht
    constructor <;> linarith
  refine ⟨A,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro z
    by_cases hz : z.1 ∈ tsupport d
    · have h := isOpen_Ioo.mem_nhds (sub hz)
      refine (d.contDiffAt.comp z contDiffAt_fst).mul (ContDiffAt.sum fun i _ => ?_)
      exact (((hr i).contDiffAt h).comp z contDiffAt_fst).mul
        (b.contDiffAt.comp z (contDiffAt_snd.sub (((hv i).contDiffAt h).comp z contDiffAt_fst)))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)] with y hy
      simp [A,show d y.1 = 0 from hy]
  · let K := tsupport d ×ˢ tsupport b
    let L (i : I) := fun z : ℝ × ℝ => (z.1,z.2 + v i z.1)
    have hk (i : I) : IsCompact (L i '' K) :=
      (d.hasCompactSupport.prod b.hasCompactSupport).image_of_continuousOn
        (continuousOn_fst.prodMk (continuousOn_snd.add
          ((hv i).continuousOn.comp continuousOn_fst fun _ hz => sub hz.1)))
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion hk)
    intro z hz
    change A z ≠ 0 at hz
    obtain ⟨hd,hs⟩ := mul_ne_zero_iff.mp hz
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact mem_iUnion.mpr ⟨i,(z.1,z.2-v i z.1),
      ⟨subset_tsupport d hd,subset_tsupport b (mul_ne_zero_iff.mp hi).2⟩,
      Prod.ext rfl (sub_add_cancel _ _)⟩
  · intro t ht i
    have hd : d t = 1 := d.one_of_mem_closedBall (by
      change dist t (1/2:ℝ) ≤ 1/2
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [ht.1,ht.2])
    simp only [A,hd,one_mul]
    rw [Finset.sum_eq_single i]
    · rw [sub_self,b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),mul_one]
    · intro j _ hji
      rw [b.zero_of_le_dist, mul_zero]
      change δ/2 ≤ _
      rw [dist_zero_right,← dist_eq_norm]
      linarith [sep t ht hji.symm]
    · simp


private abbrev P (n : ℕ) := ℝ × Cov n

private lemma splitCov (l : Cov n) :
    (0,l) = ∑ i : Fin n, l (Pi.single i 1) • ((0:ℝ), (ContinuousLinearMap.proj i : Cov n)) := by
  apply Prod.ext
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_sum, Prod.smul_snd]
    ext x
    rw [sum_apply]
    conv_lhs => arg 2; rw [pi_eq_sum_univ' x]
    simp [map_sum,mul_comm]

/- Integrate along (s,tξ), holding s fixed. The dual coordinate projections
   give components of a vector in the original frame, even for n = 0. -/
private lemma divide {H : P n → ℝ} {s : ℝ}
    (hh : ∀ᶠ y in 𝓝 (s,(0:Cov n)), ContDiffAt ℝ ∞ H y) :
    ∃ V : P n → Euclidean n, ∀ᶠ y in 𝓝 (s,(0:Cov n)),
      ContDiffAt ℝ ∞ V y ∧ y.2 (V y) = H y - H (y.1,0) := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hh
  let U := ball (s,(0:Cov n)) r
  have hH : ContDiffOn ℝ ∞ H U := by
    intro y hy
    have h : ContDiffAt ℝ ∞ H y := hu hy
    exact h.contDiffWithinAt
  let L := fun z : P n × ℝ => (z.1.1,z.2 • z.1.2)
  have hl : ContDiff ℝ ∞ L := by unfold L; fun_prop
  let W := L ⁻¹' U
  have hw : IsOpen W := isOpen_ball.preimage hl.continuous
  have seg (y : P n) (hy : y ∈ U) (t : ℝ) (ht : t ∈ T) : (y,t) ∈ W := by
    change (y.1,t • y.2) ∈ U
    have ha : (y.1,(0:Cov n)) ∈ U := by
      simp only [U,mem_ball,Prod.dist_eq,max_lt_iff,dist_self] at hy ⊢
      exact ⟨hy.1,hr⟩
    simpa [U,Prod.mk_add_mk] using (convex_ball (s,(0:Cov n)) r).add_smul_mem ha (show (y.1,(0:Cov n)) + ((0:ℝ),y.2) ∈ U by simpa [Prod.mk_add_mk] using hy) ht
  let K (i : Fin n) (z : P n × ℝ) :=
    fderiv ℝ H (L z) (0, (ContinuousLinearMap.proj i : Cov n))
  have hk (i : Fin n) : ContDiffOn ℝ ∞ (K i) W :=
    ((hH.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const).comp
      hl.contDiffOn (fun _ h => h)
  let V : P n → Euclidean n := fun y i => ∫ t in (0:ℝ)..1, K i (y,t)
  refine ⟨V,?_⟩
  filter_upwards [ball_mem_nhds (s,(0:Cov n)) hr] with y hy
  constructor
  · exact contDiffAt_pi.mpr fun i =>
      (Hadamard.contDiffOn_integral W hw (K i) (hk i) U isOpen_ball seg).contDiffAt
        (isOpen_ball.mem_nhds hy)
  have hseg : MapsTo (fun t => L (y,t)) T U := seg y hy
  have hd (t : ℝ) (ht : t ∈ T) :
      HasDerivAt (fun t => H (L (y,t))) (fderiv ℝ H (L (y,t)) (0,y.2)) t := by
    have h := ((hH.contDiffAt (isOpen_ball.mem_nhds (hseg ht))).differentiableAt
      (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt t ((hasDerivAt_const t y.1).prodMk
      (by simpa using (hasDerivAt_id t).smul_const y.2))
  have hc : ContinuousOn (fun t => fderiv ℝ H (L (y,t)) (0,y.2)) T :=
    ((hH.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).continuousOn.clm_apply
      continuousOn_const).comp (by unfold L; fun_prop) hseg
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t ht => hd t (by simpa [uIcc_of_le zero_le_one] using ht))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  have eq (t : ℝ) : fderiv ℝ H (L (y,t)) (0,y.2) =
      ∑ i, y.2 (Pi.single i 1) * K i (y,t) := by
    rw [splitCov y.2,map_sum]
    simp only [map_smul,smul_eq_mul,K]
  simp only [eq] at ft
  rw [intervalIntegral.integral_finsetSum] at ft
  · conv_lhs => arg 2; rw [pi_eq_sum_univ' (V y)]
    simp only [map_sum,map_smul,smul_eq_mul,V]
    simpa [L,intervalIntegral.integral_const_mul,mul_comm] using ft
  · intro i _
    have h : ContinuousOn (fun t => K i (y,t)) T :=
      (hk i).continuousOn.comp (by fun_prop) (seg y hy)
    exact (h.intervalIntegrable_of_Icc zero_le_one).const_mul _

private abbrev Q (n : ℕ) := ℝ × Euclidean n

/- Apply the inverse function theorem to (s,x) ↦ (s,D(s,x)). Only the
   equation is restricted to T. Smoothness holds in ambient neighborhoods. -/
private lemma solve {D : Q n → Cov n} {H : Q n → ℝ} {z : Q n}
    (hd : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ D y)
    (hh : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ H y)
    (hz : ∀ᶠ y in 𝓝 z, y.1 ∈ T → D y = 0 → H y = 0)
    (hi : D z = 0 → IsNonsingular (fderiv ℝ (fun x => D (z.1,x)) z.2)) :
    ∃ V : Q n → Euclidean n, ∀ᶠ y in 𝓝 z,
      ContDiffAt ℝ ∞ V y ∧ (y.1 ∈ T → D y (V y) = H y) := by
  by_cases h : D z = 0
  swap
  · obtain ⟨v,hv⟩ : ∃ v, D z v ≠ 0 := by
      by_contra! hn
      exact h (ContinuousLinearMap.ext hn)
    refine ⟨fun y => (H y / D y v) • v,?_⟩
    filter_upwards [hd,hh,(hd.self_of_nhds.clm_apply
      (contDiffAt_const (c := v))).continuousAt.eventually_ne hv] with y hy hy' hn
    refine ⟨(hy'.div (hy.clm_apply contDiffAt_const) hn).smul contDiffAt_const,fun _ => ?_⟩
    simp [smul_eq_mul,div_mul_cancel₀ _ hn]
  let G := fun y : Q n => (y.1,D y)
  have hg : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ G y :=
    hd.mono fun _ hy => contDiffAt_fst.prodMk hy
  let B := fderiv ℝ G z
  have db : HasFDerivAt G B z := (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have inj : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    rintro ⟨t,v⟩ he
    have ef : (ContinuousLinearMap.fst ℝ ℝ (Cov n)).comp B =
        ContinuousLinearMap.fst ℝ ℝ (Euclidean n) := db.fst.unique hasFDerivAt_fst
    have et : t = 0 := by
      change ContinuousLinearMap.fst ℝ ℝ (Euclidean n) (t,v) = 0
      rw [← ef,ContinuousLinearMap.comp_apply,he,map_zero]
    subst t
    have dd : HasFDerivAt (fun x => D (z.1,x))
        ((ContinuousLinearMap.snd ℝ ℝ (Cov n)).comp B |>.comp
          (ContinuousLinearMap.inr ℝ ℝ (Euclidean n))) z.2 :=
      db.snd.comp _ (hasFDerivAt_prodMk_right z.1 z.2)
    have ev := hi h v (by
      rw [dd.fderiv]
      intro w
      change (B (0,v)).2 w = 0
      rw [he]; rfl)
    rw [ev]; rfl
  obtain ⟨e,_⟩ := equivH (hi h)
  let b := (LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap inj
    (ContinuousLinearEquiv.refl ℝ ℝ |>.prodCongr e).toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have db' : HasFDerivAt G (b : Q n →L[ℝ] P n) z := db
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let F := hg.self_of_nhds.toOpenPartialHomeomorph G db' hn
  have hm : z ∈ F.source := hg.self_of_nhds.mem_toOpenPartialHomeomorph_source db' hn
  have eq : G z = (z.1,0) := Prod.ext rfl h
  have ht : (z.1,(0:Cov n)) ∈ F.target := eq ▸ F.map_source hm
  have hinv : Tendsto F.symm (𝓝 (z.1,0)) (𝓝 z) := by
    rw [← eq]
    exact (F.symm.continuousAt (F.map_source hm)).tendsto.trans_eq
      (congrArg nhds (F.left_inv hm))
  have ho : ∀ᶠ y in 𝓝 z, (fderiv ℝ G y).IsInvertible :=
    (hg.self_of_nhds.continuousAt_fderiv hn).eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem ⟨b,rfl⟩)
  have hi' : ∀ᶠ y in 𝓝 (z.1,(0:Cov n)), ContDiffAt ℝ ∞ (H ∘ F.symm) y := by
    filter_upwards [F.open_target.mem_nhds ht,hinv.eventually hh,hinv.eventually hg,
      hinv.eventually ho] with y hy h1 h2 h3
    obtain ⟨d,ed⟩ := h3
    have de := (h2.differentiableAt (by simp)).hasFDerivAt
    rw [← ed] at de
    exact h1.comp y (F.contDiffAt_symm hy de h2)
  obtain ⟨V,hV⟩ := divide hi'
  have hg' : Tendsto G (𝓝 z) (𝓝 (z.1,0)) := eq ▸ hg.self_of_nhds.continuousAt
  have hq : Tendsto (fun y : Q n => (y.1,(0:Cov n))) (𝓝 z) (𝓝 (z.1,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  refine ⟨V ∘ G,?_⟩
  filter_upwards [hg,hg'.eventually hV,F.open_source.mem_nhds hm,
    hq.eventually (F.open_target.eventually_mem ht),(hinv.comp hq).eventually hz]
    with y hy hv hy' ht' hz'
  refine ⟨hv.1.comp y hy,fun hyt => ?_⟩
  have er : G (F.symm (y.1,0)) = (y.1,0) := F.right_inv ht'
  have ez : H (F.symm (y.1,0)) = 0 :=
    hz' ((congrArg Prod.fst er).symm ▸ hyt) (congrArg Prod.snd er)
  have el : F.symm (G y) = y := F.left_inv hy'
  simpa only [Function.comp_apply,el,show (G y).1 = y.1 from rfl,ez,sub_zero] using hv.2

private def chart (c : ModelChart n a M) := Prod.map (id : ℝ → ℝ) (coord c)

private lemma chartMap (hb : IsBoundaryless S) (hc : c ∈ S.smoothStructure.val)
    {z : ℝ × M} (hx : z.2 ∈ c.source) :
    map (chart c) (𝓝 z) = 𝓝 (chart c z) := by
  unfold chart
  rw [nhds_prod_eq,← prod_map_right,coordMap hb hc hx,nhds_prod_eq]
  rfl

private def rhs (f g : Functions S) (A : ℝ × ℝ → ℝ) (z : ℝ × M) :=
  g.val z.2 - f.val z.2 - A (z.1,mix f.val g.val z.1 z.2)

private def Works (f g : Functions S) (A : ℝ × ℝ → ℝ)
    (c : ModelChart n a M) (V : Q n → Euclidean n) (z : ℝ × M) :=
  z.2 ∈ c.source ∧ ContDiffAt ℝ ∞ V (chart c z) ∧
    (z.1 ∈ T → ∀ F, IsChartExtension S (mix f.val g.val z.1) z.2 c F →
      fderiv ℝ F (coord c z.2) (V (chart c z)) = rhs f g A z)

private lemma localField (hb : IsBoundaryless S) (f g : Functions S) (A : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ A)
    (crit : ∀ t ∈ T, ∀ y, IsCritical S (mix f.val g.val t) y →
      IsNondegenerateCritical S (mix f.val g.val t) y ∧ rhs f g A (t,y) = 0)
    (z : ℝ × M) (ht : z.1 ∈ T) :
    ∃ c ∈ S.smoothStructure.val, ∃ V, ∀ᶠ y in 𝓝 z, Works f g A c V y := by
  let : Nonempty M := ⟨z.2⟩
  obtain ⟨c,F,hf⟩ := extension f z.2
  obtain ⟨G,hg⟩ := extendAt g hf.1 hf.2.1
  let D := fun y : Q n => fderiv ℝ (mix F G y.1) y.2
  let H := fun y : Q n => G y.2 - F y.2 - A (y.1,mix F G y.1 y.2)
  have hmap := chartMap hb hf.1 (z := z) hf.2.1
  have e : ∀ᶠ y in 𝓝 z, IsChartExtension S f.val y.2 c F ∧ IsChartExtension S g.val y.2 c G :=
    continuousAt_snd.eventually ((nearby hf).and (nearby hg))
  have sm : ∀ᶠ y in 𝓝 (chart c z), ContDiffAt ℝ ∞ D y ∧ ContDiffAt ℝ ∞ H y := by
    rw [← hmap,eventually_map]
    filter_upwards [e] with y hy
    have u := smoothAt hy.1
    have v := smoothAt hy.2
    constructor
    · apply ContDiffAt.fderiv (f := fun q : Q n => mix F G q.1) (g := Prod.snd)
        (n := ∞) _ contDiffAt_snd (by simp)
      have a := u.comp (chart c y,(chart c y).2) contDiffAt_snd
      have b := v.comp (chart c y,(chart c y).2) contDiffAt_snd
      exact a.add (contDiffAt_fst.fst.mul (b.sub a))
    · have a := u.comp (chart c y) contDiffAt_snd
      have b := v.comp (chart c y) contDiffAt_snd
      exact (b.sub a).sub (ha.contDiffAt.comp _ (contDiffAt_fst.prodMk
        (a.add (contDiffAt_fst.mul (b.sub a)))))
  have he (y : ℝ × M) (u : IsChartExtension S f.val y.2 c F)
      (v : IsChartExtension S g.val y.2 c G) : H (chart c y) = rhs f g A y := by
    change G (c y.2).val - F (c y.2).val - A (y.1,mix F G y.1 (c y.2).val) = _
    have a : F (c y.2).val = f.val y.2 := u.2.2.choose_spec.2.2.2.eq_of_nhds
    have b : G (c y.2).val = g.val y.2 := v.2.2.choose_spec.2.2.2.eq_of_nhds
    simp only [rhs,mix,a,b]
  have hz : ∀ᶠ y in 𝓝 (chart c z), y.1 ∈ T → D y = 0 → H y = 0 := by
    rw [← hmap,eventually_map]
    filter_upwards [e] with y hy hyt hd
    rw [he y hy.1 hy.2]
    exact (crit y.1 hyt y.2 ⟨c,_,(mixExt hy.1 hy.2 y.1).1,hd⟩).2
  have hi (h : D (chart c z) = 0) : IsNonsingular (chartHessian (mix F G z.1) (coord c z.2)) := by
    have m := (mixExt hf hg z.1).1
    obtain ⟨d,K,_,⟨hk,rfl⟩,hn⟩ := (crit z.1 ht z.2 ⟨c,_,m,h⟩).1
    exact (Hessian.change S _ _ _ _ _ _ hk m).2.2.2.mpr hn
  obtain ⟨V,hV⟩ := solve (sm.mono fun _ h => h.1) (sm.mono fun _ h => h.2) hz hi
  rw [← hmap,eventually_map] at hV
  refine ⟨c,hf.1,V,?_⟩
  filter_upwards [e,hV] with y hy hv
  refine ⟨hy.1.2.1,hv.1,?_⟩
  intro hyt K hk
  have eq := (canonical hb hk).symm.trans (canonical hb (mixExt hy.1 hy.2 y.1).1)
  rw [eq.fderiv_eq]
  exact (hv.2 hyt).trans (he y hy.1 hy.2)

private def Weight (S : Manifold n a M) (w : ℝ × M → ℝ) : Prop :=
  ∀ z : ℝ × M, ∀ d ∈ S.smoothStructure.val, z.2 ∈ d.source →
    ∃ W : Q n → ℝ, ContDiffAt ℝ ∞ W (chart d z) ∧
      (fun y => W (chart d y)) =ᶠ[𝓝 z] w

private lemma cutoff (S : Manifold n a M) {z : ℝ × M} {U : Set (ℝ × M)}
    (hu : U ∈ 𝓝 z) :
    ∃ w : ℝ × M → ℝ, Weight S w ∧ HasCompactSupport w ∧ tsupport w ⊆ U ∧
      (∀ y, 0 ≤ w y) ∧ ∀ᶠ y in 𝓝 z, w y = 1 := by
  rw [nhds_prod_eq] at hu
  obtain ⟨B,hb,C,hc,hs⟩ := Filter.mem_prod_iff.mp hu
  obtain ⟨r,hr,hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hb
  let b : ContDiffBump z.1 := ⟨r/2,r,by linarith,by linarith⟩
  obtain ⟨D,hd,ho,hx⟩ := mem_nhds_iff.mp hc
  obtain ⟨η,hη,hk,he,V,hv,hm,h1⟩ :=
    Differential.fixedCutoff S {z.2} D isCompact_singleton ho (singleton_subset_iff.mpr hx)
  let e : Functions S := ⟨fun x => (η x).val,hη⟩
  let w := fun y : ℝ × M => b y.1 * e.val y.2
  have sub : tsupport w ⊆ tsupport b ×ˢ tsupport e.val := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro y hy
    obtain ⟨u,v⟩ := mul_ne_zero_iff.mp (show b y.1 * e.val y.2 ≠ 0 from hy)
    exact ⟨subset_tsupport b u,subset_tsupport e.val v⟩
  refine ⟨w,?_,(b.hasCompactSupport.prod hk).of_isClosed_subset (isClosed_tsupport _) sub,
    sub.trans ((Set.prod_mono ?_ (he.trans hd)).trans hs),
    fun y => mul_nonneg b.nonneg (η y.2).property.1,?_⟩
  · intro y d hD hy
    obtain ⟨F,hf⟩ := extendAt e hD hy
    refine ⟨fun q => b q.1 * F q.2,(b.contDiffAt.comp _ contDiffAt_fst).mul
      ((smoothAt hf).comp (chart d y) contDiffAt_snd),?_⟩
    filter_upwards [continuousAt_snd.eventually hf.2.2.choose_spec.2.2.2] with q hq
    exact congrArg (fun v => b q.1 * v) hq
  · rw [b.tsupport_eq]
    exact hrb
  · filter_upwards [continuousAt_fst.eventually b.eventuallyEq_one,
      continuousAt_snd.preimage_mem_nhds (hv.mem_nhds (hm (mem_singleton z.2)))] with y hy hy'
    change b y.1 * (η y.2).val = 1
    rw [show b y.1 = 1 from hy,h1 y.2 hy',one_mul]

/- The extra denominator term vanishes when the sum is at least one
   and prevents division by zero outside the covered cylinder. -/
private lemma normalize {k : ℕ} (w : Fin k → ℝ × M → ℝ)
    (hw : ∀ i, Weight S (w i)) (hn : ∀ i y, 0 ≤ w i y)
    (hc : ∀ y : ℝ × M, y.1 ∈ T → ∃ i, w i y = 1) :
    ∃ u : Fin k → ℝ × M → ℝ, (∀ i, Weight S (u i) ∧ tsupport (u i) ⊆ tsupport (w i)) ∧
      ∀ y : ℝ × M, y.1 ∈ T → ∑ i, u i y = 1 := by
  let m := fun y => ∑ i, w i y
  let d := fun t => t + expNegInvGlue (1-t)
  have pos (y) : 0 < d (m y) := by
    have h : 0 ≤ m y := Finset.sum_nonneg fun i _ => hn i y
    rcases h.eq_or_lt with e|e
    · rw [← e]
      exact add_pos_of_nonneg_of_pos le_rfl (expNegInvGlue.pos_of_pos (by norm_num))
    exact add_pos_of_pos_of_nonneg e (expNegInvGlue.nonneg _)
  refine ⟨fun i y => w i y * (d (m y))⁻¹,fun i => ⟨?_,tsupport_mul_subset_left
    (f := w i) (g := fun y => (d (m y))⁻¹)⟩,?_⟩
  · intro y c hc hy
    choose W hW he using fun j => hw j y c hc hy
    let L := fun x => ∑ j, W j x
    have hl : ContDiffAt ℝ ∞ L (chart c y) := ContDiffAt.sum fun j _ => hW j
    have eq : (fun x => L (chart c x)) =ᶠ[𝓝 y] m := by
      filter_upwards [eventually_all.mpr he] with q hq
      exact Finset.sum_congr rfl fun j _ => hq j
    have hd : ContDiff ℝ ∞ d := contDiff_id.add
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
    refine ⟨fun x => W i x * (d (L x))⁻¹,(hW i).mul
      ((hd.contDiffAt.comp _ hl).inv ?_),?_⟩
    · change d (L (chart c y)) ≠ 0
      exact (congrArg d eq.eq_of_nhds).trans_ne (pos y).ne'
    · filter_upwards [he i,eq] with q hq hq'
      exact congrArg₂ (fun a b => a * (d b)⁻¹) hq hq'
  · intro y hy
    obtain ⟨i,hi⟩ := hc y hy
    have h : 1 ≤ m y := hi ▸ Finset.single_le_sum (f := fun i => w i y)
      (fun i _ => hn i y) (Finset.mem_univ i)
    rw [← Finset.sum_mul]
    change m y * (m y + expNegInvGlue (1-m y))⁻¹ = 1
    rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h),add_zero,mul_inv_cancel₀ (by linarith)]

private lemma patch [CompactSpace M] (f g : Functions S) (A : ℝ × ℝ → ℝ)
    (loc : ∀ z : ℝ × M, z.1 ∈ T →
      ∃ c ∈ S.smoothStructure.val, ∃ V, ∀ᶠ y in 𝓝 z, Works f g A c V y) :
    ∃ (k : ℕ) (c : Fin k → ModelChart n a M) (w : Fin k → ℝ × M → ℝ)
      (V : Fin k → Q n → Euclidean n),
      (∀ i, c i ∈ S.smoothStructure.val ∧ HasCompactSupport (w i) ∧ Weight S (w i) ∧
        ∀ z ∈ tsupport (w i), Works f g A (c i) (V i) z) ∧
      ∀ z : ℝ × M, z.1 ∈ T → ∑ i, w i z = 1 := by
  classical
  let K : Set (ℝ × M) := T ×ˢ univ
  have hk : IsCompact K := isCompact_Icc.prod isCompact_univ
  choose c hc V hv using fun z : K => loc z.val z.property.1
  choose w hw hs he hn ho using fun z : K =>
    cutoff S (z := z.val) (U := {y | Works f g A (c z) (V z) y}) (hv z)
  obtain ⟨t,ht⟩ := hk.elim_nhds_subcover' (fun x hx => {y | w ⟨x,hx⟩ y = 1})
    (fun x hx => ho ⟨x,hx⟩)
  let e := (Fintype.equivFin ↥t).symm
  let j := fun i => (e i).val
  have cover (y : ℝ × M) (hy : y.1 ∈ T) : ∃ i, w (j i) y = 1 := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp (ht (show y ∈ K from ⟨hy,trivial⟩))
    obtain ⟨hz',heq⟩ := mem_iUnion.mp hz
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz'⟩
    exact ⟨i,by unfold j; rw [hi]; exact heq⟩
  obtain ⟨u,hu,hu'⟩ := normalize (fun i => w (j i))
    (fun i => hw (j i)) (fun i => hn (j i)) cover
  refine ⟨_,fun i => c (j i),u,fun i => V (j i),fun i =>
    ⟨hc _,(hs (j i)).of_isClosed_subset (isClosed_tsupport _) (hu i).2,
      (hu i).1,fun _ h => he _ ((hu i).2 h)⟩,hu'⟩

theorem fields : fieldsType.{u} := by
  intro n a M _ _ S hb f hf hinj
  let := cTwo S
  let I := {x : M // IsCritical S f.val x}
  let : Finite I := (finiteCritical S f.val hf).to_subtype
  obtain ⟨U,δ,hδ,_,_,htr⟩ :=
    CriticalTracks.tracks S hb f hf hinj (fun _ => univ) (fun _ => univ_mem)
  filter_upwards [htr] with g hg
  obtain ⟨p,_,hp⟩ := hg
  let v := fun (i : I) (t : ℝ) => mix f.val g.val t (p i t)
  let r := fun (i : I) (t : ℝ) => g.val (p i t) - f.val (p i t)
  have sm (i : I) : ContDiffOn ℝ ∞ (v i) J ∧ ContDiffOn ℝ ∞ (r i) J := by
    obtain ⟨c,hc,_,_,hm,hd⟩ :=
      ((hp 0 ⟨le_rfl,zero_le_one⟩).1 i).2.2.1
    have h := along f hc hm hd
    have h' := (along g hc hm hd).sub h
    exact ⟨h.add (contDiffOn_id.mul h'),h'⟩
  obtain ⟨A,ha,hk,he⟩ := line v r (fun i => (sm i).1) (fun i => (sm i).2) hδ
    (fun t ht => (hp t ht).2.2)
  have crit : ∀ t ∈ T, ∀ y, IsCritical S (mix f.val g.val t) y →
      IsNondegenerateCritical S (mix f.val g.val t) y ∧ rhs f g A (t,y) = 0 := by
    intro t ht y hy
    obtain ⟨i,rfl⟩ := (hp t ht).2.1 y hy
    exact ⟨((hp t ht).1 i).2.2.2.1,sub_eq_zero.mpr (he t ht i).symm⟩
  obtain ⟨k,c,w,V,hw,hs⟩ := patch f g A (localField hb f g A ha crit)
  refine ⟨A,ha,hk,k,c,w,V,fun i => ⟨(hw i).1,(hw i).2.1,(hw i).2.2.1,
    fun z hz => ?_⟩,?_⟩
  · have h := (hw i).2.2.2 z hz
    exact ⟨h.1,h.2.1⟩
  · intro s ht x h F hF
    calc
      _ = ∑ i, w i (s,x) * rhs f g A (s,x) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : w i (s,x) = 0
        · rw [hi,zero_mul,zero_mul]
        exact congrArg (fun t => w i (s,x) * t)
          (((hw i).2.2.2 (s,x) (subset_tsupport _ hi)).2.2 ht _ (hF i hi))
      _ = _ := by rw [← Finset.sum_mul,hs (s,x) ht,one_mul]; rfl

open TangentBundleData BundleOperationsData

private lemma upgrade (hb : IsBoundaryless S) (hc : c ∈ S.smoothStructure.val)
    {z : ℝ × M} (hz : z.2 ∈ c.source) (b : ℝ × M → Euclidean n)
    (h : ∀ᶠ y in 𝓝 z, ∃ G : Q n → Euclidean n, ContDiffAt ℝ ∞ G (chart c y) ∧
      (fun q => G (chart c q)) =ᶠ[𝓝 y] b) :
    JointExtension (chart c) b z := by
  obtain ⟨F,_,he⟩ := h.self_of_nhds
  have hh : ∀ᶠ v in 𝓝 (chart c z), ContDiffAt ℝ ∞ F v := by
    rw [← chartMap hb hc hz,eventually_map]
    filter_upwards [h, eventually_eventuallyEq_nhds.mpr he,
      continuousAt_snd.preimage_mem_nhds (c.open_source.mem_nhds hz)] with y hy hy' hcy
    obtain ⟨G,hG,e⟩ := hy
    apply hG.congr_of_eventuallyEq
    rw [← chartMap hb hc (z := y) hcy]
    exact hy'.trans e.symm
  obtain ⟨U,hu,ho,hm⟩ := _root_.mem_nhds_iff.mp hh
  exact ⟨U,ho,hm,F,fun _ hv => (show ContDiffAt ℝ ∞ F _ from hu hv).contDiffWithinAt,he⟩

private lemma changeBase {d : ModelChart n a M} (hd : d ∈ S.smoothStructure.val)
    (hc : c ∈ S.smoothStructure.val) (hx : x ∈ d.source) (hy : x ∈ c.source) :
    ∃ F : Euclidean n → Euclidean n, ContDiffAt ℝ ∞ F (coord d x) ∧
      (fun y => F (coord d y)) =ᶠ[𝓝 x] coord c := by
  have ht (y : M) (h : y ∈ d.source) (h' : y ∈ c.source) :
      d y ∈ (d.symm.trans c).source :=
    ⟨d.map_source h, by change d.symm (d y) ∈ c.source; simpa only [d.left_inv h] using h'⟩
  obtain ⟨U,ho,hu,F,hF,e⟩ := (S.smoothStructure.property.1.2 d hd c hc).1 _ (ht x hx hy)
  refine ⟨F,hF.contDiffAt (ho.mem_nhds hu),?_⟩
  filter_upwards [d.open_source.mem_nhds hx,c.open_source.mem_nhds hy,
    (continuous_subtype_val.continuousAt.comp (d.continuousAt hx)).preimage_mem_nhds
      (ho.mem_nhds hu)] with y h h' hm
  simpa only [coord,OpenPartialHomeomorph.trans_apply,d.left_inv h] using e (d y) (ht y h h') hm

private def liftVector (K : FiberCoordinates S) (hc : c ∈ S.smoothStructure.val)
    (w : ℝ × M → ℝ) (V : Q n → Euclidean n) (z : ℝ × M) : TangentSpace S z.2 := by
  classical
  exact if h : z.2 ∈ c.source then
    w z • (K.equiv c hc z.2 h).symm (V (chart c z)) else 0

private lemma pairing (K : FiberCoordinates S) {h : M → ℝ} (H : SmoothGerm S x)
    (eh : H.val = Germ.ofFun h) {F : Euclidean n → ℝ} (hf : IsChartExtension S h x c F)
    (D : TangentSpace S x) :
    D.val H = fderiv ℝ F (coord c x) (K.equiv c hf.1 x hf.2.1 D) := by
  obtain ⟨xs,_,E,hxs,hE,_,he⟩ := coordinate_tangent_model S x c hf.1 hf.2.1
  have eq : K.equiv c hf.1 x hf.2.1 = E := TangentBundle.chartCoordinates_unique
    (K.isCoordinates _ _ _ _) ⟨xs,hxs,hE⟩
  have hv : E D = ∑ i, D.val (xs i) • Pi.single i (1 : ℝ) := by
    ext j
    simp [hE, Pi.single_apply]
  obtain ⟨U,ho,hu,hF,e⟩ := hf.2.2
  rw [eq,hv,map_sum,he D H F ⟨⟨U,ho,hu,hF⟩,(Germ.coe_eq.mpr e).trans eh.symm⟩]
  simp only [coord,map_smul,smul_eq_mul]


private lemma liftSmooth (K : FiberCoordinates S) (hc : c ∈ S.smoothStructure.val)
    {w : ℝ × M → ℝ} {V : Q n → Euclidean n} (hw : Weight S w)
    (hv : ∀ z ∈ tsupport w, z.2 ∈ c.source ∧ ContDiffAt ℝ ∞ V (chart c z))
    {B : TangentBundleStructure S} (R : TangentRealization B)
    (z : ℝ × M) (d : ModelChart n a M) (hd : d ∈ S.smoothStructure.val)
    (hz : z.2 ∈ d.source) (i : TangentIndex S) (hi : z.2 ∈ i.val.source) :
    letI := R.space.topology
    ∃ G : Q n → Euclidean n, ContDiffAt ℝ ∞ G (chart d z) ∧
      (fun q => G (chart d q)) =ᶠ[𝓝 z] fun y =>
        (R.space.bundle.trivialization i ⟨y.2,liftVector K hc w V y⟩).2 := by
  classical
  let := R.space.topology
  have hei := continuousAt_snd.preimage_mem_nhds (x := z) (i.val.open_source.mem_nhds hi)
  by_cases h : z ∈ tsupport w
  · obtain ⟨hx,hs⟩ := hv z h
    obtain ⟨F,hF,eF⟩ := changeBase hd hc hz hx
    obtain ⟨U,ho,hu,A,hA,eA⟩ := TangentBundle.transition_smooth S K c i.val hc i.property z.2 hx hi
    obtain ⟨W,hW,eW⟩ := hw z d hd hz
    let L := fun y : Q n => (y.1,F y.2)
    have hl : ContDiffAt ℝ ∞ L (chart d z) :=
      contDiffAt_fst.prodMk (hF.comp (chart d z) (f := Prod.snd) contDiffAt_snd)
    have ez : L (chart d z) = chart c z := Prod.ext rfl eF.eq_of_nhds
    have ha : ContDiffAt ℝ ∞ (fun y : Q n => A y.2 (V y)) (L (chart d z)) := by
      rw [ez]
      exact ((hA.contDiffAt (ho.mem_nhds hu)).comp (chart c z) (f := Prod.snd) contDiffAt_snd).clm_apply hs
    refine ⟨_,hW.smul (ha.comp _ hl),?_⟩
    have ht : ContinuousAt (fun y : ℝ × M => coord c y.2) z :=
      (continuous_subtype_val.continuousAt.comp (c.continuousAt hx)).comp continuousAt_snd
    filter_upwards [hei,continuousAt_snd.preimage_mem_nhds (c.open_source.mem_nhds hx),
      continuousAt_snd.eventually eF,eW,ht.preimage_mem_nhds (ho.mem_nhds hu)]
      with y hy hx' he he' hm
    have el : L (chart d y) = chart c y := Prod.ext rfl he
    have ek := TangentBundle.chartCoordinates_unique (B.fiberCoordinates.isCoordinates
      i.val i.property y.2 hy) (K.isCoordinates i.val i.property y.2 hy)
    change W (chart d y) • A (L (chart d y)).2 (V (L (chart d y))) = _
    rw [el,show W (chart d y) = w y from he',R.coordinates i y.2 hy,ek,liftVector,
      dif_pos (show y.2 ∈ c.source from hx'),map_smul]
    exact congrArg (fun v => w y • v) (eA y.2 hx' hy hm _)
  · refine ⟨fun _ => 0,contDiffAt_const,?_⟩
    filter_upwards [hei,notMem_tsupport_iff_eventuallyEq.mp h] with y hy he
    rw [R.coordinates i y.2 hy,liftVector]
    split <;> simp [show w y = 0 from he]


private lemma mixGerm (f g : Functions S) (s : ℝ) (x : M) :
    ∃ H : TangentData.SmoothGerm S x, H.val = Germ.ofFun (mix f.val g.val s) := by
  have mem (u : Functions S) : Germ.ofFun u.val ∈ TangentData.smoothGermAlgebra S x :=
    Algebra.subset_adjoin ⟨u.val,u.property x,rfl⟩
  refine ⟨⟨_,?_⟩,rfl⟩
  change Germ.ofFun f.val + s • (Germ.ofFun g.val - Germ.ofFun f.val) ∈
    TangentData.smoothGermAlgebra S x
  exact add_mem (mem f) ((TangentData.smoothGermAlgebra S x).smul_mem
    (sub_mem (mem g) (mem f)) s)

theorem realization : realizationType.{u} := by
  classical
  intro n a M _ _ S hb f hf hi
  let := cTwo S
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists S
  filter_upwards [fields S hb f hf hi] with g hg
  obtain ⟨A,ha,hk,k,c,w,V,hw,eq⟩ := hg
  let Y := fun i => liftVector K (hw i).1 (w i) (V i)
  let X : ℝ → ∀ x, TangentData.TangentSpace S x := fun s x => ∑ i, Y i (s,x)
  refine ⟨A,ha,hk,X,?_,?_⟩
  · intro B R
    let := R.space.topology
    intro z d hd hz j hj
    rw [R.baseSet] at hj
    apply upgrade hb hd hz
    filter_upwards [continuousAt_snd.preimage_mem_nhds (j.val.open_source.mem_nhds hj),
      continuousAt_snd.preimage_mem_nhds (d.open_source.mem_nhds hz)] with y hy hyd
    choose G hG eG using fun i => liftSmooth K (hw i).1 (V := V i)
      (w := w i) (hw i).2.2.1 (hw i).2.2.2 R y d hd hyd j hy
    refine ⟨fun q => ∑ i, G i q,ContDiffAt.sum (fun i _ => hG i),?_⟩
    filter_upwards [eventually_all.mpr eG,
      continuousAt_snd.preimage_mem_nhds (j.val.open_source.mem_nhds hy)] with q he hq
    rw [R.coordinates j q.2 hq]
    unfold X
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (he i).trans (R.coordinates j q.2 hq _)
  · intro s hs x h
    obtain ⟨H,eH⟩ := mixGerm f g s x
    refine ⟨H,eH,?_⟩
    have ex (i : Fin k) : ∃ F, w i (s,x) ≠ 0 → IsChartExtension S h x (c i) F := by
      by_cases hn : w i (s,x) = 0
      · exact ⟨0,fun h => (h hn).elim⟩
      have hx := ((hw i).2.2.2 (s,x) (subset_tsupport _ hn)).1
      obtain ⟨F,hF⟩ := extendAt f (hw i).1 hx
      obtain ⟨G,hG⟩ := extendAt g (hw i).1 hx
      exact ⟨_,fun _ => (mixExt hF hG s).1⟩
    choose F hF using ex
    refine Eq.trans ?_ (eq s hs x F hF)
    unfold X
    rw [Submodule.coe_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hn : w i (s,x) = 0
    · unfold Y liftVector
      split <;> simp [hn]
    rw [pairing K H eH (hF i hn)]
    unfold Y liftVector
    rw [dif_pos (hF i hn).2.1,map_smul,LinearEquiv.apply_symm_apply,map_smul]
    rfl

end
end JointTopology.MorseFields
