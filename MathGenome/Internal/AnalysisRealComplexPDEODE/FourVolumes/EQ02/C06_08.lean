import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.RelativeTime
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Barrier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set Filter
open scoped Topology
set_option maxHeartbeats 1600000
noncomputable section
namespace FourVolumes.EQ02.C06_08
open MovingBox

private lemma comparison {ι : Type} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {s b L : ℝ} (hs : s ≤ b) (g d : ι → ℝ → ℝ)
    (hd : ∀ i t, t ∈ Icc s b → HasDerivWithinAt (g i) (d i t) (Icc s b) t)
    (hi : ∀ i, g i s ≤ 0)
    (hb : ∀ i t, t ∈ Icc s b → 0 < g i t → (∀ j, g j t ≤ g i t) →
      d i t ≤ L * g i t) : ∀ i, g i b ≤ 0 := by
  intro k
  by_contra! bad
  let c := -(L+1)
  let H : ℝ × ι → ℝ := fun p => Real.exp (c*p.1) * g p.2 p.1
  have cont : ContinuousOn H (Icc s b ×ˢ univ) := by
    apply continuousOn_prod_of_discrete_right.mpr
    intro i
    exact ((show ContinuousOn (fun t : ℝ => Real.exp (c*t)) (Icc s b) by fun_prop).mul
      (show ContinuousOn (g i) (Icc s b) from fun t ht =>
        (hd i t ht).continuousWithinAt)).mono (fun _ ht => ht.1)
  obtain ⟨⟨t,i⟩,⟨ht,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(b,k),right_mem_Icc.mpr hs,mem_univ _⟩ cont
  change t ∈ Icc s b at ht
  have hp : 0 < Real.exp (c*t) * g i t :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) bad)
      (hm (a := (b,k)) ⟨right_mem_Icc.mpr hs,mem_univ _⟩)
  have pos := pos_of_mul_pos_right hp (Real.exp_pos _).le
  have st := lt_of_le_of_ne ht.1 (by rintro rfl; exact (hi i).not_gt pos)
  have bound := hb i t ht pos (fun j => le_of_mul_le_mul_left
    (show Real.exp (c*t) * g j t ≤ Real.exp (c*t) * g i t from
      hm (a := (t,j)) ⟨ht,mem_univ _⟩) (Real.exp_pos _))
  have deriv := (((hasDerivWithinAt_id t (Icc s b)).const_mul c).exp.mul (hd i t ht))
  have nonneg : 0 ≤ Real.exp (c*t) * (c*1) * g i t + Real.exp (c*t) * d i t := by
    apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp deriv).mono_left
      (show 𝓝[<] t ≤ 𝓝[Icc s b \ {t}] t from nhdsWithin_le_of_mem
        (mem_of_superset (Ico_mem_nhdsLT st) fun r hr =>
          ⟨⟨hr.1,hr.2.le.trans ht.2⟩,hr.2.ne⟩)))
    filter_upwards [Ico_mem_nhdsLT st] with r hr
    rw [slope_comm, slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hm (a := (r,i))
      ⟨⟨hr.1,hr.2.le.trans ht.2⟩,mem_univ _⟩)) (sub_nonneg.mpr hr.2.le)
  dsimp [c] at nonneg
  nlinarith only [nonneg, hp, mul_le_mul_of_nonneg_left bound (Real.exp_pos (c*t)).le]

variable {n : ℕ}
variable {T B I : Set ℝ} {U : Set (ℝ × (Fin n → ℝ))} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {x v w : ℝ → (Fin n → ℝ)} {s b : ℝ}

private lemma uniform (h : Hyp T U f B v w) {K : Set (ℝ × (Fin n → ℝ))}
    (hk : IsCompact K) (hu : K ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t a z, (t,a) ∈ K → (t,z) ∈ K →
      ‖f t a - f t z‖ ≤ L * ‖a-z‖ := by
  obtain ⟨r,D,_,eq,_,_,op,res,_,hc,hl⟩ := RelativeTime.freeze h.1.1 h.1.2.1 h.1.2.2
  have sub : U ⊆ D := res ▸ (show TimeRestriction T D ⊆ D from fun _ p => p.1)
  obtain ⟨L,hL,bd⟩ := C01_05.compactBound (P := Unit) (E := (Fin n → ℝ)) {p : (ℝ × (Fin n → ℝ)) × Unit | p.1 ∈ D}
    (fun t z _ => f (r t) z) (op.preimage continuous_fst)
    (hc.comp continuousOn_fst (fun _ hp => hp)) (hl h.2.1)
    (K ×ˢ univ) (fun _ hp => sub (hu hp.1)) (hk.prod isCompact_univ)
  refine ⟨L,hL,fun t a z ha hz => ?_⟩
  have e : r t = t := eq (h.1.2.1.1 (hu ha)).1
  simpa only [e] using bd t a z () ⟨ha,trivial⟩ ⟨hz,trivial⟩

private lemma tube (h : Hyp T U f B v w) (inc : Icc s b ⊆ B) :
    ∃ K : Set (ℝ × (Fin n → ℝ)), IsCompact K ∧ K ⊆ U ∧
      ∀ t ∈ Icc s b, ∀ z ∈ Icc (v t) (w t), (t,z) ∈ K := by
  obtain ⟨_,_,_,hv,hw,face⟩ := h
  have cv := hv.continuousOn.mono inc
  have cw := hw.continuousOn.mono inc
  obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn cv
  obtain ⟨d,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn cw
  let S := Icc s b ×ˢ Metric.closedBall (0 : (Fin n → ℝ)) (max a d)
  let F : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p => (p.1, v p.1 ⊔ (p.2 ⊓ w p.1))
  have ct : ContinuousOn F S := by
    have m : MapsTo Prod.fst S (Icc s b) := fun _ p => p.1
    exact continuousOn_fst.prodMk ((cv.comp continuousOn_fst m).sup
      (continuousOn_snd.inf (cw.comp continuousOn_fst m)))
  refine ⟨F '' S,(isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn ct,?_,?_⟩
  · rintro _ ⟨⟨t,z⟩,hp,rfl⟩
    obtain ⟨le,mem⟩ := face t (inc hp.1)
    exact (mem _ ⟨le_sup_left,sup_le le inf_le_right⟩).1
  intro t ht z hz
  refine ⟨(t,z),⟨ht,?_⟩,?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans
      ((ha t ht).trans (le_max_left a d)))).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have l := (norm_le_pi_norm (v t) i).trans ((ha t ht).trans (le_max_left a d))
    have u := (norm_le_pi_norm (w t) i).trans ((hd t ht).trans (le_max_right a d))
    rw [Real.norm_eq_abs,abs_le] at l u
    exact ⟨l.1.trans (hz.1 i),(hz.2 i).trans u.2⟩
  · simp only [F, inf_eq_left.mpr hz.2, sup_eq_right.mpr hz.1]

private lemma invariant (h : Hyp T U f B v w) (hx : ClassicalSolution U f I x)
    (si : s ∈ I) (sb : s ∈ B) (init : x s ∈ Icc (v s) (w s))
    (b : ℝ) (bi : b ∈ I) (bb : b ∈ B) (le : s ≤ b) : x b ∈ Icc (v b) (w b) := by
  have ii := hx.1.1.out si bi
  have ib := h.2.2.1.out sb bb
  obtain ⟨K,hk,ku,km⟩ := tube h ib
  let X : ℝ → ℝ × (Fin n → ℝ) := fun t => (t,x t)
  have kx : IsCompact (X '' Icc s b) := isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk (hx.2.2.1.mono ii))
  have xu : X '' Icc s b ⊆ U := image_subset_iff.mpr (fun t ht => hx.2.1 t (ii ht))
  obtain ⟨L,hL,lip⟩ := uniform h (kx.union hk) (union_subset xu ku)
  obtain ⟨_,_,_,hv,hw,face⟩ := h
  let g : Fin n × Bool → ℝ → ℝ := fun (i,a) t =>
    if a then x t i - w t i else v t i - x t i
  let d : Fin n × Bool → ℝ → ℝ := fun (i,a) t =>
    if a then f t (x t) i - derivWithin w B t i else derivWithin v B t i - f t (x t) i
  have hd : ∀ j t, t ∈ Icc s b → HasDerivWithinAt (g j) (d j t) (Icc s b) t := by
    rintro ⟨i,a⟩ t ht
    have dx := hasDerivWithinAt_pi.mp ((hx.2.2.2.2 t (ii ht)).mono ii) i
    cases a
    · exact (hasDerivWithinAt_pi.mp ((hv t (ib ht)).hasDerivWithinAt.mono ib) i).sub dx
    · exact dx.sub (hasDerivWithinAt_pi.mp ((hw t (ib ht)).hasDerivWithinAt.mono ib) i)
  have start : ∀ j, g j s ≤ 0 := by
    rintro ⟨i,_|_⟩
    · exact sub_nonpos.mpr (init.1 i)
    · exact sub_nonpos.mpr (init.2 i)
  suffices fin : ∀ j, g j b ≤ 0 from
    ⟨fun i => sub_nonpos.mp (fin (i,false)),fun i => sub_nonpos.mp (fin (i,true))⟩
  apply comparison (L := L) le g d hd start
  rintro ⟨i,a⟩ t ht pos mx
  let z : (Fin n → ℝ) := v t ⊔ (x t ⊓ w t)
  obtain ⟨vw,ff⟩ := face t (ib ht)
  have hz : z ∈ Icc (v t) (w t) := ⟨le_sup_left,sup_le vw inf_le_right⟩
  have dist : ‖x t - z‖ ≤ g (i,a) t := by
    apply (pi_norm_le_iff_of_nonneg pos.le).mpr
    intro j
    have lo : v t j - x t j ≤ g (i,a) t := mx (j,false)
    have up : x t j - w t j ≤ g (i,a) t := mx (j,true)
    rw [Real.norm_eq_abs,abs_le]
    change -g (i,a) t ≤ x t j - max (v t j) (min (x t j) (w t j)) ∧
      x t j - max (v t j) (min (x t j) (w t j)) ≤ g (i,a) t
    constructor
    · rw [le_sub_comm]
      exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    · rw [sub_le_comm]
      exact le_max_of_le_right (le_min (by linarith) (by linarith))
  have bd := (norm_le_pi_norm (f t (x t) - f t z) i).trans
    ((lip t _ _ (.inl (mem_image_of_mem X ht)) (.inr (km t ht z hz))).trans
      (mul_le_mul_of_nonneg_left dist hL))
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at bd
  cases a
  · change 0 < v t i - x t i at pos
    have eq : z i = v t i := max_eq_left ((min_le_left _ _).trans (sub_pos.mp pos).le)
    have lo := ((ff z hz).2 i).1 eq
    change derivWithin v B t i - f t (x t) i ≤ L * g (i,false) t
    linarith only [lo,bd.1]
  · change 0 < x t i - w t i at pos
    have eq : z i = w t i := by
      change max _ (min (x t i) (w t i)) = _
      rw [min_eq_right (sub_pos.mp pos).le,max_eq_right (vw i)]
    exact (sub_le_sub_left (((ff z hz).2 i).2 eq) _).trans bd.2

theorem movingBoxes : MovingBox.movingBoxes := by
  intro n T U f B v w I x s h hx si sb init
  refine ⟨invariant h hx si sb init,?_⟩
  obtain ⟨ht,ho,hf⟩ := h.1
  obtain ⟨J,y,mj,ext,op⟩ := RelativeTime.maximalExtension ht ho hf hx
  have sj := ext.1 si
  have start : y s ∈ Icc (v s) (w s) := by rw [ext.2 si]; exact init
  have inv := invariant h mj.1 sj sb start
  refine ⟨J,y,mj,ext,?_⟩
  intro b bb le
  suffices bj : b ∈ J from ⟨bj,inv b bj bb le⟩
  by_contra miss
  have inc := h.2.2.1.out sb bb
  have bt : Icc s b ⊆ T := by
    intro t tt
    obtain ⟨vw,ff⟩ := h.2.2.2.2.2 t (inc tt)
    exact (ho.1 (ff (v t) ⟨le_rfl,vw⟩).1).1
  have ub : b ∈ upperBounds J := by
    intro r hr
    exact le_of_not_gt fun br => miss (mj.1.1.1.out sj hr ⟨le,br.le⟩)
  let c := sSup J
  have lub : IsLUB J c := isLUB_csSup ⟨s,sj⟩ ⟨b,ub⟩
  have sc := lub.1 sj
  have cb := lub.2 ub
  have out : c ∉ J := by
    intro cj
    have lt := lt_of_le_of_ne cb (fun e => miss (e ▸ cj))
    have near : T ∈ 𝓝[>] c := mem_of_superset (Ioc_mem_nhdsGT lt)
      fun r hr => bt ⟨sc.trans hr.1.le,hr.2⟩
    have nj : J ∈ 𝓝[>] c := nhdsWithin_le_of_mem near (op c cj)
    obtain ⟨r,rj,cr⟩ := ((eventually_mem_set.mpr nj).and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact (lub.1 rj).not_gt cr
  have sl := lt_of_le_of_ne sc (fun e => out (e ▸ sj))
  obtain ⟨K,hk,ku,km⟩ := tube h inc
  have ev : ∀ᶠ t in 𝓝[<] c, (t,y t) ∈ K := by
    filter_upwards [Ico_mem_nhdsLT sl] with r hr
    obtain ⟨u,uj,ru,_⟩ := lub.exists_between hr.2
    have rj : r ∈ J := mj.1.1.1.out sj uj ⟨hr.1,ru.le⟩
    have rb : r ∈ Icc s b := ⟨hr.1,hr.2.le.trans cb⟩
    exact km r rb _ (inv r rj (inc rb) hr.1)
  obtain ⟨D,z,hz,ez,cd,_⟩ := RelativeTime.continueRight ht ho hf mj.1 lub
    (bt ⟨sc,cb⟩) hk ku ev.frequently
  exact out (mj.2 D z hz ez cd)

theorem squareExample : MovingBox.squareExample := by
  unfold MovingBox.squareExample
  dsimp only
  refine ⟨⟨⟨ordConnected_univ,⟨0,trivial,1,trivial,zero_ne_one⟩⟩,
    ⟨fun _ _ => ⟨trivial,trivial⟩,fun _ _ => univ_mem⟩,by unfold Function.uncurry; fun_prop⟩,?_,?_⟩
  · intro p _
    have smooth : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => (-z.2 * (1-z.2), (0 : ℝ))) p.1.2 := by fun_prop
    obtain ⟨L,A,hA,lip⟩ := smooth.exists_lipschitzOnWith
    refine ⟨trivial,univ,univ_mem,A,hA,univ,univ_mem,Subset.rfl,fun _ _ => trivial,
      L,L.coe_nonneg,?_⟩
    intro _ _ a ha b hb _ _
    simpa only [dist_eq_norm] using lip.dist_le_mul a ha b hb
  refine ⟨by intro t; norm_num [Prod.ext_iff],⟨?_,by norm_num [BasedAt]⟩,by norm_num [Prod.le_def],?_⟩
  · refine ⟨⟨ordConnected_univ,⟨0,trivial,1,trivial,zero_ne_one⟩⟩,fun _ _ => trivial,by fun_prop,by fun_prop,?_⟩
    intro t _
    have hd := (((hasDerivAt_id' t).neg.div_const 4).prodMk (hasDerivAt_const t (1/2 : ℝ)))
    convert hd.hasDerivWithinAt using 1
    norm_num
  · intro t ht hm
    have e : (0 : ℝ) ≤ -t/4 := hm.1.1
    linarith

end FourVolumes.EQ02.C06_08
