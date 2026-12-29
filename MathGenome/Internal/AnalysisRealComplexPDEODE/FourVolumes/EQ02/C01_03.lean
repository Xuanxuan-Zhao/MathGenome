import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_03
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.Separation
variable {I : Set ℝ} {a b x : ℝ → ℝ} {s t : ℝ}

private lemma componentInterval (ho : IsOpen I) (hs : s ∈ I) :
    SolutionInterval (connectedComponentIn I s) := by
  have hm := mem_connectedComponentIn hs
  obtain ⟨t, ht, hne⟩ := (show ∃ t ∈ connectedComponentIn I s, t ≠ s from by
    exact ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds
      (ho.connectedComponentIn.mem_nhds hm) : connectedComponentIn I s ∈ 𝓝[≠] s)).and
        self_mem_nhdsWithin).exists)
  exact ⟨isPreconnected_connectedComponentIn.ordConnected, t, ht, s, hm, hne⟩

private lemma scalar {f : ℝ → ℝ → ℝ} (hi : SolutionInterval I)
    (hd : ∀ t ∈ I, HasDerivWithinAt x (f t (x t)) I t)
    (hc : ContinuousOn (fun t => f t (x t)) I) : Sol I f x :=
  ⟨hi, fun _ _ => trivial, fun t ht => (hd t ht).continuousWithinAt, hc, hd⟩

private lemma integrate (hi : SolutionInterval I) (hs : s ∈ I) (ha : ContinuousOn a I)
    (hd : ∀ t ∈ I, HasDerivWithinAt x (a t) I t) (ht : t ∈ I) :
    x t = x s + prim a s t :=
  ((scalar (f := fun r _ => a r) hi hd ha).rebase hs).2.2.2.2.2 t ht

private lemma primStrict (ho : IsOpen I) (hi : OrdConnected I) (ha : ContinuousOn a I)
    (hs : s ∈ I) (ht : t ∈ I) : HasStrictDerivAt (prim a s) (a t) t :=
  integral_hasStrictDerivAt_right (ha.mono (hi.uIcc_subset hs ht)).intervalIntegrable
    (ha.stronglyMeasurableAtFilter ho t ht) (ha.continuousAt (ho.mem_nhds ht))

theorem branches : Types.branches := by
  intro T U a b s ξ ot ct _ou _cu ha hb hs hξ hn B H J x
  have sub : B ⊆ {u ∈ U | b u ≠ 0} := connectedComponentIn_subset _ _
  have hB : ξ ∈ B := mem_connectedComponentIn (show ξ ∈ {u ∈ U | b u ≠ 0} from ⟨hξ, hn⟩)
  have ob : IsOpen B := (hb.isOpen_inter_preimage _ou (isClosed_singleton (x := (0:ℝ))).isOpen_compl).connectedComponentIn
  have cb : OrdConnected B := isPreconnected_connectedComponentIn.ordConnected
  have bc := hb.mono (show B ⊆ U from fun _ h => (sub h).1)
  have dh : ∀ u ∈ B, HasStrictDerivAt H (b u)⁻¹ u :=
    fun _ hu => primStrict ob cb (bc.inv₀ fun _ h => (sub h).2) hB hu
  have ne : ∀ u ∈ B, (b u)⁻¹ ≠ 0 := fun _ hu => inv_ne_zero (sub hu).2
  have sep : ∀ u ∈ B, ∀ v ∈ B, u < v → H u ≠ H v := by
    intro u hu v hv huv e
    have h := cb.out hu hv
    obtain ⟨w, hw, he⟩ := exists_hasDerivAt_eq_zero (f' := fun r => (b r)⁻¹) huv
      (fun r hr => (dh r (h hr)).hasDerivAt.continuousAt.continuousWithinAt) e
      (fun r hr => (dh r (h (Ioo_subset_Icc_self hr))).hasDerivAt)
    exact ne w (h (Ioo_subset_Icc_self hw)) he
  have inj : InjOn H B := by
    intro u hu v hv e
    exact le_antisymm (le_of_not_gt fun h => sep v hv u hu h e.symm)
      (le_of_not_gt fun h => sep u hu v hv h e)
  have oH : IsOpen (H '' B) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨u,hu,rfl⟩
    rw [← (dh u hu).map_nhds_eq (ne u hu)]
    exact image_mem_map (ob.mem_nhds hu)
  have da : ∀ t ∈ T, HasDerivAt (prim a s) (a t) t :=
    fun _ ht => (primStrict ot ct ha hs ht).hasDerivAt
  have ca : ContinuousOn (prim a s) T := fun t ht => (da t ht).continuousAt.continuousWithinAt
  have oj := ca.isOpen_inter_preimage ot oH
  have base : H ξ = prim a s s := by simp [H, prim]
  have js : s ∈ T ∩ prim a s ⁻¹' (H '' B) := ⟨hs, ξ, hB, base⟩
  have sj : J ⊆ T ∩ prim a s ⁻¹' (H '' B) := connectedComponentIn_subset _ _
  have mx : MapsTo x J B := by
    intro t ht
    obtain ⟨u,hu,e⟩ := (sj ht).2
    unfold x
    rw [← e, inj.leftInvOn_invFunOn hu]
    exact hu
  have dx : ∀ t ∈ J, HasDerivAt x (a t * b (x t)) t := by
    intro t ht
    have hu := mx ht
    have di := (dh _ hu).to_local_left_inverse (ne _ hu)
      (g := Function.invFunOn H B) (by
        filter_upwards [ob.mem_nhds hu] with r hr using inj.leftInvOn_invFunOn hr)
    have eq : H (x t) = prim a s t := Function.invFunOn_eq (sj ht).2
    rw [eq, inv_inv] at di
    rw [mul_comm]
    exact di.hasDerivAt.comp t (da t (sj ht).1)
  have cx : ContinuousOn x J := fun t ht => (dx t ht).continuousAt.continuousWithinAt
  refine ⟨inj, oj.connectedComponentIn, ⟨⟨componentInterval oj js,
    fun t ht => ⟨(sj ht).1, mx ht⟩, cx,
    (ha.mono (fun _ h => (sj h).1)).mul (bc.comp cx mx),
    fun t ht => (dx t ht).hasDerivWithinAt⟩, mem_connectedComponentIn js, ?_⟩, ?_⟩
  · unfold x
    rw [← base, inj.leftInvOn_invFunOn hB]
  rintro I y ⟨⟨hi,hg,_,_,dy⟩,si,ey⟩
  have eq : ∀ t ∈ I, H (y t) = prim a s t := by
    intro t ht
    have d : ∀ r ∈ I, HasDerivWithinAt (H ∘ y) (a r) I r := by
      intro r hr
      have h := (hg r hr).2
      convert (dh _ h).hasDerivAt.comp_hasDerivWithinAt r (dy r hr) using 1
      have nz : b (y r) ≠ 0 := (sub h).2
      change a r = (b (y r))⁻¹ * (a r * b (y r))
      field_simp
    simpa [Function.comp_apply, ey, H, prim] using
      integrate hi si (ha.mono (fun r hr => (hg r hr).1)) d ht
  refine ⟨hi.1.isPreconnected.subset_connectedComponentIn si
    (fun t ht => ⟨(hg t ht).1, y t, (hg t ht).2, eq t ht⟩), ?_⟩
  intro t ht
  unfold x
  rw [← eq t ht, inj.leftInvOn_invFunOn (hg t ht).2]

theorem equilibrium : Types.equilibrium := by
  intro T U I a b q hi sub hq hz
  refine ⟨hi, fun t ht => ⟨sub ht,hq⟩, continuousOn_const, ?_, ?_⟩
  · simp only [hz, mul_zero]
    exact continuousOn_const
  · intro t ht
    simp only [hz, mul_zero]
    exact hasDerivWithinAt_const _ _ _

theorem continueConstant : Types.continueConstant := by
  intro T U I J a b x p q hx hp ex hz hj sub hjp
  have hq : q ∈ U := ex ▸ (show x p ∈ U from (hx.2.1 p hp.1).2)
  have mid : ClassicalSolution (T ×ˢ U) (fun t u => a t * b u) J (fun _ => q) :=
    equilibrium hj sub hq hz
  apply hx.glue mid ⟨p,hp.1,hjp.1⟩
  intro t ht
  rw [le_antisymm (hp.2 ht.1) (hjp.2 ht.2)]
  exact ex

theorem attach : Types.attach := by
  intro T U I J a b x y p r q ct hz hpr hx hy hp hr ex ey
  have gp := hx.2.1 p hp.1
  have gr := hy.2.1 r hr.1
  have h : ∃ w, ClassicalSolution (T ×ˢ U) (fun t u => a t * b u) (I ∪ Icc p r) w ∧
      EqOn w x I ∧ EqOn w (fun _ => q) (Icc p r) := by
    rcases hpr.eq_or_lt with e|lt
    · subst r
      rw [Icc_self, union_eq_self_of_subset_right (singleton_subset_iff.mpr hp.1)]
      exact ⟨x,hx,fun _ _ => rfl, by simpa [EqOn] using ex⟩
    exact continueConstant hx hp ex hz
      ⟨ordConnected_Icc, p,left_mem_Icc.mpr hpr,r,right_mem_Icc.mpr hpr,lt.ne⟩
      (ct.out gp.1 gr.1) ⟨left_mem_Icc.mpr hpr,fun _ h => h.1⟩
  obtain ⟨w,hw,ew,cw⟩ := h
  have eq : EqOn w y ((I ∪ Icc p r) ∩ J) := by
    intro t ht
    have le : t ≤ r := ht.1.elim (fun h => (hp.2 h).trans hpr) fun h => h.2
    rw [le_antisymm le (hr.2 ht.2), cw (right_mem_Icc.mpr hpr), ey]
  obtain ⟨z,hz',ez,ez'⟩ := hw.glue hy ⟨r,Or.inr (right_mem_Icc.mpr hpr),hr.1⟩ eq
  exact ⟨z,hz', (ez.mono subset_union_left).trans ew, (ez.mono subset_union_right).trans cw, ez'⟩

theorem closeArc : Types.closeArc := by
  intro T U I a b x p q ha hb hp hq _hz hx cl lim
  by_cases h : p ∈ I
  · rw [insert_eq_of_mem h]
    have : (𝓝[I] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
    exact ⟨x,hx,fun _ _ => rfl, tendsto_nhds_unique (hx.2.2.1 p h) lim⟩
  let y := fun r => if r = p then q else x r
  have yp : y p = q := by simp [y]
  have eq : EqOn y x I := fun r hr => ite_eq_right (show r ≠ p from by rintro rfl; contradiction)
  obtain ⟨hi,hg,hc,_,hd⟩ := hx
  have hj : SolutionInterval (insert p I) :=
    ⟨(hi.1.isPreconnected.subset_closure (subset_insert p I)
      (insert_subset cl subset_closure)).ordConnected, hi.2.mono (subset_insert p I)⟩
  have gy : GraphIn (T ×ˢ U) (insert p I) y := by
    rintro t (rfl|ht)
    · rw [yp]
      exact ⟨hp,hq⟩
    rw [eq ht]
    exact hg t ht
  have cy : ContinuousOn y (insert p I) := by
    intro t ht
    rw [continuousWithinAt_insert]
    rcases ht with rfl|ht
    · unfold ContinuousWithinAt
      rw [yp]
      exact lim.congr' (eventually_mem_nhdsWithin.mono fun _ hm => (eq hm).symm)
    exact (hc.congr eq) t ht
  have cv : ContinuousOn (fun t => a t * b (y t)) (insert p I) :=
    (ha.mono (fun t ht => (gy t ht).1)).mul (hb.comp cy (fun t ht => (gy t ht).2))
  have hm := mem_insert p I
  refine ⟨y, ((ivp_iff_integral_along (f := fun t u => a t * b u) (ξ := y p)
    hj hm gy cy cv).mpr ?_).1, eq, yp⟩
  intro t ht
  have sub := hj.1.uIcc_subset hm ht
  suffices (∫ r in p..t, a r * b (y r)) = y t - y p by rw [this, add_sub_cancel]
  apply integral_eq_sub_of_hasDeriv_right (cy.mono sub) _ (cv.mono sub).intervalIntegrable
  intro r hr
  have hn : r ≠ p := fun e => left_notMem_uIoo (e ▸ hr : p ∈ uIoo p t)
  have hrI := (sub (Ioo_subset_Icc_self hr)).resolve_left hn
  have m : I ∈ 𝓝 r := by
    filter_upwards [mem_of_superset (Icc_mem_nhds hr.1 hr.2) sub,
      isOpen_ne.mem_nhds hn] with u hu hne using hu.resolve_left hne
  rw [eq hrI]
  exact (((hd r hrI).congr (fun _ hu => eq hu) (eq hrI)).hasDerivAt m).hasDerivWithinAt

private lemma primWithin (hi : OrdConnected I) (ha : ContinuousOn a I)
    (hs : s ∈ I) (ht : t ∈ I) : HasDerivWithinAt (prim a s) (a t) I t := by
  let : TendstoIxxClass Ioc (𝓟 I) (𝓟 I) :=
    tendstoIxxClass_principal.mpr fun _ hu _ hv => Ioc_subset_Icc_self.trans (hi.out hu hv)
  let : IsMeasurablyGenerated (𝓟 I) := principal_isMeasurablyGenerated_iff.mpr hi.measurableSet
  let : IsMeasurablyGenerated (𝓝[I] t) := by unfold nhdsWithin; infer_instance
  let : FTCFilter t (𝓝[I] t) (𝓝[I] t) :=
    { pure_le := pure_le_nhdsWithin ht, le_nhds := inf_le_left }
  exact integral_hasDerivWithinAt_right (s := I) (t := I)
    (ha.mono (hi.uIcc_subset hs ht)).intervalIntegrable
    (ha.stronglyMeasurableAtFilter_nhdsWithin hi.measurableSet t) (ha t ht)

theorem factor : Types.factor := by
  intro I A B z s ha hb hs hz m
  have dm : ∀ t ∈ I, HasDerivWithinAt m (m t * -A t) I t :=
    fun _ ht => (primWithin hz.1.1 ha hs ht).neg.exp
  have cm : ContinuousOn m I := fun t ht => (dm t ht).continuousWithinAt
  have d : ∀ t ∈ I, HasDerivWithinAt (fun r => m r * z r) (m t * B t) I t := by
    intro t ht
    convert (dm t ht).mul (hz.2.2.2.2 t ht) using 1
    ring
  intro t ht
  refine ⟨d t ht, (eq_div_iff (Real.exp_ne_zero _)).mpr ?_⟩
  rw [mul_comm]
  simpa [m,prim] using integrate hz.1 hs (cm.mul hb) d ht

private lemma vanish (hi : SolutionInterval I) (ha : ContinuousOn a I)
    (hd : ∀ t ∈ I, HasDerivWithinAt x (a t * x t) I t)
    (hs : s ∈ I) (hx : x s = 0) : ∀ t ∈ I, x t = 0 := by
  have cx : ContinuousOn x I := fun t ht => (hd t ht).continuousWithinAt
  have hz : Sol I (fun t u => a t * u + 0) x := by
    simp only [add_zero]
    exact scalar hi hd (ha.mul cx)
  intro t ht
  simpa [hx,prim] using (factor ha continuousOn_const hs hz t ht).2

private lemma whole : SolutionInterval (univ : Set ℝ) :=
  ⟨ordConnected_univ,0,trivial,1,trivial,zero_ne_one⟩

private lemma expRate (r s t : ℝ) :
    HasDerivAt (fun u => Real.exp (r * (u - s))) (Real.exp (r * (t - s)) * r) t := by
  simpa using (((hasDerivAt_id' t).sub_const s).const_mul r).exp

theorem exponential : Types.exponential := by
  intro r s ξ f x
  have dx : ∀ t, HasDerivAt x (r * x t) t := by
    intro t
    convert (expRate r s t).const_mul ξ using 1
    unfold x
    ring
  have cx : ContinuousOn x univ := fun t _ => (dx t).continuousAt.continuousWithinAt
  have xs : x s = ξ := by simp [x]
  refine ⟨⟨scalar whole (fun t _ => (dx t).hasDerivWithinAt)
    (continuousOn_const.mul cx), trivial,xs⟩, ?_⟩
  rintro I y ⟨hy,hs,ey⟩
  have d : ∀ t ∈ I, HasDerivWithinAt (fun u => y u - x u) (r * (y t - x t)) I t := by
    intro t ht
    rw [mul_sub]
    exact (hy.2.2.2.2 t ht).sub (dx t).hasDerivWithinAt
  intro t ht
  exact sub_eq_zero.mp (vanish hy.1 (continuousOn_const (c := r)) d hs
    (sub_eq_zero.mpr (ey.trans xs.symm)) t ht)

theorem logistic : Types.logistic := by
  intro r K _hr hk s ξ f D J x
  have kn := hk.ne'
  have ds : D s = K := by simp [D]
  have hs : s ∈ {t | D t ≠ 0} := by change D s ≠ 0; rw [ds]; exact kn
  have dd : ∀ t, HasDerivAt D (-r * (D t - ξ)) t := by
    intro t
    convert ((expRate (-r) s t).const_mul (K - ξ)).const_add ξ using 1
    unfold D
    ring
  have cd : Continuous D := continuous_iff_continuousAt.mpr fun t => (dd t).continuousAt
  have ho : IsOpen {t | D t ≠ 0} := isOpen_ne_fun cd continuous_const
  have nz : ∀ t ∈ J, D t ≠ 0 := fun _ ht => connectedComponentIn_subset _ _ ht
  have dx : ∀ t ∈ J, HasDerivWithinAt x (f t (x t)) J t := by
    intro t ht
    convert ((hasDerivAt_const t (K * ξ)).div (dd t) (nz t ht)).hasDerivWithinAt using 1
    unfold f x
    have := nz t ht
    field_simp
    ring
  have cx : ContinuousOn x J := fun t ht => (dx t ht).continuousWithinAt
  have fixed : ∀ q : ℝ, r * q * (1 - q / K) = 0 → Sol univ f (fun _ => q) := by
    intro q e
    refine scalar whole (fun t _ => ?_) continuousOn_const
    unfold f
    rw [e]
    exact hasDerivWithinAt_const _ _ _
  refine ⟨fixed 0 (by simp), fixed K (by simp [div_self kn]),
    ⟨scalar (componentInterval ho hs) dx ((continuousOn_const.mul cx).mul
      (continuousOn_const.sub (cx.div_const K))), mem_connectedComponentIn hs, ?_⟩, ?_⟩
  · unfold x
    rw [ds]
    field_simp
  rintro I y ⟨hy,si,ey⟩
  let w := fun t => y t * D t - K * ξ
  let A := fun t => -r * y t / K
  have ca : ContinuousOn A I := (continuousOn_const.mul hy.2.2.1).div_const _
  have dw : ∀ t ∈ I, HasDerivWithinAt w (A t * w t) I t := by
    intro t ht
    convert (((hy.2.2.2.2 t ht).mul (dd t).hasDerivWithinAt).sub_const (K * ξ)) using 1
    unfold w A f
    field_simp
    ring
  have ws : w s = 0 := by simp [w,ey,ds,mul_comm]
  have eq : ∀ t ∈ I, y t * D t = K * ξ :=
    fun t ht => sub_eq_zero.mp (vanish hy.1 ca dw si ws t ht)
  have ni : ∀ t ∈ I, D t ≠ 0 := by
    intro t ht h
    have e := eq t ht
    rw [h,mul_zero] at e
    have z := (mul_eq_zero.mp e.symm).resolve_left kn
    simp [D,z,kn,Real.exp_ne_zero] at h
  exact ⟨hy.1.1.isPreconnected.subset_connectedComponentIn si ni,
    fun t ht => (eq_div_iff (ni t ht)).mpr (eq t ht)⟩

theorem riccati : Types.riccati := by
  intro I a b c u ha hb hc F G hu
  have cu := hu.2.2.1
  have cg : ContinuousOn (fun t => -(b t + 2 * c t * u t)) I :=
    (hb.add ((continuousOn_const.mul hc).mul cu)).neg
  constructor
  · intro x hx
    let A := fun t => b t + c t * (x t + u t)
    have ca : ContinuousOn A I := hb.add (hc.mul (hx.2.2.1.add cu))
    have dw : ∀ t ∈ I, HasDerivWithinAt (fun r => x r - u r)
        (A t * (x t - u t)) I t := by
      intro t ht
      convert (hx.2.2.2.2 t ht).sub (hu.2.2.2.2 t ht) using 1
      unfold F A
      ring
    by_cases h : ∃ s ∈ I, x s = u s
    · obtain ⟨s,hs,e⟩ := h
      exact Or.inl fun t ht => sub_eq_zero.mp (vanish hx.1 ca dw hs (sub_eq_zero.mpr e) t ht)
    have hn : ∀ t ∈ I, x t ≠ u t := fun t ht he => h ⟨t,ht,he⟩
    refine Or.inr ⟨hn, ?_, fun t _ => by simp⟩
    simp only [one_div]
    have nv : ∀ t ∈ I, x t - u t ≠ 0 := fun t ht => sub_ne_zero.mpr (hn t ht)
    refine scalar hx.1 ?_ ((cg.mul ((hx.2.2.1.sub cu).inv₀ nv)).sub hc)
    intro t ht
    convert (dw t ht).inv (nv t ht) using 1
    unfold G A
    have := nv t ht
    field_simp
    ring
  intro v hv hn x
  have cx : ContinuousOn x I := by
    simp only [x,one_div]
    exact cu.add (hv.2.2.1.inv₀ hn)
  refine ⟨scalar hv.1 ?_ ((ha.add (hb.mul cx)).add (hc.mul (cx.pow 2))), ?_⟩
  · intro t ht
    simp only [x,one_div]
    convert (hu.2.2.2.2 t ht).add ((hv.2.2.2.2 t ht).inv (hn t ht)) using 1
    unfold F G
    have := hn t ht
    field_simp
    ring
  intro t ht
  simp [x,one_div,hn t ht]

private lemma powerInverse {u p : ℝ} (hu : 0 < u) (hp : p ≠ 0) :
    (u ^ p) ^ p⁻¹ = u := by
  rw [← Real.rpow_mul hu.le, mul_inv_cancel₀ hp, Real.rpow_one]

private lemma powerRatio {u : ℝ} (hu : 0 < u) (γ : ℝ) :
    u ^ γ = u / u ^ (1 - γ) := by
  rw [Real.rpow_sub hu, Real.rpow_one, div_div_eq_mul_div]
  field_simp

theorem bernoulli : Types.bernoulli := by
  intro I a b γ ha hb hg F G
  have hp : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  constructor
  · intro x hx pos z
    have cz : ContinuousOn z I := hx.2.2.1.rpow_const fun t ht => Or.inl (pos t ht).ne'
    refine ⟨scalar hx.1 ?_ (continuousOn_const.mul ((ha.mul cz).add hb)),
      fun t ht => ⟨Real.rpow_pos_of_pos (pos t ht) _, powerInverse (pos t ht) hp⟩⟩
    intro t ht
    have h := pos t ht
    have nz := h.ne'
    have np := (Real.rpow_pos_of_pos h (1 - γ)).ne'
    convert (hx.2.2.2.2 t ht).rpow_const (p := 1 - γ) (Or.inl nz) using 1
    unfold F G z
    rw [Real.rpow_sub h (1 - γ) 1, Real.rpow_one, powerRatio h γ]
    field_simp
  intro z hz pos x
  have cx : ContinuousOn x I := hz.2.2.1.rpow_const fun t ht => Or.inl (pos t ht).ne'
  have px : ∀ t ∈ I, 0 < x t := fun t ht => Real.rpow_pos_of_pos (pos t ht) _
  have rev : ∀ t ∈ I, x t ^ (1 - γ) = z t := by
    intro t ht
    simpa [x] using powerInverse (pos t ht) (inv_ne_zero hp)
  refine ⟨scalar hz.1 ?_ ((ha.mul cx).add (hb.mul
    (cx.rpow_const fun t ht => Or.inl (px t ht).ne'))), fun t ht => ⟨px t ht,rev t ht⟩⟩
  intro t ht
  have h := pos t ht
  have nz := h.ne'
  convert (hz.2.2.2.2 t ht).rpow_const (p := (1 - γ)⁻¹) (Or.inl nz) using 1
  unfold F G
  rw [powerRatio (px t ht) γ, rev t ht, Real.rpow_sub h _ 1, Real.rpow_one]
  unfold x
  field_simp

end FourVolumes.EQ02.Separation
