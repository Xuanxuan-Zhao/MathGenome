import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACPrimitive
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_02
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact

open Set MeasureTheory Filter
open scoped Topology
namespace FourVolumes.EQ02.D02_05
open ACPrimitive ACVector
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma norm_bound {v : ℝ → E} {g : ℝ → ℝ} {J : Set ℝ} {a b : ℝ}
    (sub : uIcc a b ⊆ J) (ig : IntegrableOn g J)
    (h : ∀ᵐ z ∂volume.restrict J, ‖v z‖ ≤ g z) :
    ‖∫ z in a..b, v z‖ ≤ ∫ z in J, g z := by
  have ss := uIoc_subset_uIcc.trans sub
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  by_cases iv : IntegrableOn (fun z => ‖v z‖) (uIoc a b)
  · exact (integral_mono_ae iv (ig.mono_set ss)
      (ae_restrict_of_ae_restrict_of_subset ss h)).trans
      (setIntegral_mono_set ig (h.mono fun z hz => (norm_nonneg _).trans hz)
        (Eventually.of_forall ss))
  · rw [integral_undef iv]
    exact integral_nonneg_of_ae (h.mono fun z hz => (norm_nonneg _).trans hz)

private lemma ordered {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ z in uIcc a b, g z) = ∫ z in a..b, g z := by
  rw [uIcc_of_le hab, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

theorem paired : Spec.paired.{u} := by
  intro E _ _ _ s t x y v w l c px py il nl ic h
  let d := fun z => ‖x z - y z‖
  have cd : ContinuousOn d (uIcc s t) :=
    ((continuous_of_local_ac ordConnected_uIcc (primitive_local px Subset.rfl).2).sub
      (continuous_of_local_ac ordConnected_uIcc (primitive_local py Subset.rfl).2)).norm
  have ig : IntegrableOn (fun z => l z * d z + c z) (uIcc s t) :=
    (intervalIntegrable_iff').mp (((intervalIntegrable_iff').mpr il |>.mul_continuousOn cd).add
      ((intervalIntegrable_iff').mpr ic))
  have hd (r : ℝ) (hr : r ∈ uIcc s t) :
      d r ≤ d s + ∫ z in uIcc s r, l z * d z + c z := by
    have sub := ordConnected_uIcc.uIcc_subset (left_mem_uIcc (a := s) (b := t)) hr
    obtain ⟨iv, ex⟩ := px s left_mem_uIcc r hr
    obtain ⟨iw, ey⟩ := py s left_mem_uIcc r hr
    have hb := norm_bound (v := fun z => v z - w z) (a := s) (b := r) Subset.rfl (ig.mono_set sub)
      (ae_restrict_of_ae_restrict_of_subset sub h)
    rw [intervalIntegral.integral_sub iv iw] at hb
    change ‖x r - y r‖ ≤ _
    rw [ex, ey, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hb)
  unfold Spec.estimate
  rcases le_total s t with st | ts
  · rw [uIcc_of_le st] at cd il ic nl hd
    have H := gronwallSourceForward (A := d s) cd il ic nl
      (fun r hr => by rw [← ordered hr.1]; exact hd r hr) t ⟨st, le_rfl⟩
    rw [ordered st, ordered st]
    refine H.trans_eq (congrArg₂ (· + ·) rfl ?_)
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le st] at hr
    simp only [ordered hr.2]
  · rw [uIcc_comm s t, uIcc_of_le ts] at cd il ic nl hd
    have H := gronwallSourceBackward (A := d s) cd il ic nl
      (fun r hr => by rw [← ordered hr.2, uIcc_comm r s]; exact hd r hr) t ⟨le_rfl, ts⟩
    rw [uIcc_comm s t, ordered ts, ordered ts]
    refine H.trans_eq (congrArg₂ (· + ·) rfl ?_)
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ts] at hr
    simp only [uIcc_comm r t, ordered hr.1]

private lemma residual {s t : ℝ} {x y : ℝ → E} {f : ℝ → E → E} {l : ℝ → ℝ}
    (iy : IntegrableOn (fun z => f z (y z)) (uIcc s t))
    (ax : AbsolutelyContinuousOnInterval x s t) (ay : AbsolutelyContinuousOnInterval y s t)
    (dx : ∀ᵐ z ∂volume.restrict (uIcc s t), HasDerivAt x (f z (x z)) z)
    (il : IntegrableOn l (uIcc s t)) (nl : ∀ᵐ z ∂volume.restrict (uIcc s t), 0 ≤ l z)
    (hl : ∀ᵐ z ∂volume.restrict (uIcc s t), ‖f z (x z) - f z (y z)‖ ≤ l z * ‖x z - y z‖) :
    Spec.residualBound x y f l s t := by
  obtain ⟨v, dv, pv⟩ := ac_recovery ax
  obtain ⟨w, dw, pw⟩ := ac_recovery ay
  have px := primitive_change_velocity (w := fun z => f z (x z)) ordConnected_uIcc pv
    (by filter_upwards [dv, dx] with z a b using a.unique b)
  have py := primitive_change_velocity (w := deriv y) ordConnected_uIcc pw
    (dw.mono fun _ h => h.deriv.symm)
  have ir := ((intervalIntegrable_iff').mp (py s left_mem_uIcc t right_mem_uIcc).1).sub iy
  refine ⟨ir, paired px py il nl ir.norm ?_⟩
  filter_upwards [hl] with z hz
  exact (norm_sub_le_norm_sub_add_norm_sub (f z (x z)) (f z (y z)) (deriv y z)).trans
    (add_le_add hz (norm_sub_rev _ _).le)

theorem pairedResidual : Spec.pairedResidual.{u} := by
  intro E _ _ _ U f s t x y l hf hy ax ay
  exact residual (D02_02.compactGraph isCompact_uIcc (subset_univ _) hf.2
    y ay.continuousOn hy).1 ax ay

open private path_integrable from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_02

theorem cylinder : Spec.cylinder.{u} := by
  intro E _ _ _ J B f s t x y l hf il nl hl sub mx my ax ay dx
  refine residual (path_integrable hf measurableSet_uIcc sub ay.continuousOn my)
    ax ay dx (il.mono_set sub) (ae_restrict_of_ae_restrict_of_subset sub nl) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hl, ae_restrict_mem measurableSet_uIcc]
    with z hz h using hz (x z, y z) ⟨mx h, my h⟩

theorem uniqueness : Spec.uniqueness.{u} := by
  intro E _ _ _ U f I J x y s hf hx hy hs he
  have hK := hx.1.1.inter hy.1.1
  have cx := (continuous_of_local_ac hx.1.1 hx.2.2.1).mono (inter_subset_left (t := J))
  have cy := (continuous_of_local_ac hy.1.1 hy.2.2.1).mono (inter_subset_right (s := I))
  have px := primitive_of_local_ac hx.1.1 hx.2.2.1 hx.2.2.2
  have py := primitive_of_local_ac hy.1.1 hy.2.2.1 hy.2.2.2
  let K := I ∩ J
  let A := {z : K | x z = y z}
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK.isPreconnected
  have closed : IsClosed A := isClosed_eq cx.domRestrict cy.domRestrict
  have op : IsOpen A := by
    refine Metric.isOpen_iff.mpr ?_
    intro p hp
    change x p = y p at hp
    obtain ⟨a,b,r,hr,-,hn,-,-,l,il,nl,hl⟩ := hf.2 _ (hx.2.1 p p.property.1)
    rw [nhdsWithin_univ] at hn
    let B := Metric.closedBall (x p) r
    have nx : x ⁻¹' B ∈ 𝓝[K] (p : ℝ) :=
      cx p p.property (Metric.closedBall_mem_nhds _ hr)
    have ny : y ⁻¹' B ∈ 𝓝[K] (p : ℝ) :=
      cy p p.property (by rw [← hp]; exact Metric.closedBall_mem_nhds _ hr)
    have nt : Icc a b ∈ 𝓝[K] (p : ℝ) := nhdsWithin_le_nhds hn
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem nt (inter_mem nx ny))
    refine ⟨ε,hε,?_⟩
    intro q hq
    have ob : OrdConnected (Metric.ball (p : ℝ) ε) := by
      rw [Real.ball_eq_Ioo]
      exact ordConnected_Ioo
    have sub : uIcc (p : ℝ) (q : ℝ) ⊆ K := hK.uIcc_subset p.property q.property
    have inc := (subset_inter (ob.uIcc_subset (Metric.mem_ball_self hε)
      (show (q : ℝ) ∈ Metric.ball (p : ℝ) ε from hq)) sub).trans hsub
    have sj := inc.trans inter_subset_left
    have H := paired (c := fun _ => 0)
      (primitive_local px (sub.trans inter_subset_left)).1
      (primitive_local py (sub.trans inter_subset_right)).1 (il.mono_set sj)
      (ae_restrict_of_ae_restrict_of_subset sj nl) (by simp) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset sj hl,
          ae_restrict_mem measurableSet_uIcc] with z hz h
        rw [add_zero]
        exact hz (x z, y z) (inc h).2)
    change x q = y q
    simpa [Spec.estimate, hp, sub_eq_zero] using H
  have all : A = univ := IsClopen.eq_univ ⟨closed,op⟩ ⟨⟨s,hs⟩,he⟩
  intro t ht
  exact show (⟨t,ht⟩ : K) ∈ A from all.symm ▸ mem_univ _

/-- Transfer the uniform estimate on total representatives to the complete
space of continuous paths satisfying the closed constraints. -/
private lemma fixed {J : Set ℝ} [CompactSpace J] {B : Set E} {s : ℝ} {ξ : E}
    {P : (ℝ → E) → ℝ → E} {k : ℝ}
    (hs : s ∈ J) (hb : IsClosed B) (hξ : ξ ∈ B) (hk : 0 ≤ k) (hk1 : k < 1)
    (S : (ℝ → E) → Prop)
    (defS : ∀ x, S x ↔ ContinuousOn x J ∧ MapsTo x J B ∧ x s = ξ)
    (self : ∀ x, S x → S (P x))
    (lip : ∀ x y, S x → S y → ∀ D : ℝ, (∀ z ∈ J, ‖x z - y z‖ ≤ D) →
      ∀ z ∈ J, ‖P x z - P y z‖ ≤ k * D) :
    ∃ x, S x ∧ EqOn x (P x) J := by
  classical
  let T := {x : C(J,E) | (∀ z, x z ∈ B) ∧ x ⟨s,hs⟩ = ξ}
  have ct : IsClosed T := by
    apply IsClosed.inter
    · change IsClosed {x : C(J,E) | ∀ z, x z ∈ B}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun z => hb.preimage (continuous_eval_const z)
    · exact isClosed_eq (continuous_eval_const _) continuous_const
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace T := ct.completeSpace_coe
  have : Nonempty T := ⟨⟨ContinuousMap.const J ξ, fun _ => hξ, rfl⟩⟩
  let ext := fun (x : T) (z : ℝ) => if h : z ∈ J then x.val ⟨z,h⟩ else ξ
  have ev (x : T) (z : J) : ext x z = x.val z := dite_eq_left z.property
  have good (x : T) : S (ext x) := by
    refine (defS _).mpr ⟨continuousOn_iff_continuous_domRestrict.mpr ?_, ?_, ?_⟩
    · exact x.val.continuous.congr (fun z => (ev x z).symm)
    · intro z hz
      rw [ev x ⟨z,hz⟩]
      exact x.property.1 _
    · exact (ev x ⟨s,hs⟩).trans x.property.2
  have out (x : T) := (defS _).mp (self _ (good x))
  let F : T → T := fun x =>
    ⟨⟨_, (out x).1.domRestrict⟩, fun z => (out x).2.1 z.property, (out x).2.2⟩
  have hF : ContractingWith ⟨k,hk⟩ F := by
    refine ⟨hk1, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (F x).val (F y).val ≤ k * dist x y
    refine (ContinuousMap.dist_le (mul_nonneg hk dist_nonneg)).mpr ?_
    intro z
    rw [dist_eq_norm]
    refine lip _ _ (good x) (good y) (dist x y) ?_ z z.property
    intro r hr
    rw [← dist_eq_norm, ev x ⟨r,hr⟩, ev y ⟨r,hr⟩]
    exact ContinuousMap.dist_apply_le_dist (f := x.val) (g := y.val) ⟨r,hr⟩
  let x := hF.fixedPoint F
  have eq : F x = x := hF.fixedPoint_isFixedPt
  refine ⟨ext x, good x, ?_⟩
  intro r hr
  exact (ev x ⟨r,hr⟩).trans (congrArg (fun y : T => y.val ⟨r,hr⟩) eq.symm)

theorem contraction : Spec.contraction.{u} := by
  intro E _ _ _ a b s ρ ξ f m l hab hs hf im nm hm il nl hl small rate J B P S
  have pos : 0 ≤ ρ := (integral_nonneg_of_ae nm).trans small.le
  have sub (t : ℝ) (ht : t ∈ J) : uIcc s t ⊆ J := ordConnected_Icc.uIcc_subset hs ht
  have integ (x : ℝ → E) (hx : S x) (t : ℝ) (ht : t ∈ J) :
      IntervalIntegrable (fun r => f r (x r)) volume s t :=
    (intervalIntegrable_iff').mpr
      (((D02_02.cylinder measurableSet_Icc hf x hx.1 (fun _ h => ⟨h,hx.2.1 h⟩)).1).mono_set
        (sub t ht))
  have base (x : ℝ → E) : P x s = ξ := by simp [P]
  have prim (x : ℝ → E) (hx : S x) :
      PrimitiveOn J (P x) (fun r => f r (x r)) := by
    apply primitive_rebase hs
    intro t ht
    exact ⟨integ x hx t ht, by rw [base]⟩
  have self (x : ℝ → E) (hx : S x) : S (P x) := by
    refine ⟨continuous_of_local_ac ordConnected_Icc (primitive_local (prim x hx) Subset.rfl).2,
      ?_, base x⟩
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    unfold P
    rw [add_sub_cancel_left]
    refine (norm_bound (sub t ht) im ?_).trans small.le
    filter_upwards [hm, ae_restrict_mem measurableSet_Icc] with z hz h using hz _ (hx.2.1 h)
  have lip (x y : ℝ → E) (hx : S x) (hy : S y) (D : ℝ)
      (bound : ∀ z ∈ J, ‖x z - y z‖ ≤ D) (t : ℝ) (ht : t ∈ J) :
      ‖P x t - P y t‖ ≤ (∫ r in J, l r) * D := by
    unfold P
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (integ x hx t ht)
      (integ y hy t ht), ← integral_mul_const]
    apply norm_bound (sub t ht) (il.integrable.mul_const D)
    filter_upwards [hl, nl, ae_restrict_mem measurableSet_Icc] with z hz hn h
    exact (hz (x z,y z) ⟨hx.2.1 h,hy.2.1 h⟩).trans
      (mul_le_mul_of_nonneg_left (bound z h) hn)
  refine ⟨self, lip, ?_⟩
  obtain ⟨x,hx,eq⟩ := fixed hs Metric.isClosed_closedBall (Metric.mem_closedBall_self pos)
    (integral_nonneg_of_ae nl) rate S (fun _ => Iff.rfl) self lip
  have px : PrimitiveOn J x (fun r => f r (x r)) := by
    apply primitive_rebase hs
    intro t ht
    exact ⟨integ x hx t ht, by rw [hx.2.2]; exact eq ht⟩
  have nt : J.Nontrivial :=
    ⟨a, left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩
  exact ⟨x, ⟨⟨⟨ordConnected_Icc,nt⟩, fun _ h => ⟨h,hx.2.1 h⟩,
    (primitive_local px Subset.rfl).2, ae_deriv_of_primitive ordConnected_Icc px⟩,hs,hx.2.2⟩,eq⟩

end FourVolumes.EQ02.D02_05
