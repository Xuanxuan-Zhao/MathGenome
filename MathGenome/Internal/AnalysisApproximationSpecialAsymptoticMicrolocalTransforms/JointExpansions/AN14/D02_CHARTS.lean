import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_CHARTS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_COMPACT_DATA
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartCompactness
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartReduction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ExcludedBase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartI
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartII
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartIII
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartIV
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartVOne
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartVZero
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartVI
import Mathlib.Tactic.FinCases

open Metric Set Filter Topology
open D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits
noncomputable section
namespace JointExpansions.AN14.Painleve.ChartRow

theorem allConditions (r : ChartRow) : r.conditions := by
  cases r
  · exact chartI
  · exact chartII
  · exact chartIII.1
  · exact chartIII.2
  · exact chartIV.1
  · exact chartIV.2.1
  · exact chartIV.2.2
  · exact chartVZero.1
  · exact chartVZero.2
  · exact chartVOne.1
  · exact chartVOne.2
  · exact chartVI.1
  · exact chartVI.2

theorem regularSystems : Spec.regularSystems := by
  intro r p s a hp hs ha
  exact reduction r p s a hp hs ha ((allConditions r p hp a ha).1 s hs)

theorem excludedExample : Spec.excludedExample := ExcludedBase.excludedBaseV

private abbrev Point := ℂ × ℂ × ℂ
private abbrev System := Point → ℂ × ℂ

private def vec (u v : ℂ) : State 2 := ![u,v]

private def encode (H : System) (q : FieldPoint 2 0) : State 2 :=
  vec (H (q 0,q 1,q 2)).1 (H (q 0,q 1,q 2)).2

private def dom (H : System) : Set (FieldPoint 2 0) :=
  {q | AnalyticAt ℂ (encode H) q}

private lemma domOpen (H : System) : IsOpen (dom H) :=
  isOpen_iff_mem_nhds.mpr fun _ (h : AnalyticAt ℂ (encode H) _) => h.eventually_analyticAt

private lemma coord (H : System) : CoordinateHolomorphicOn (dom H) (encode H) :=
  coordinateHolomorphicOn_of_analyticOnNhd (domOpen H) fun _ h => h

private lemma memDom {H : System} {x u v : ℂ} (h : AnalyticAt ℂ H (x,u,v)) :
    fieldPoint x (vec u v) (0 : State 0) ∈ dom H := by
  let q := fieldPoint x (vec u v) (0 : State 0)
  have hi (i : Fin 3) : AnalyticAt ℂ (fun w : State 3 => w i) q :=
    (ContinuousLinearMap.proj i : State 3 →L[ℂ] ℂ).analyticAt _
  have hh : AnalyticAt ℂ (fun w : State 3 => H (w 0,w 1,w 2)) q :=
    h.comp (f := fun w : State 3 => (w 0,w 1,w 2)) ((hi 0).prod ((hi 1).prod (hi 2)))
  change AnalyticAt ℂ (encode H) q
  apply AnalyticAt.pi (f := fun i w => encode H w i)
  intro i
  fin_cases i
  · exact analyticAt_fst.comp hh
  · exact analyticAt_snd.comp hh

private def Sol (H : System) (u v : ℂ → ℂ) (x : ℂ) : Prop :=
  HasDerivAt u (H (x,u x,v x)).1 x ∧ HasDerivAt v (H (x,u x,v x)).2 x

private lemma family {H : System} {a b c : ℂ} (h : AnalyticAt ℂ H (a,b,c)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ w : Point in 𝓝 (a,b,c),
      ∃ u v : ℂ → ℂ, u w.1 = w.2.1 ∧ v w.1 = w.2.2 ∧
        ∀ x ∈ ball w.1 ρ, AnalyticAt ℂ u x ∧ AnalyticAt ℂ v x ∧ Sol H u v x := by
  let j : Point → ℂ × State 2 × State 0 := fun w => (w.1,vec w.2.1 w.2.2,0)
  have hj : Continuous j := by
    refine continuous_fst.prodMk ((continuous_pi fun i => ?_).prodMk continuous_const)
    fin_cases i
    · exact continuous_snd.fst
    · exact continuous_snd.snd
  have hk : ∀ q ∈ ({j (a,b,c)} : Set (ℂ × State 2 × State 0)),
      fieldPoint q.1 q.2.1 q.2.2 ∈ dom H := by
    rintro _ rfl
    exact memDom h
  obtain ⟨ρ,hρ,N,hN,hs,he⟩ :=
    compactData.1 (domOpen H) (coord H) isCompact_singleton hk (domOpen H) hk
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hj.continuousAt.eventually (hN.eventually_mem (hs (mem_singleton _)))] with w hw
  obtain ⟨z,hz,hd,_⟩ := he (j w) hw
  have ha (i : Fin 2) : AnalyticOnNhd ℂ (fun t => z t i) (ball w.1 ρ) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact fun t ht => (hasDerivAt_pi.mp (hd t ht).2 i).differentiableAt.differentiableWithinAt
  exact ⟨fun t => z t 0,fun t => z t 1,congrFun hz 0,congrFun hz 1,fun x hx =>
    ⟨ha 0 x hx,ha 1 x hx,hasDerivAt_pi.mp (hd x hx).2 0,hasDerivAt_pi.mp (hd x hx).2 1⟩⟩

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private def original (q : Equation) (p : Parameters) : System := fun w => field q p w.1 w.2

set_option maxHeartbeats 1500000 in
private lemma origAnalytic {q : Equation} (p : Parameters) {x y z : ℂ}
    (ho : ordinary q x y) : AnalyticAt ℂ (original q p) (x,y,z) := by
  unfold original
  cases q <;> simp [ordinary,base,exceptional,field,rhs,A,B,C] at * <;>
    fun_prop (disch := simp_all [sub_ne_zero])

private def jet (y : ℂ → ℂ) (t : ℂ) := vec (y t) (deriv y t)

private lemma jetSol {q : Equation} {p : Parameters} {x : ℂ} {y : ℂ → ℂ}
    (hy : RegularAt q p x y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ ball x ε,
      fieldPoint t (jet y t) (0 : State 0) ∈ dom (original q p) ∧
      HasDerivAt (jet y) (encode (original q p) (fieldPoint t (jet y t) (0 : State 0))) t := by
  apply Metric.mem_nhds_iff.mp
  filter_upwards [hy.1.eventually_analyticAt,hy.2] with t ht he
  refine ⟨memDom (origAnalytic p he.1),hasDerivAt_pi.mpr ?_⟩
  intro i
  fin_cases i
  · exact ht.differentiableAt.hasDerivAt
  · change HasDerivAt (deriv y) (rhs q p t (y t) (deriv y t)) t
    rw [← he.2]
    exact ht.deriv.differentiableAt.hasDerivAt

private lemma ordinaryUnique {q : Equation} {p : Parameters} {x : ℂ} {y z : ℂ → ℂ}
    (hy : RegularAt q p x y) (hz : RegularAt q p x z)
    (h : y x = z x) (hd : deriv y x = deriv z x) : y =ᶠ[𝓝 x] z := by
  obtain ⟨_,ha,hu⟩ := jetSol hy
  obtain ⟨_,hb,hv⟩ := jetSol hz
  have e : jet y x = jet z x := congrArg₂ vec h hd
  have he := solution_germ_unique (domOpen _) (coord _) isOpen_ball isOpen_ball
    (mem_ball_self ha) (mem_ball_self hb) hu hv e
  filter_upwards [he] with t ht using congrFun ht 0

private def chartField (r : ChartRow) (p : Parameters) (s : ℂ) (g : ℂ → ℂ → ℂ → ℂ) :
    System := fun w => (r.velocity p s w.1 w.2.1 w.2.2,g w.1 w.2.1 w.2.2)

private def valid (r : ChartRow) (p : Parameters) (s : ℂ) (g : ℂ → ℂ → ℂ → ℂ)
    (w : ℂ × ℂ) : Prop :=
  ∀ v : ℂ, let x := w.1
           let u := w.2
           let D := r.velocity p s
           u ≠ 0 → r.regular x u ∧
             r.R p x u (D x u v) = deriv (fun t => D t u v) x +
               deriv (fun t => D x t v) u * D x u v + u^r.k * g x u v

private lemma identify {r : ChartRow} {p : Parameters} {s x : ℂ}
    {g : ℂ → ℂ → ℂ → ℂ} {u v y : ℂ → ℂ}
    (hy : RegularAt r.energy.equation p x y)
    (hu : u x ≠ 0) (he : r.Y x (u x) = y x)
    (hz : r.Z x (u x) (r.velocity p s x (u x) (v x)) = deriv y x)
    (hv : ∀ᶠ w in 𝓝 (x,u x), valid r p s g w)
    (hd : ∀ᶠ t in 𝓝 x, AnalyticAt ℂ u t ∧ AnalyticAt ℂ v t ∧
      Sol (chartField r p s g) u v t) :
    (fun t => r.Y t (u t)) =ᶠ[𝓝 x] y := by
  have hc := hd.self_of_nhds.1.continuousAt
  have hD : ∀ᶠ t in 𝓝 x, deriv u t = r.velocity p s t (u t) (v t) :=
    hd.mono fun _ h => h.2.2.1.deriv
  have hreg : ∀ᶠ t in 𝓝 x, r.regular t (u t) ∧
      deriv (deriv (fun w => r.Y w (u w))) t =
        rhs r.energy.equation p t (r.Y t (u t)) (deriv (fun w => r.Y w (u w)) t) := by
    filter_upwards [hd, (continuousAt_id.prodMk_nhds hc).eventually hv,
      hc.eventually_ne hu, eventually_eventually_nhds.mpr hD] with t ht hval hn hdt
    obtain ⟨hr,hR⟩ := hval (v t) hn
    refine ⟨hr,(equationChange r p s t u v ht.1 ht.2.1 hr.2.1.2.1 hn hr.2.2 hdt).2.2.mpr ?_⟩
    rw [hdt.self_of_nhds, ht.2.2.2.deriv]
    exact hR
  have hr := hreg.self_of_nhds.1
  have hh := equationChange r p s x u v hd.self_of_nhds.1 hd.self_of_nhds.2.1
    hr.2.1.2.1 hu hr.2.2 hD
  exact ordinaryUnique ⟨hh.1,hreg.mono fun _ h => ⟨h.1.2.1.2.1,h.2⟩⟩ hy he
    (hh.2.1.trans (by rw [hD.self_of_nhds]; exact hz))

private lemma fromDisks {l b : ℝ} {a : ℂ} {γ : ℝ → ℂ} {G : ℝ → ℂ → ℂ}
    (hl : l < b) (hG : MerChain (Ioo l b) γ G) (ha : Tendsto γ (𝓝[<] b) (𝓝 a))
    {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∃ᶠ t in 𝓝[<] b, ∃ f : ℂ → ℂ, MeromorphicOn f (ball (γ t) ρ) ∧
      f =ᶠ[𝓝[≠] (γ t)] G t) :
    ExtendsAcross MeromorphicAt (Ioo l b) γ G b a := by
  have hr := half_pos hρ
  have hn : ∀ᶠ t in 𝓝[<] b, γ t ∈ ball a (ρ / 2) :=
    ha.eventually (ball_mem_nhds a hr)
  obtain ⟨d,hd,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
  let S := Ioo (max d l) b
  have hs : S ∈ 𝓝[<] b := Ioo_mem_nhdsLT (max_lt hd hl)
  have hi : S ⊆ Ioo l b := Ioo_subset_Ioo_left (le_max_right _ _)
  have hball : ∀ t ∈ S, γ t ∈ ball a (ρ/2) :=
    fun _ ht => hsub ⟨(le_max_left _ _).trans_lt ht.1,ht.2⟩
  obtain ⟨c,⟨f,hf,he⟩,hc⟩ := (h.and_eventually (eventually_mem_set.mpr hs)).exists
  have hm : MeromorphicOn f (ball a (ρ/2)) := by
    intro z hz
    apply hf
    have hac : dist a (γ c) < ρ/2 := by rw [dist_comm]; exact hball c hc
    exact mem_ball.mpr ((dist_triangle z a (γ c)).trans_lt
      ((add_lt_add (mem_ball.mp hz) hac).trans_eq (add_halves ρ)))
  have hF : MerChain S γ (fun _ => f) :=
    ⟨hG.1.mono hi,fun t ht => ⟨hm _ (hball t ht),Eventually.of_forall fun _ => .rfl⟩⟩
  have e := merIdentity isPreconnected_Ioo hF (restrictChain hG hi) hc he
  unfold ExtendsAcross
  rw [inter_eq_self_of_subset_left (show Ioo l b ⊆ Iio b from fun _ ht => ht.2),
    nhdsWithin_Ioo_eq_nhdsLT hl]
  refine ⟨inferInstance,ha,ρ/2,hr,f,hm,?_⟩
  filter_upwards [hs] with t ht using ⟨hball t ht,e t ht⟩

private lemma constantTail {l b : ℝ} {a : ℂ} {γ : ℝ → ℂ} {G : ℝ → ℂ → ℂ}
    (hl : l < b) (hG : MerChain (Ioo l b) γ G) (ha : Tendsto γ (𝓝[<] b) (𝓝 a))
    (hc : ∀ᶠ t in 𝓝[<] b, γ t = a) :
    ExtendsAcross MeromorphicAt (Ioo l b) γ G b a := by
  obtain ⟨d,hd,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hc
  let S := Ioo (max d l) b
  have hs : S ∈ 𝓝[<] b := Ioo_mem_nhdsLT (max_lt hd hl)
  have hi : S ⊆ Ioo l b := Ioo_subset_Ioo_left (le_max_right _ _)
  have he : ∀ t ∈ S, γ t = a :=
    fun _ ht => hsub ⟨(le_max_left _ _).trans_lt ht.1,ht.2⟩
  obtain ⟨c,hc'⟩ := (eventually_mem_set.mpr hs).exists
  have hm := (hG.2 c (hi hc')).1
  rw [he c hc'] at hm
  have hF : MerChain S γ (fun _ => G c) :=
    ⟨hG.1.mono hi,fun t ht => ⟨by rw [he t ht]; exact hm,Eventually.of_forall fun _ => .rfl⟩⟩
  have e := merIdentity isPreconnected_Ioo hF (restrictChain hG hi) hc' .rfl
  have hn : ∀ᶠ z in 𝓝 a, MeromorphicAt (G c) z := by
    filter_upwards [eventually_nhdsWithin_iff.mp hm.eventually_analyticAt] with z hz
    by_cases h : z = a
    · rw [h]; exact hm
    exact (hz h).meromorphicAt
  obtain ⟨ρ,hρ,hr⟩ := Metric.mem_nhds_iff.mp hn
  apply fromDisks hl hG ha hρ
  apply Eventually.frequently
  filter_upwards [hs] with t ht
  exact ⟨G c,by rw [he t ht]; exact fun _ hz => hr hz,e t ht⟩

theorem chartContinuation : Spec.chartContinuation := by
  intro r p l b a γ G hp hl ha hG hγ happ hbound
  have hm : MerChain (Ioo l b) γ G :=
    ⟨hG.1,fun t ht => ⟨(hG.2 t ht).1.2.1,(hG.2 t ht).2⟩⟩
  by_cases hc : ∀ᶠ t in 𝓝[<] b, γ t = a
  · exact constantTail hl hm hγ hc
  obtain ⟨_,hen,hlift⟩ := allConditions r p hp a ha
  obtain ⟨s,v₀,t,U,V,y,hs,ht,hu,hv,hdata⟩ :=
    compactness r p l b a γ G hl ha hG hγ hc happ hbound hen hlift
  obtain ⟨g,hg⟩ := regularSystems r p s a hp hs ha
  have hfield : AnalyticAt ℂ (chartField r p s g) (a,0,v₀) :=
    (hg.self_of_nhds v₀).1
  have hval : ∀ᶠ w in 𝓝 (a,(0 : ℂ)), valid r p s g w :=
    hg.mono fun _ h v => (h v).2
  obtain ⟨ρ,hρ,hsol⟩ := family hfield
  apply fromDisks hl hm hγ hρ
  have hx := hγ.comp ht
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [(hx.prodMk_nhds (hu.prodMk_nhds hv)).eventually hsol,
    (hx.prodMk_nhds hu).eventually (eventually_eventually_nhds.mpr hval)] with n hn hn'
  obtain ⟨u,v,eu,ev,hd⟩ := hn
  let x := γ (t n)
  change u x = U n at eu
  change v x = V n at ev
  change ∀ z ∈ ball x ρ, AnalyticAt ℂ u z ∧ AnalyticAt ℂ v z ∧
    Sol (chartField r p s g) u v z at hd
  obtain ⟨_,⟨hy,he⟩,⟨hr,ey,_⟩,hz⟩ := hdata n
  refine ⟨fun z => r.Y z (u z),?_,?_⟩
  · intro z hzb
    have hmer := (hd z hzb).1.meromorphicAt
    cases r <;> simp only [Y] <;> fun_prop
  · have eq := identify (s := s) (g := g) (u := u) (v := v) (x := x) hy
      (by rw [eu]; exact hr.1) (by rw [eu]; exact ey)
      (by rw [eu,ev]; exact hz) (by rw [eu]; exact hn')
      ((eventually_mem_set.mpr (ball_mem_nhds x hρ)).mono hd)
    exact (eq.filter_mono nhdsWithin_le_nhds).trans he

end JointExpansions.AN14.Painleve.ChartRow
