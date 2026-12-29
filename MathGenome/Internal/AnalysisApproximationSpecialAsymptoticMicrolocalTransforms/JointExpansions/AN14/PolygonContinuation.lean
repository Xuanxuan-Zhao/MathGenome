import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.PolygonContinuation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_SYMMETRIES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_DETOUR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.PainleveCluster
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.PainleveExceptional
import Mathlib.Topology.Homotopy.Lifting
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology Metric
namespace JointExpansions.AN14.Painleve
namespace Polygon
set_option maxHeartbeats 1200000
variable {q : Equation} {p : Parameters} {s : Set ℝ} {γ : ℝ → ℂ}
  {Y : ℝ → ℂ → ℂ} {a : ℂ} {b c : ℝ}

def Direct (q : Equation) (p : Parameters) :=
  q = .III ∧ ((p.β = 0 ∧ p.δ = 0) ∨ (p.α = 0 ∧ p.γ = 0)) ∨
  q = .V ∧ p.γ = 0 ∧ p.δ = 0

theorem directCase (hd : Direct q p) {y : ℂ → ℂ} (hy : RegularAt q p (γ 0) y)
    (hg : ContinuousOn γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) (base q)) :
    ∃ Y, MerChain (Icc 0 1) γ Y ∧ Y 0 =ᶠ[𝓝[≠] (γ 0)] y := by
  have nz : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := by
    rcases hd with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact fun t ht => hm ht
  let g : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨γ t, nz _ t.property⟩, hg.domRestrict.subtype_mk _⟩
  have e := Complex.exp_log (nz 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨G,hG,h0⟩ := integrableCases.2.1.exists_path_lifts g _ (Subtype.ext e.symm)
  obtain ⟨f,hf,ef⟩ := integrableCases.2.2 q p _ y hd hy _ e
  let L : ℝ → ℂ := fun t => G (Set.projIcc 0 1 zero_le_one t)
  have cl : Continuous L := G.continuous.comp continuous_projIcc
  have el (t) (ht : t ∈ Icc (0 : ℝ) 1) : Complex.exp (L t) = γ t := by
    simp only [L, Set.projIcc_of_mem _ ht]
    exact congrArg Subtype.val (congrFun hG ⟨t,ht⟩)
  have ae (x : ℂ) : AnalyticAt ℂ Complex.exp x := by fun_prop
  have ne (x : ℂ) : deriv Complex.exp x ≠ 0 := by
    rw [(Complex.hasDerivAt_exp x).deriv]; exact x.exp_ne_zero
  let r := fun x => (ae x).hasStrictDerivAt.localInverse _ _ _ (ne x)
  have inv (x) : ∀ᶠ z in 𝓝 x, r x (Complex.exp z) = z :=
    (ae x).hasStrictDerivAt.eventually_left_inverse (ne x)
  have maps (x) : map Complex.exp (𝓝 x) = 𝓝 (Complex.exp x) :=
    (ae x).hasStrictDerivAt.map_nhds_eq (ne x)
  refine ⟨fun t => f ∘ r (L t), ⟨hg, fun t ht => ⟨?_,?_⟩⟩,?_⟩
  · rw [← el t ht]
    exact (hf _).comp_analyticAt ((ae _).analyticAt_localInverse (ne _))
  · filter_upwards [self_mem_nhdsWithin,
      (cl.continuousWithinAt (x := t)).eventually (inv (L t)).eventually_nhds] with u hu h
    apply EventuallyEq.filter_mono _ nhdsWithin_le_nhds
    rw [← el u hu, ← maps]
    apply eventually_map.mpr
    filter_upwards [h, inv (L u)] with z hz ez
    simp only [Function.comp_apply,hz,ez]
  · have l0 : L 0 = Complex.log (γ 0) := by simpa [L] using h0
    apply EventuallyEq.filter_mono _ nhdsWithin_le_nhds
    change f ∘ r (L 0) =ᶠ[𝓝 (γ 0)] y
    rw [l0]
    have m := maps (Complex.log (γ 0))
    rw [e] at m
    rw [← m]
    apply eventually_map.mpr
    filter_upwards [inv (Complex.log (γ 0)), ef] with z hz ez
    simpa only [Function.comp_apply,hz] using ez


open private localize from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_ENERGY

lemma baseNear (ha : a ∈ base q) : ∀ᶠ z in 𝓝 a, z ∈ base q := by
  cases q <;> simp [base] at ha ⊢
  all_goals first | exact eventually_ne_nhds ha | exact ⟨eventually_ne_nhds ha.1,eventually_ne_nhds ha.2⟩

lemma changeRep {f g : ℂ → ℂ} (hf : MeromorphicSolutionAt q p a f)
    (hg : MeromorphicAt g a) (he : f =ᶠ[𝓝[≠] a] g) : MeromorphicSolutionAt q p a g := by
  refine ⟨hf.1,hg,?_⟩
  filter_upwards [hf.2.2,localize (q := fun z => f z = g z) he] with z hz h
  change f =ᶠ[𝓝 z] g at h
  rw [← h.deriv.deriv_eq, ← h.deriv_eq, ← h.eq_of_nhds]
  exact hz

lemma propagate (hs : IsPreconnected s) (ch : MerChain s γ Y) (hc : c ∈ s)
    (sol : MeromorphicSolutionAt q p (γ c) (Y c)) (t) (ht : t ∈ s) (hb : γ t ∈ base q) :
    MeromorphicSolutionAt q p (γ t) (Y t) := by
  have avoid (f : ℂ → ℂ) (hf : Meromorphic f)
      (h : ∀ᶠ z in 𝓝[≠] (γ c), Y c z ≠ f z) :
      ∀ᶠ z in 𝓝[≠] (γ t), Y t z ≠ f z := by
    have fc : MerChain s γ (fun _ => f) :=
      ⟨ch.1,fun _ _ => ⟨hf _,Eventually.of_forall fun _ => .rfl⟩⟩
    apply not_frequently.mp
    intro freq
    have eq := ((ch.2 t ht).1.frequently_eq_iff_eventuallyEq (hf _)).mp freq
    exact (merIdentity hs ch fc ht eq c hc).frequently h
  have ord : ∀ᶠ z in 𝓝[≠] (γ t), ordinary q z (Y t z) := by
    have h := sol.2.2.mono fun _ h => h.1.2
    have h0 := avoid (fun _ => 0) (fun _ => by fun_prop)
    have h1 := avoid (fun _ => 1) (fun _ => by fun_prop)
    have hx := avoid id (fun _ => by fun_prop)
    have bd := (baseNear hb).filter_mono (nhdsWithin_le_nhds (s := {γ t}ᶜ))
    cases q <;> simp [ordinary,exceptional] at h ⊢
    all_goals
      first
      | exact bd
      | exact ⟨bd,h0 h⟩
      | exact ⟨bd,h0 h.1,h1 h.2⟩
      | exact ⟨bd,h0 h.1,h1 h.2.1,hx h.2.2⟩
  let F := fun u => deriv (deriv (Y u))
  let G := fun u z => rhs q p z (Y u z) (deriv (Y u) z)
  have fc : MerChain s γ F := by
    refine ⟨ch.1,fun u hu => ⟨(ch.2 u hu).1.deriv.deriv,?_⟩⟩
    filter_upwards [(ch.2 u hu).2] with v ev
    filter_upwards [localize (q := fun z => Y u z = Y v z) ev] with z ez
    exact (show Y u =ᶠ[𝓝 z] Y v from ez).deriv.deriv_eq
  have gc : MerChain s γ G := by
    refine ⟨ch.1,fun u hu => ⟨?_,?_⟩⟩
    · have m := (ch.2 u hu).1
      have d := m.deriv
      cases q <;> simp only [G,rhs,A,B,C] <;> fun_prop
    filter_upwards [(ch.2 u hu).2] with v ev
    filter_upwards [localize (q := fun z => Y u z = Y v z) ev] with z ez
    change Y u =ᶠ[𝓝 z] Y v at ez
    simp only [G,ez.deriv_eq,ez.eq_of_nhds]
  exact ⟨hb,(ch.2 t ht).1, ord.and (merIdentity hs fc gc hc
    (sol.2.2.mono fun _ h => h.2) t ht)⟩


attribute [local fun_prop] analyticAt_fst analyticAt_snd
lemma coeffs {x y : ℂ} (p : Parameters) (o : ordinary q x y) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => A q z.1 z.2) (x,y) ∧
    AnalyticAt ℂ (fun z : ℂ × ℂ => B q z.1 z.2) (x,y) ∧
    AnalyticAt ℂ (fun z : ℂ × ℂ => C q p z.1 z.2) (x,y) := by
  cases q <;> simp [ordinary,base,exceptional,A,B,C] at o ⊢ <;>
    (repeat' apply And.intro) <;> fun_prop (disch := simp [sub_eq_zero] <;> grind)

lemma ordNear {x y : ℂ} (o : ordinary q x y) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), ordinary q z.1 z.2 := by
  have h₁ := (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ)).continuousAt (x := (x,y))
  have h₂ := (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ)).continuousAt (x := (x,y))
  cases q <;> simp [ordinary,base,exceptional] at o ⊢
  all_goals
    repeat' first
      | apply And.intro
      | exact h₁.eventually_ne (by dsimp; tauto)
      | exact h₂.eventually_ne (by dsimp; tauto)
      | exact ((h₂.sub h₁).eventually_ne (y := 0) (by dsimp; rw [sub_eq_zero]; tauto)).mono (fun _ h => sub_ne_zero.mp h)

lemma ode {f y : ℂ → ℂ} (sol : MeromorphicSolutionAt q p a f)
    (ay : AnalyticAt ℂ y a) (e : f =ᶠ[𝓝[≠] a] y) (o : ordinary q a (y a)) :
    ∀ᶠ x in 𝓝 a, HasDerivAt (deriv y) (rhs q p x (y x) (deriv y x)) x := by
  have h := changeRep sol ay.meromorphicAt e
  obtain ⟨ha,hb,hc⟩ := coeffs p o
  have u : ContinuousAt (fun z => (z,y z)) a := continuousAt_id.prodMk_nhds ay.continuousAt
  have ct : ContinuousAt (fun z => rhs q p z (y z) (deriv y z)) a :=
    ((ha.continuousAt.comp (f := fun z => (z,y z)) u |>.mul (ay.deriv.continuousAt.pow 2)).add
      ((hb.continuousAt.comp (f := fun z => (z,y z)) u).mul ay.deriv.continuousAt)).add (hc.continuousAt.comp (f := fun z => (z,y z)) u)
  have eq := (ay.deriv.deriv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ct).mp
    (h.2.2.mono fun _ h => h.2)
  filter_upwards [eq,ay.deriv.eventually_analyticAt] with x ex ax
  rw [← ex]
  exact ax.differentiableAt.hasDerivAt

lemma row (ha : a ∈ base q) : ∃ e : EnergyRow, e.equation = q ∧
    ∃ r, e.reference = some r ∧ e.admissibleBase a ∧ ordinary q a r := by
  cases q
  · exact ⟨.I,rfl,0,rfl,⟨ha,trivial⟩,ha,by simp [exceptional]⟩
  · exact ⟨.II,rfl,0,rfl,⟨ha,trivial⟩,ha,by simp [exceptional]⟩
  · exact ⟨.III,rfl,1,rfl,⟨ha,trivial⟩,ha,by simp [exceptional]⟩
  · exact ⟨.IV,rfl,-1,rfl,⟨ha,trivial⟩,ha,by simp [exceptional]⟩
  · exact ⟨.V,rfl,-1,rfl,⟨ha,trivial⟩,ha,by norm_num [exceptional]⟩
  · obtain ⟨r,hr⟩ := (((Set.finite_singleton a).insert 1).insert 0).exists_notMem
    simp at hr
    exact ⟨.VI r,rfl,r,rfl,⟨ha,hr.1,hr.2.1,Ne.symm hr.2.2⟩,ha,by simp [exceptional,hr]⟩

def EndGerm (γ : ℝ → ℂ) (Y : ℝ → ℂ → ℂ) (b : ℝ) (a : ℂ) :=
  ∃ f, MeromorphicAt f a ∧ ∀ᶠ t in 𝓝[<] b, f =ᶠ[𝓝[≠] (γ t)] Y t

lemma endOfExt (hs : s ∈ 𝓝[<] b) (h : ExtendsAcross MeromorphicAt s γ Y b a) :
    EndGerm γ Y b a := by
  unfold ExtendsAcross at h
  rw [nhdsWithin_inter_of_mem hs] at h
  obtain ⟨_,_,r,hr,f,hf,he⟩ := h
  exact ⟨f,hf _ (mem_ball_self hr),he.mono fun _ h => h.2⟩



lemma merNear {f : ℂ → ℂ} (hf : MeromorphicAt f a) : ∀ᶠ z in 𝓝 a, MeromorphicAt f z := by
  filter_upwards [eventually_nhdsWithin_iff.mp hf.eventually_analyticAt] with z hz
  by_cases e : z = a
  · exact e.symm ▸ hf
  exact (hz e).meromorphicAt

lemma terminal {e : EnergyRow} {r : ℂ} (hr : e.reference = some r)
    (ha : e.admissibleBase a) (hd : ¬ Direct e.equation p)
    (cb : c < b) (ch : MerChain (Ico c b) γ Y)
    (sol : MeromorphicSolutionAt e.equation p (γ c) (Y c))
    (lim : Tendsto γ (𝓝[<] b) (𝓝 a)) (bv : BoundedVariationOn γ (Ico c b))
    (away : ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ico c b, ∀ w, sphericalValue (Y t) (γ t) = some w →
      d ≤ ‖w-r‖) : EndGerm γ Y b a := by
  obtain ⟨l,lb,inc⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ico_mem_nhdsLT cb) (lim (baseNear ha.1)))
  have sub : Ico l b ⊆ Ico c b := fun _ h => (inc h).1
  have chain : GermChain (fun f x => MeromorphicSolutionAt e.equation p x f) (Ico l b) γ Y :=
    ⟨ch.1.mono sub,fun t ht => ⟨propagate isPreconnected_Ico ch (left_mem_Ico.mpr cb)
      sol t (sub ht) (inc ht).2, ((restrictChain ch sub).2 t ht).2⟩⟩
  obtain ⟨d,pos,avoid⟩ := away
  obtain ⟨ordinaryCase,exceptionalCase⟩ := EnergyRow.painleveCluster e p a l b γ Y r lb hr ha
    lim (bv.mono sub) chain ⟨d,pos,fun t ht => avoid t (sub ht)⟩
  by_cases h : ∃ w, ordinary e.equation a w ∧ ∀ ε : ℝ, 0 < ε → ∃ᶠ t in 𝓝[<] b, ∃ z, sphericalValue (Y t) (γ t) = some z ∧ ‖z-w‖ < ε
  · exact endOfExt (Ico_mem_nhdsLT lb) (ordinaryCase h)
  obtain ⟨v,hv,app⟩ := exceptionalCase h
  exact endOfExt (Ioo_mem_nhdsLT lb) (exceptionalContinuation _ p l b a γ Y v
    (fun eq => ⟨fun h => hd (.inl ⟨eq,.inl h⟩),fun h => hd (.inl ⟨eq,.inr h⟩)⟩)
    (fun eq h => hd (.inr ⟨eq,h⟩)) lb ha.1 hv ((bv.mono sub).mono Ioo_subset_Ico_self)
    (restrictChain chain Ioo_subset_Ico_self) lim app)

lemma segment {T : ℂ → ℂ} {L : ℝ} (pos : 0 < L) (iso : Isometry T)
    (hd : ¬ Direct q p) (ha : T L ∈ base q)
    (ch : MerChain (Ico 0 L) (fun t => T t) Y)
    (sol : ∀ t ∈ Ico (0 : ℝ) L, MeromorphicSolutionAt q p (T t) (Y t)) :
    EndGerm (fun t => T t) Y L (T L) := by
  obtain ⟨e,rfl,r,hr,had,ord⟩ := row ha
  obtain ⟨hA,hB,hC⟩ := coeffs p ord
  have dt := detour (T := T) pos iso ch hA hB hC
    ⟨{z | ordinary e.equation z.1 z.2},ordNear ord,
      fun t ht _ ay ey o => ode (sol t ht) ay ey o⟩
  rcases dt with ext|⟨c,hc,δ,F,cont,start,stop,⟨M,bound⟩,chain,eq,away,back⟩
  · exact endOfExt (Ico_mem_nhdsLT pos) ext
  dsimp only at start stop eq
  have bv : BoundedVariationOn δ (Ico c L) := by
    apply ne_of_lt
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M))
    apply iSup_le
    rintro ⟨n,x,m,h⟩
    simp only [edist_dist]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    exact ENNReal.ofReal_le_ofReal (bound n x m (h 0).1 (h n).2.le)
  have lim : Tendsto δ (𝓝[<] L) (𝓝 (T L)) := by
    rw [← stop]
    exact (cont L (right_mem_Icc.mpr hc.2.le)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT hc.2) Ico_subset_Icc_self))
  have init := sol c ⟨hc.1.le,hc.2⟩
  rw [← start] at init eq
  obtain ⟨f,hf,ef⟩ := terminal hr had hd hc.2 chain
    (changeRep init (chain.2 c (left_mem_Ico.mpr hc.2)).1 eq.symm) lim bv away
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp (merNear hf)
  exact ⟨f,hf,back R hR f (fun _ hz => h hz) ef⟩


lemma incoming (hd : ¬ Direct q p) (ha : γ b ∈ base q)
    (ch : MerChain (Ico 0 b) γ Y)
    (sol : ∀ t ∈ Ico (0 : ℝ) b, MeromorphicSolutionAt q p (γ t) (Y t))
    (hc : c ∈ Ico (0 : ℝ) b) (v : ℂ)
    (aff : ∀ t ∈ Icc c b, γ t = γ c + (t-c) • v) :
    EndGerm γ Y b (γ b) := by
  by_cases hv : v = 0
  · have eq (t) (ht : t ∈ Icc c b) : γ t = γ c := by simp [aff t ht,hv]
    have sub : Ico c b ⊆ Ico 0 b := Ico_subset_Ico_left hc.1
    have m := (ch.2 c hc).1
    have k : MerChain (Ico c b) γ (fun _ => Y c) :=
      ⟨ch.1.mono sub,fun t ht => ⟨by rw [eq t (Ico_subset_Icc_self ht)]; exact m,
        Eventually.of_forall fun _ => .rfl⟩⟩
    refine ⟨Y c,by rw [eq b (right_mem_Icc.mpr hc.2.le)]; exact m,?_⟩
    filter_upwards [Ico_mem_nhdsLT hc.2] with t ht
    exact merIdentity isPreconnected_Ico k (restrictChain ch sub) (left_mem_Ico.mpr hc.2) .rfl t ht
  let d := ‖v‖
  have dp : 0 < d := norm_pos_iff.mpr hv
  let L := (b-c)*d
  have lp : 0 < L := mul_pos (sub_pos.mpr hc.2) dp
  let T := fun z : ℂ => γ c + z * (v / (d : ℂ))
  have iso : Isometry T := by
    apply Isometry.of_dist_eq
    intro z w
    have u : ‖v / (d : ℂ)‖ = 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp]
      exact div_self dp.ne'
    simp only [T,dist_eq_norm,add_sub_add_left_eq_sub,← sub_mul,norm_mul,u,mul_one]
  let φ := fun x : ℝ => c + x/d
  have left (x) (hx : 0 ≤ x) : c ≤ φ x := le_add_of_nonneg_right (div_nonneg hx dp.le)
  have right (x) (hx : x < L) : φ x < b :=
    (lt_sub_iff_add_lt'.mp ((div_lt_iff₀ dp).mpr hx))
  have sub : MapsTo φ (Ico 0 L) (Ico 0 b) :=
    fun x h => ⟨hc.1.trans (left x h.1),right x h.2⟩
  have path (x : ℝ) (hx : φ x ∈ Icc c b) : γ (φ x) = T x := by
    rw [aff _ hx]
    simp only [φ,T,add_sub_cancel_left,Complex.real_smul,Complex.ofReal_div]
    ring
  have pe (x) (hx : x ∈ Ico (0 : ℝ) L) := path x ⟨left x hx.1,(right x hx.2).le⟩
  have inv (t : ℝ) : φ ((t-c)*d) = t := by simp [φ,dp.ne']
  have endeq : γ b = T L := by
    have eb : φ L = b := inv b
    simpa only [eb] using path L (eb.symm ▸ right_mem_Icc.mpr hc.2.le : φ L ∈ Icc c b)
  have k := reparamChain (φ := φ) ch (by unfold φ; fun_prop) sub
  have k' : MerChain (Ico 0 L) (fun t => T t) (Y ∘ φ) := by
    refine ⟨k.1.congr (fun t ht => (pe t ht).symm),fun t ht => ⟨?_,?_⟩⟩
    · dsimp only; rw [← pe t ht]; exact (k.2 t ht).1
    filter_upwards [self_mem_nhdsWithin,(k.2 t ht).2] with u hu h
    rw [← pe u hu]; exact h
  rw [endeq] at ha
  obtain ⟨f,hf,ef⟩ := segment lp iso hd ha k' (fun t ht => by
    rw [← pe t ht]; exact sol _ (sub ht))
  refine ⟨f,endeq.symm ▸ hf,?_⟩
  have lim : Tendsto (fun t => (t-c)*d) (𝓝[<] b) (𝓝[<] L) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Continuous (fun t : ℝ => (t-c)*d) by fun_prop).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right ht c) dp
  filter_upwards [lim.eventually ef,Ico_mem_nhdsLT hc.2] with t h ht
  have ex := path ((t-c)*d) (by rw [inv];exact Ico_subset_Icc_self ht)
  rw [inv] at ex
  simpa only [Function.comp_apply,inv,← ex] using h


variable {y : ℂ → ℂ}
def Reach (γ : ℝ → ℂ) (y : ℂ → ℂ) (t : ℝ) :=
  ∃ F, MerChain (Icc 0 t) γ F ∧ F 0 =ᶠ[𝓝[≠] (γ 0)] y

lemma append (hc : 0 ≤ c) (hcb : c ≤ b) (hg : ContinuousOn γ (Icc 0 b))
    (ch : MerChain (Icc 0 c) γ Y) (hy : Y 0 =ᶠ[𝓝[≠] (γ 0)] y)
    {f : ℂ → ℂ} (hf : ∀ t ∈ Icc c b, MeromorphicAt f (γ t))
    (eq : f =ᶠ[𝓝[≠] (γ c)] Y c) : Reach γ y b := by
  have l : MerChain (Icc 0 b ∩ Iic c) γ Y :=
    restrictChain ch (fun _ h => ⟨h.1.1,h.2⟩)
  have r : MerChain (Icc 0 b ∩ Ici c) γ (fun _ => f) :=
    ⟨hg.mono inter_subset_left,fun t ht => ⟨hf t ⟨ht.2,ht.1.2⟩,Eventually.of_forall fun _ => .rfl⟩⟩
  exact ⟨_,glueChain l r (fun _ => eq.symm),by simpa only [if_pos hc] using hy⟩

lemma advance (hg : ContinuousOn γ (Icc 0 1)) (hb : b ∈ Ico (0 : ℝ) 1)
    (h : Reach γ y b) : ∃ u ∈ Icc (0 : ℝ) 1, Reach γ y u ∧ b < u := by
  obtain ⟨F,ch,init⟩ := h
  have inc : Icc (0 : ℝ) 1 ∈ 𝓝[≥] b :=
    inter_mem (mem_of_superset self_mem_nhdsWithin (Ici_subset_Ici.mpr hb.1))
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hb.2))
  have ev := (hg b (Ico_subset_Icc_self hb)).eventually
    (merNear (ch.2 b (right_mem_Icc.mpr hb.1)).1)
  obtain ⟨u,bu,sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (inter_mem inc (ev.filter_mono (nhdsWithin_le_of_mem inc)))
  have hu := (sub (right_mem_Icc.mpr bu.le)).1
  exact ⟨u,hu,append hb.1 bu.le (hg.mono (Icc_subset_Icc_right hu.2)) ch init
    (fun _ ht => (sub ht).2) .rfl,bu⟩

lemma assemble (pos : 0 < b) (hg : ContinuousOn γ (Ico 0 b))
    (h : ∀ t ∈ Ico (0 : ℝ) b, ∃ u, t < u ∧ Reach γ y u) :
    ∃ Y, MerChain (Ico 0 b) γ Y ∧ Y 0 =ᶠ[𝓝[≠] (γ 0)] y := by
  have ex : ∀ t ∈ Ico (0 : ℝ) b, ∃ u F, t < u ∧ MerChain (Icc 0 u) γ F ∧
      F 0 =ᶠ[𝓝[≠] (γ 0)] y := by
    intro t ht
    obtain ⟨u,hu,F,ch,init⟩ := h t ht
    exact ⟨u,F,hu,ch,init⟩
  choose! u F hu ch init using ex
  refine ⟨fun t => F t t, ⟨hg,fun t ht => ⟨(ch t ht).2 t ⟨ht.1,(hu t ht).le⟩ |>.1,?_⟩⟩,
    init 0 (left_mem_Ico.mpr pos)⟩
  have sub : 𝓝[Ico 0 b] t ≤ 𝓝[Icc 0 (u t)] t := by
    apply nhdsWithin_le_of_mem
    exact inter_mem (mem_of_superset self_mem_nhdsWithin Ico_subset_Ici_self)
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hu t ht)))
  filter_upwards [self_mem_nhdsWithin,sub self_mem_nhdsWithin,
    ((ch t ht).2 t ⟨ht.1,(hu t ht).le⟩).2.filter_mono sub] with v hv hv' he
  apply he.trans
  exact merIdentity (s := Icc 0 v) isPreconnected_Icc
    (restrictChain (ch t ht) (Icc_subset_Icc_right hv'.2))
    (restrictChain (ch v hv) (Icc_subset_Icc_right (hu v hv).le))
    (left_mem_Icc.mpr hv.1) ((init t ht).trans (init v hv).symm) v (right_mem_Icc.mpr hv.1)

lemma finish (pos : 0 < b) (hg : ContinuousOn γ (Icc 0 b))
    (ch : MerChain (Ico 0 b) γ Y) (init : Y 0 =ᶠ[𝓝[≠] (γ 0)] y)
    (ext : EndGerm γ Y b (γ b)) : Reach γ y b := by
  obtain ⟨f,hf,eq⟩ := ext
  have m := (hg b (right_mem_Icc.mpr pos.le)).eventually (merNear hf)
  have inc : Ico 0 b ∈ 𝓝[<] b := Ico_mem_nhdsLT pos
  obtain ⟨t,tb,sub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem inc (eq.and (m.filter_mono (nhdsWithin_le_of_mem
      (mem_of_superset inc Ico_subset_Icc_self)))))
  have h := sub (left_mem_Ico.mpr tb)
  refine append h.1.1 tb.le hg
    (restrictChain ch (fun _ hx => ⟨hx.1,hx.2.trans_lt tb⟩)) init (f := f) ?_ h.2.1
  intro z hz
  rcases hz.2.eq_or_lt with rfl|lt
  · exact hf
  exact (sub ⟨hz.1,lt⟩).2.2

end Polygon
open Polygon

theorem polygonContinuation : Spec.polygonContinuation := by
  intro q p γ y hy hg hm poly
  by_cases hd : Direct q p
  · exact directCase hd hy hg hm
  let S := {t ∈ Icc (0 : ℝ) 1 | Reach γ y t}
  have zero : (0 : ℝ) ∈ S := by
    refine ⟨left_mem_Icc.mpr zero_le_one,fun _ => y,⟨hg.mono (Icc_subset_Icc_right zero_le_one),
      fun t ht => ⟨?_,Eventually.of_forall fun _ => .rfl⟩⟩,.rfl⟩
    rw [le_antisymm ht.2 ht.1]
    exact hy.1.meromorphicAt
  have ne : S.Nonempty := ⟨0,zero⟩
  have ub : (1 : ℝ) ∈ upperBounds S := fun _ h => h.1.2
  have bd : BddAbove S := ⟨1,ub⟩
  let b := sSup S
  have le : b ≤ 1 := csSup_le ne ub
  obtain ⟨u,hu,ru,pu⟩ := advance hg (left_mem_Ico.mpr zero_lt_one) zero.2
  have pos : 0 < b := pu.trans_le (le_csSup bd (show u ∈ S from ⟨hu,ru⟩))
  have sub : Icc 0 b ⊆ Icc 0 1 := Icc_subset_Icc_right le
  obtain ⟨Y,ch,init⟩ := assemble (y := y) pos (hg.mono (Ico_subset_Icc_self.trans sub))
    (fun _ ht => by
      obtain ⟨t,ht',lt⟩ := exists_lt_of_lt_csSup ne ht.2
      exact ⟨t,lt,ht'.2⟩)
  have z := left_mem_Ico.mpr pos
  have s0 := changeRep (show MeromorphicSolutionAt q p (γ 0) y from
    ⟨hy.2.self_of_nhds.1.1,hy.1.meromorphicAt,hy.2.filter_mono nhdsWithin_le_nhds⟩)
    (ch.2 0 z).1 init.symm
  obtain ⟨c,hc,v,aff⟩ := poly b ⟨pos,le⟩
  have ext := incoming hd (hm (sub (right_mem_Icc.mpr pos.le))) ch
    (fun t ht => propagate isPreconnected_Ico ch z s0 t ht (hm (sub (Ico_subset_Icc_self ht))))
    hc v aff
  have reach := finish pos (hg.mono sub) ch init ext
  rcases le.eq_or_lt with eq|lt
  · exact eq ▸ reach
  obtain ⟨t,ht,rt,bt⟩ := advance hg ⟨pos.le,lt⟩ reach
  exact False.elim (bt.not_ge (le_csSup bd (show t ∈ S from ⟨ht,rt⟩)))

end JointExpansions.AN14.Painleve

