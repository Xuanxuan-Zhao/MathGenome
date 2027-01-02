import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NoNeck
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleTree
open HarmonicDisk Geometry BubbleBase BubbleScale Extrinsic
open MapEnergy (energyIntegral)
attribute [local instance] baseMeas
local instance borelM (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M N : Manifold} {h : RiemannianMetric N}

lemma simultaneous {X Y : Type} [Zero Y] (T : Finset X) (P : X → (ℕ → ℕ) → Y → Prop)
    (step : ∀ x ∈ T, ∀ φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ a, ∀ θ, StrictMono θ → P x (φ ∘ ψ ∘ θ) a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : X → Y, ∀ x ∈ T, ∀ θ, StrictMono θ → P x (φ ∘ θ) (A x) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,0,by simp⟩
  | @insert x T hx ih =>
    obtain ⟨φ,hφ,A,hA⟩ := ih (fun y hy => step y (Finset.mem_insert_of_mem hy))
    obtain ⟨ψ,hψ,a,ha⟩ := step x (by simp) φ hφ
    refine ⟨φ ∘ ψ,hφ.comp hψ,Function.update A x a,?_⟩
    intro y hy θ hθ
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [Function.update_self]
      exact ha θ hθ
    · rw [Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy))]
      exact hA y hy (ψ ∘ θ) (hψ.comp hθ)

lemma smooth_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {u : ℕ → E → N} {v : E → N} (H : SmoothLimit U u v)
    {φ : ℕ → ℕ} (hp : StrictMono φ) : SmoothLimit U (u ∘ φ) v := by
  obtain ⟨n,e,he,hi,hd,hj⟩ := H
  exact ⟨n,e,he,hi,hd,fun K hK hk k => fun _ ht => hp.tendsto_atTop.eventually (hj K hK hk k _ ht)⟩

lemma values {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {u : ℕ → E → N} {v : E → N} (H : SmoothLimit U u v)
    {x : E} (hx : x ∈ U) : Tendsto (fun j => u j x) atTop (𝓝 (v x)) := by
  obtain ⟨n,e,he,hi,hd,hj⟩ := H
  apply hi.isInducing.tendsto_nhds_iff.mpr
  have ht := (hj {x} (singleton_subset_iff.mpr hx) isCompact_singleton 0).tendsto_at (mem_singleton x)
  have hd' := ((continuousMultilinearCurryFin0 ℝ E (Ambient n)).continuous.tendsto _).comp ht
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using hd'

variable {u : ℕ → Plane → N} {x : Plane} {R α δ ε : ℝ} {B : ℝ≥0∞}
  {μ ν : Measure Plane} {ρ r : ℕ → ℝ} {c : ℕ → Plane} {v : Plane → N} {S : Set Plane}

lemma parent_sub (hp : Parent h u x R B μ) {φ : ℕ → ℕ} (hf : StrictMono φ) :
    Parent h (u ∘ φ) x R B μ :=
  ⟨hp.1,hp.2.1,hp.2.2.1,hf.tendsto_atTop.eventually hp.2.2.2.1,
    fun t ht hz => (hp.2.2.2.2 t ht hz).comp hf.tendsto_atTop⟩

lemma limits (H : Scales h u x R α δ ρ r c) :
    Tendsto c atTop (𝓝 x) ∧ Tendsto r atTop (𝓝 0) := by
  have ht : Tendsto (fun j => ρ j / 2) atTop (𝓝 0) := by simpa using H.shrink.div_const 2
  exact ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun j => mem_closedBall.mp (H.center j)) ht),
    squeeze_zero (fun j => (H.pos j).2.2.1.le) (fun j => (H.pos j).2.2.2.le) ht⟩

lemma conservation (hp : Parent h u x R B μ) (H : Scales h u x R α δ ρ r c)
    (D : Child h (fun j => zoom (u j) (c j) (r j)) ε α δ B v S ν)
    (G : Neck h u x c r) : ν univ = ENNReal.ofReal α := by
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt D.bound (lt_top_iff_ne_top.mpr hp.2.1)⟩
  have slow := H.slow 1 one_pos
  simp only [one_mul] at slow
  have aux (K : Set Plane) (hk : IsCompact K) :
      ∃ U, K ⊆ U ∧ Tendsto (fun j => mass h (u j) (aff (c j) (r j) '' U)) atTop (𝓝 (ν U)) ∧
        ∀ᶠ j in atTop, aff (c j) (r j) '' U ⊆ ball x (ρ j) := by
    obtain ⟨U,hi,ho,hk',_,hz⟩ := continuity_neighborhood ν hk isOpen_univ (subset_univ K)
    refine ⟨U,hi,(D.weak U ho.measurableSet hk' hz).congr' ?_,?_⟩
    · filter_upwards [hp.2.2.2.1,H.exhaust _ hk'] with j hj ht
      exact zoom_mass h (H.pos j).2.2.1 hj.1 ho.measurableSet
        (fun _ hy => H.inner j (H.into j (ht (subset_closure hy))))
    · filter_upwards [H.exhaust _ hk'] with j ht
      exact image_subset_iff.mpr (fun _ hy => H.into j (ht (subset_closure hy)))
  apply le_antisymm
  · by_contra! bad
    obtain ⟨K,_,hk,hl⟩ := MeasurableSet.univ.exists_lt_isCompact bad
    obtain ⟨U,hi,ht,he⟩ := aux K hk
    exact (hl.trans_le (measure_mono hi)).not_ge
      (le_of_tendsto_of_tendsto ht slow (he.mono fun j hj => mass_mono h _ hj))
  · suffices ∀ᶠ q : ℝ in 𝓝[>] 0, ENNReal.ofReal α ≤ ν univ + ENNReal.ofReal q by
      simpa using ge_of_tendsto ((tendsto_const_nhds (x := ν univ)).add
        (ENNReal.tendsto_ofReal (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds))) this
    filter_upwards [self_mem_nhdsWithin] with q hq
    obtain ⟨s,L,hs,_,hg⟩ := G q hq
    obtain ⟨U,hi,ht,_⟩ := aux _ (isCompact_closedBall (0 : Plane) L)
    refine le_trans (le_of_tendsto_of_tendsto slow
      (ht.add (tendsto_const_nhds (x := ENNReal.ofReal q))) ?_) (add_le_add (measure_mono (subset_univ U)) le_rfl)
    filter_upwards [hg,H.shrink.eventually (gt_mem_nhds hs)] with j hj hr
    have hi' := image_mono (f := aff (c j) (r j)) (ball_subset_closedBall.trans hi)
    rw [aff_ball _ (H.pos j).2.2.1,mul_comm (r j)] at hi'
    simp only [aff,smul_zero,add_zero] at hi'
    refine le_trans (mass_mono h _ (show ball x (ρ j) ⊆ aff (c j) (r j) '' U ∪
      (closedBall x s \ ball (c j) (L * r j)) from ?_)) ?_
    · intro y hy
      exact or_iff_not_imp_left.mpr fun hn => ⟨ball_subset_closedBall
        (ball_subset_ball (le_of_lt hr) hy),fun hb => hn (hi' hb)⟩
    · exact le_trans (lintegral_union_le _ _ _) (add_le_add le_rfl hj.1)

lemma embedded [CompactSpace N] {n : ℕ} {e : N → Ambient n}
    (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e x))
    (h : RiemannianMetric N) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b q, 0 < q → distance h a b < ENNReal.ofReal q →
      dist (e a) (e b) ≤ C*q := by
  obtain ⟨C,hC,hc⟩ := comparison N h n e he hi
  refine ⟨C,hC,?_⟩
  intro a b q hq hab
  simp only [distance,iInf_lt_iff] at hab
  obtain ⟨γ,hγ,rfl,rfl,hL⟩ := hab
  have hd : ContDiffOn ℝ 1 (e ∘ γ) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn hγ)
  rw [dist_comm,← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*q),
    ← edist_dist,edist_eq_enorm_sub,ENNReal.ofReal_mul hC.le]
  refine le_trans (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hd zero_le_one)
    (le_trans ?_ (mul_le_mul_right hL.le (ENNReal.ofReal C)))
  unfold length
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have de := mfderiv_comp_mfderivWithin t ((he _).mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt (by simp))
    (uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_Icc zero_lt_one) t ht)
  rw [mfderivWithin_eq_fderivWithin] at de
  have eq : derivWithin (e ∘ γ) (Icc 0 1) t = mvfderiv N.model e (γ t) (velocity γ Geometry.unitInterval t) := DFunLike.congr_fun de (1 : ℝ)
  rw [eq,← ofReal_norm,
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal (hc _ (velocity γ Geometry.unitInterval t)).1

def Trace (u : ℕ → Plane → N) (x : Plane) (a : N) : Prop :=
  ∃ f : Plane → N, ContinuousAt f x ∧ f x = a ∧
    ∀ᶠ y in 𝓝[≠] x, Tendsto (fun j => u j y) atTop (𝓝 (f y))

lemma trace_sub {a : N} (ht : Trace u x a) {φ : ℕ → ℕ} (hf : StrictMono φ) :
    Trace (u ∘ φ) x a := by
  obtain ⟨f,hh,he,ht⟩ := ht
  exact ⟨f,hh,he,ht.mono fun _ hy => hy.comp hf.tendsto_atTop⟩

lemma away {X : Type} [TopologicalSpace X] [T1Space X] {S : Set X} (hs : S.Finite) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, y ∉ S := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((hs.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds
      (show x ∈ (S \ {x})ᶜ by simp))] with y hy hn
  exact fun h => hn ⟨h,hy⟩

lemma matching [CompactSpace N] (hε : 0 < ε) {a : N} {w : Plane → N}
    (ht : Trace u x a) (H : Scales h u x R α δ ρ r c)
    (D : Child h (fun j => zoom (u j) (c j) (r j)) ε α δ B v S ν)
    (G : Neck h u x c r) (hw : FlatHarmonic h w univ)
    (heq : ∀ z, z ≠ 0 → w z = v (invChart z)) : w 0 = a := by
  obtain ⟨f,hf,rfl,ht⟩ := ht
  obtain ⟨n,e,he,hi,hd,_⟩ := D.smooth
  obtain ⟨C,hC,hb⟩ := embedded he hd h
  apply hi.injective
  by_contra hn
  have dp := dist_pos.mpr (Ne.symm hn)
  obtain ⟨q,hq,hlt⟩ := exists_between (div_pos dp hC)
  have hlt' := (lt_div_iff₀ hC).mp hlt
  rw [mul_comm] at hlt'
  obtain ⟨s,L,hs,hL,hg⟩ := G (q/2) (by positivity)
  have h1 := (he.continuous.continuousAt.comp hf).tendsto.dist
    (tendsto_const_nhds (x := e (w 0)))
  obtain ⟨y,hy,hyx,hfy,hdy⟩ := (show ∀ᶠ y in 𝓝[≠] x, y ∈ ball x s ∧ y ≠ x ∧
      Tendsto (fun j => u j y) atTop (𝓝 (f y)) ∧ C*q < dist (e (f y)) (e (w 0)) from
    (show ∀ᶠ y in 𝓝[≠] x, y ∈ ball x s from mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hs)).and
      ((show ∀ᶠ y in 𝓝[≠] x, y ≠ x from self_mem_nhdsWithin).and (ht.and
        ((h1.eventually (lt_mem_nhds hlt')).filter_mono nhdsWithin_le_nhds)))).exists
  have h2 := (tendsto_const_nhds (x := e (f y))).dist
    ((he.continuous.comp (continuousOn_univ.mp hw.1.continuousOn)).tendsto 0)
  have hl : 0 < L := by linarith
  obtain ⟨z,hz,hz0,hdz⟩ := (show ∀ᶠ z in 𝓝[≠] (0 : Plane), z ∈ ball 0 (1/L) ∧ z ≠ 0 ∧
      C*q < dist (e (f y)) (e (w z)) from
    (show ∀ᶠ z in 𝓝[≠] (0 : Plane), z ∈ ball 0 (1/L) from
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity : 0 < 1/L))).and ((show ∀ᶠ z in 𝓝[≠] (0 : Plane), z ≠ 0 from self_mem_nhdsWithin).and
        ((h2.eventually (lt_mem_nhds hdy)).filter_mono nhdsWithin_le_nhds))).exists
  have hz' : L < ‖invChart z‖ := by
    rw [← dist_zero_right,inv_eq,EuclideanGeometry.dist_inversion_center,one_pow,
      lt_div_iff₀ (dist_pos.mpr hz0),mul_comm]
    exact (lt_div_iff₀ hl).mp (mem_ball.mp hz)
  have hnot : invChart z ∈ Sᶜ := by
    rw [D.atoms]
    exact not_le.mpr ((D.outside _ (hL.trans hz')).trans_lt
      (ENNReal.ofReal_pos.mpr hε))
  rw [heq z hz0] at hdz
  have h3 := ((he.continuous.tendsto _).comp hfy).dist
    ((he.continuous.tendsto _).comp (values D.smooth hnot))
  have ⟨hc,hr⟩ := limits H
  have hm : Tendsto (fun j => c j + r j • invChart z) atTop (𝓝 x) := by
    simpa using hc.add (hr.smul_const (invChart z))
  have hlr : Tendsto (fun j => L * r j) atTop (𝓝 0) := by simpa using hr.const_mul L
  obtain ⟨j,hj,hdj,hin,hout⟩ := (hg.and ((h3.eventually (lt_mem_nhds hdz)).and
    ((hm.eventually (ball_mem_nhds x hs)).and
      (hlr.eventually_lt
        ((tendsto_const_nhds (x := y)).dist hc) (dist_pos.mpr hyx))))).exists
  have hzout : c j + r j • invChart z ∉ ball (c j) (L*r j) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (H.pos j).2.2.1.le,
      mul_comm L]
    exact not_lt.mpr (mul_le_mul_of_nonneg_left hz'.le (H.pos j).2.2.1.le)
  exact hdj.not_ge (hb _ _ q hq ((hj.2 y ⟨ball_subset_closedBall hy,not_lt.mpr hout.le⟩ _
    ⟨ball_subset_closedBall hin,hzout⟩).trans_lt (ENNReal.ofReal_lt_ofReal_iff hq |>.mpr (by linarith))))

def Accounts (h : RiemannianMetric N) (m : ℝ≥0∞) (A : Multiset (Plane → N)) : Prop :=
  total h A = m ∧ ∀ w ∈ A, Sphere h w ∧ ∃ x y, w x ≠ w y

lemma combine {m n : ℝ≥0∞} {A D : Multiset (Plane → N)}
    (ha : Accounts h m A) (hd : Accounts h n D) : Accounts h (m+n) (A+D) := by
  constructor
  · rw [← ha.1,← hd.1]
    simp [total]
  · intro w hw
    exact (Multiset.mem_add.mp hw).elim (ha.2 w) (hd.2 w)

lemma aggregate {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X)
    {T : Finset X} {A : X → Multiset (Plane → N)} (ha : ∀ x ∈ T, Accounts h (μ {x}) (A x)) :
    Accounts h (μ T) (∑ x ∈ T, A x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Accounts,total]
  | @insert x T hx ih =>
    rw [Finset.sum_insert hx,← sum_measure_singleton,Finset.sum_insert hx,sum_measure_singleton]
    exact combine (ha x (by simp)) (ih fun y hy => ha y (Finset.mem_insert_of_mem hy))

lemma single (hv : Sphere h v) : Accounts h (mass h v univ) (record v) := by
  classical
  unfold record
  split
  · rename_i hn
    simp [Accounts,total,hv,hn]
  · rename_i hn
    push Not at hn
    have he : v = fun _ => v 0 := funext fun x => hn x 0
    rw [he]
    have hz (i : Fin 2) (x : Plane) : partialMap (fun _ => v 0) i x = 0 := by
      unfold partialMap
      rw [mfderiv_const]
      rfl
    simp [Accounts,total,mass,density,hz]

lemma diffuse (D : Child h u ε α δ B v S ν) :
    ν univ = mass h v univ + ν S := by
  rw [← measure_add_measure_compl D.finite.measurableSet,add_comm,
    D.diffuse _ D.finite.measurableSet.compl disjoint_compl_left]
  congr 1
  unfold mass
  have he : Sᶜ =ᵐ[volume] (univ : Set Plane) := by
    filter_upwards [ae_iff.mpr (show volume {x | ¬ x ∉ S} = 0 by simpa using D.finite.countable.measure_zero volume)] with x hx
    exact propext (iff_of_true hx (mem_univ _))
  rw [Measure.restrict_congr_set he]

lemma next_parent [CompactSpace N] (hp : Parent h u x R B μ)
    (H : Scales h u x R α δ ρ r c)
    (D : Child h (fun j => zoom (u j) (c j) (r j)) ε α δ B v S ν)
    (y : Plane) :
    Parent h (fun j => zoom (u j) (c j) (r j)) y 1 B ν := by
  refine ⟨one_pos,hp.2.1,D.bound,?_,?_⟩
  · filter_upwards [hp.2.2.2.1,H.exhaust _ (isCompact_closedBall y 1)] with j hj he
    have hi : MapsTo (aff (c j) (r j)) (ball y 1) (ball x R) :=
      fun _ hz => H.inner j (H.into j (he (ball_subset_closedBall hz)))
    refine ⟨zoom_flat h (H.radius j) hj.1 isOpen_ball hi,?_⟩
    rw [zoom_mass h (H.radius j) hj.1 measurableSet_ball hi]
    exact (mass_mono h _ hi.image_subset).trans hj.2
  · intro t _ hz
    exact D.weak _ measurableSet_ball ((isCompact_closedBall y t).of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall) hz

def NeckLaw (h : RiemannianMetric N) (ε δ : ℝ) : Prop :=
  ∀ (u : ℕ → Plane → N) x R B μ, Parent h u x R B μ →
    ∀ α : ℝ, ε ≤ α → μ {x} = ENNReal.ofReal α →
    ∀ ρ r c v S ν, Scales h u x R α δ ρ r c →
      Child h (fun j => zoom (u j) (c j) (r j)) ε α δ B v S ν → Neck h u x c r

lemma atom_real {m : ℝ≥0∞} (hf : m ≠ ⊤) (he : ENNReal.ofReal ε ≤ m) (hε : 0 < ε) :
    ε ≤ m.toReal := by
  simpa [hε.le] using ENNReal.toReal_mono hf he

set_option maxHeartbeats 1000000 in
lemma grow [CompactSpace N] (plane : PlaneCase h ε) (hε : 0 < ε) (hd : 0 < δ)
    (he : δ < ε / 4) (law : NeckLaw h ε δ) (k : ℕ) {a : N}
    (hp : Parent h u x R B μ) (ht : Trace u x a)
    (ha : ε ≤ α) (hm : μ {x} = ENNReal.ofReal α) (hk : α ≤ k * δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A, ∀ θ : ℕ → ℕ, StrictMono θ →
      Accounts h (μ {x}) A ∧ Branch h (u ∘ φ ∘ θ) x a A := by
  classical
  induction k generalizing u x R μ α a with
  | zero => simp only [Nat.cast_zero,zero_mul] at hk; linarith
  | succ k ih =>
    obtain ⟨φ,ρ,r,c,v,S,ν,hφ,H,D⟩ := BubbleScale.extract N h ε δ plane hd he u x R B μ hp α ha hm
    let b := fun j => zoom (u (φ j)) (c j) (r j)
    have hp' := parent_sub hp hφ
    have G := law _ _ _ _ _ hp' α ha hm _ _ _ _ _ _ H D
    obtain ⟨hv,w,hw,hi⟩ := D.sphere
    have hmatch := matching hε (trace_sub ht hφ) H D G hw hi
    let T := D.finite.toFinset
    have hT : (↑T : Set Plane) = S := D.finite.coe_toFinset
    let P := fun y (σ : ℕ → ℕ) A => Accounts h (ν {y}) A ∧ Branch h (b ∘ σ) y (v y) A
    have step : ∀ y ∈ T, ∀ σ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ A, ∀ θ, StrictMono θ → P y (σ ∘ ψ ∘ θ) A := by
      intro y hy σ hσ
      have hfy := ne_top_of_le_ne_top hp.2.1 ((measure_mono (subset_univ {y})).trans D.bound)
      have hyS : y ∈ S := hT ▸ (show y ∈ (↑T : Set Plane) from hy)
      rw [D.atoms] at hyS
      have hl := atom_real hfy hyS hε
      have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (D.drop y)
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ α - δ)] at hu
      have tr : Trace b y (v y) := ⟨v,(continuousOn_univ.mp hv.1.continuousOn).continuousAt,
        rfl,(away D.finite y).mono fun _ hz => values D.smooth hz⟩
      rw [Nat.cast_succ,add_mul,one_mul] at hk
      exact ih (parent_sub (next_parent hp' H D y) hσ) (trace_sub tr hσ) hl
        (ENNReal.ofReal_toReal hfy).symm (by linarith)
    obtain ⟨ψ,hψ,A,hA⟩ := simultaneous T P step
    refine ⟨φ ∘ ψ,hφ.comp hψ,record v + ∑ y ∈ T, A y,?_⟩
    intro θ hθ
    constructor
    · rw [hm,← conservation hp' H D G,diffuse D,← hT]
      exact combine (single D.sphere) (aggregate ν (fun y hy => (hA y hy θ hθ).1))
    · let σ := ψ ∘ θ
      have hσ := hψ.comp hθ
      have H' := H.subseq hσ
      refine Branch.node (T := T) (A := A) (v := v) (w := w)
        (limits H').1 H'.radius (limits H').2 ?_ hv hw hi hmatch ?_
        (fun y hy => (hA y hy θ hθ).2)
      · rw [hT]
        exact smooth_sub D.smooth hσ
      · intro q hq
        obtain ⟨s,L,hs,hL,hg⟩ := G q hq
        exact ⟨s,L,hs,hL,hσ.tendsto_atTop.eventually hg⟩

section Surface
variable {g : RiemannianMetric M} {P : ChartPartition M} {f : ℕ → M → N}
  {m : Measure M} {p : M} {C : ConformalChart g}

lemma chart_parent (hc : Closed M) (hn : M.dim = 2) (hf : B ≠ ⊤)
    (hu : ∀ j, MapEnergy.harmonic g h (f j) ∧ energyIntegral g h (f j) P univ ≤ B)
    (hb : m univ ≤ B)
    (hw : ∀ U, MeasurableSet U → IsCompact (closure U) → m (frontier U) = 0 →
      Tendsto (fun j => energyIntegral g h (f j) P U) atTop (𝓝 (m U)))
    (hs : p ∈ C.e.source) (hz : C.e p = 0) (hr : 0 < R) (hi : closedBall 0 R ⊆ C.e.target) :
    ∃ μ, Parent h (fun j => f j ∘ C.e.symm) 0 R B μ ∧ μ {0} = m {p} := by
  let : CompactSpace M := hc.1
  let μ := (m.restrict C.e.source).map C.e
  have ha : AEMeasurable C.e (m.restrict C.e.source) :=
    C.e.continuousOn.aemeasurable C.e.open_source.measurableSet
  have eq (U : Set Plane) (hm : MeasurableSet U) (ht : U ⊆ C.e.target) :
      μ U = m (C.e.symm '' U) := by
    unfold μ
    rw [Measure.map_apply_of_aemeasurable ha hm,C.e.symm_image_eq_source_inter_preimage ht,
      Measure.restrict_apply' C.e.open_source.measurableSet,inter_comm]
  have en (j) (t : ℝ) (ht : ball 0 t ⊆ C.e.target) :
      energyIntegral g h (f j) P (C.e.symm '' ball 0 t) =
        mass h (f j ∘ C.e.symm) (ball 0 t) := by
    rw [C.energy_change hn h hc P (C.e.isOpen_image_symm_of_subset_target isOpen_ball ht).measurableSet
      (image_subset_iff.mpr fun _ hy => C.e.map_target (ht hy))
      (fun y _ => ((hu j).1.1 y).mdifferentiableAt (by simp)),
      show C.e '' (C.e.symm '' ball 0 t) = ball 0 t from
        C.e.toPartialEquiv.image_symm_image_of_subset_target ht]
  refine ⟨μ,⟨hr,hf,?_,?_,?_⟩,?_⟩
  · unfold μ
    rw [Measure.map_apply_of_aemeasurable ha MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans hb
  · apply Eventually.of_forall
    intro j
    have ht := ball_subset_closedBall.trans hi
    have H := C.flat_chart hn h (hu j).1
    refine ⟨⟨H.1.mono ht,fun _ hy => H.2 _ (ht hy)⟩,?_⟩
    rw [← en j R ht]
    exact (energy_mono h g P _ (subset_univ _)).trans (hu j).2
  · intro t ht hnull
    let U := ball (0 : Plane) t
    have hk : IsCompact (closure U) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
    have hcl : closure U ⊆ C.e.target :=
      closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall ht.2.le).trans hi)
    have hU : U ⊆ C.e.target := subset_closure.trans hcl
    have ho := C.e.isOpen_image_symm_of_subset_target isOpen_ball hU
    have sub : closure (C.e.symm '' U) ⊆ C.e.symm '' closure U :=
      closure_minimal (image_mono subset_closure)
        (hk.image_of_continuousOn (C.e.continuousOn_symm.mono hcl)).isClosed
    have hv : m (frontier (C.e.symm '' U)) = 0 := by
      rw [eq _ isClosed_frontier.measurableSet (frontier_subset_closure.trans hcl)] at hnull
      apply measure_mono_null _ hnull
      rw [ho.frontier_eq,(isOpen_ball : IsOpen U).frontier_eq]
      rintro y ⟨hy,hn'⟩
      obtain ⟨z,hz',rfl⟩ := sub hy
      exact ⟨z,⟨hz',fun h => hn' (mem_image_of_mem _ h)⟩,rfl⟩
    rw [eq _ measurableSet_ball hU]
    exact (hw _ ho.measurableSet isClosed_closure.isCompact hv).congr'
      (Eventually.of_forall fun j => en j t hU)
  · have h0 : (0 : Plane) ∈ C.e.target := hz ▸ C.e.map_source hs
    rw [eq _ (measurableSet_singleton _) (singleton_subset_iff.mpr h0),image_singleton,
      ← hz,C.e.left_inv hs]

lemma surface_trace {S : Set M} (hs : S.Finite) {v : M → N}
    (hv : Continuous v)
    (hsmooth : ∀ a : M, let e := extChartAt M.model a
      SmoothLimit (e.target ∩ e.symm ⁻¹' Sᶜ) (fun j => f j ∘ e.symm) (v ∘ e.symm))
    (hp : p ∈ C.e.source) (hz : C.e p = 0) :
    Trace (fun j => f j ∘ C.e.symm) 0 (v p) := by
  have ht : (0 : Plane) ∈ C.e.target := hz ▸ C.e.map_source hp
  have he : C.e.symm 0 = p := by rw [← hz,C.e.left_inv hp]
  refine ⟨v ∘ C.e.symm,hv.continuousAt.comp
    (C.e.continuousOn_symm.continuousAt (C.e.open_target.mem_nhds ht)),congrArg v he,?_⟩
  filter_upwards [away (hs.image C.e) 0,mem_nhdsWithin_of_mem_nhds
    (C.e.open_target.mem_nhds ht)] with z hz' htz
  let y := C.e.symm z
  have hy : y ∉ S := fun hh => hz' ⟨y,hh,C.e.right_inv htz⟩
  let e := extChartAt M.model y
  have hy' : y ∈ e.source := mem_extChartAt_source _
  have ht' := values (hsmooth y) (x := e y)
    ⟨e.map_source hy',show e.symm (e y) ∉ S by rwa [e.left_inv hy']⟩
  change Tendsto (fun j => f j (e.symm (e y))) atTop (𝓝 (v (e.symm (e y)))) at ht'
  rw [e.left_inv hy'] at ht'
  exact ht'
end Surface

set_option maxHeartbeats 1200000 in
theorem bubbleTree : result := by
  classical
  refine ⟨harmonicRemoval,?_⟩
  intro N _ h M hc hn g P u B hf hu
  let : CompactSpace M := hc.1
  obtain ⟨_,ε,_,hε,_,surface,plane⟩ := BubbleBase.extract N h
  obtain ⟨d,hd,neck⟩ := BubbleScale.noNeck N h
  obtain ⟨δ,hδ,hupp⟩ := exists_between (lt_min hd (show 0 < ε/4 by positivity))
  obtain ⟨hδd,hδε⟩ := lt_min_iff.mp hupp
  have law : NeckLaw h ε δ := neck ε δ hδ hδd hδε
  obtain ⟨φ,v,S,hφ,hv,_,hsmooth,hS,m,hb,hat,hw,hdif⟩ :=
    surface M hc hn g P u B hf hu
  let T := hS.toFinset
  have hT : (↑T : Set M) = S := hS.coe_toFinset
  let Q := fun (p : M) (σ : ℕ → ℕ) A =>
    Accounts h (m {p}) A ∧ ∃ e, InChart g p e ∧
      Branch h (fun j => u (φ (σ j)) ∘ e.symm) 0 (v p) A
  have step : ∀ p ∈ T, ∀ σ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ A, ∀ θ, StrictMono θ → Q p (σ ∘ ψ ∘ θ) A := by
    intro p hp σ hσ
    obtain ⟨C,R,hr,hs,hz,hi,_⟩ := small_chart hc hn g (x := p) (V := univ) univ_mem
    obtain ⟨μ,hparent,heq⟩ := chart_parent hc hn hf (fun j => hu (φ j)) hb hw hs hz hr hi
    have tr := surface_trace (f := u ∘ φ) hS hv.1.continuous hsmooth hs hz
    have ha : p ∈ S := hT ▸ (show p ∈ (↑T : Set M) from hp)
    rw [hat] at ha
    have hfin := ne_top_of_le_ne_top hf ((measure_mono (subset_univ {p})).trans hb)
    have hl := atom_real hfin ha hε
    obtain ⟨k,hk⟩ := exists_nat_ge ((m {p}).toReal / δ)
    obtain ⟨ψ,hψ,A,hA⟩ := grow plane hε hδ hδε law k (parent_sub hparent hσ)
      (trace_sub tr hσ) hl (heq.trans (ENNReal.ofReal_toReal hfin).symm)
      ((div_le_iff₀ hδ).mp hk)
    refine ⟨ψ,hψ,A,?_⟩
    intro θ hθ
    obtain ⟨ha',hb'⟩ := hA θ hθ
    rw [heq] at ha'
    exact ⟨ha',C.e,⟨hs,hz,C.forward,C.back,fun x hx =>
      ⟨C.scale x,C.positive x hx,C.metric x hx⟩⟩,hb'⟩
  obtain ⟨ψ,hψ,A,hA⟩ := simultaneous T Q step
  have hparts := aggregate m (T := T) (A := A) (h := h) (fun p hp => (hA p hp id strictMono_id).1)
  refine ⟨φ ∘ ψ,v,T,A,hφ.comp hψ,hv,?_,fun p hp => (hA p hp id strictMono_id).2,hparts.2,?_⟩
  · intro a
    rw [hT]
    exact smooth_sub (hsmooth a) hψ
  · have eq : m univ = energyIntegral g h v P univ + total h (∑ p ∈ T, A p) := by
      rw [hparts.1,hT,← measure_add_measure_compl hS.measurableSet,add_comm,
        hdif _ hS.measurableSet.compl disjoint_compl_left]
      have he := energy_congr h hn g P hS (v := v) (w := v) (fun _ _ => rfl) univ
      rw [univ_inter] at he
      rw [he]
    rw [← eq]
    exact (hw univ MeasurableSet.univ isClosed_closure.isCompact
      (by simp)).comp hψ.tendsto_atTop

end IndexGeometry.GEO12.BubbleTree
