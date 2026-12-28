import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelUpperBall
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace JointTopology.Cancellation.BallCorrection
open HandleData FramedFilling Set Filter Topology Metric
open scoped ContDiff
set_option maxHeartbeats 800000

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem trackRegular (f : ℝ × E → F) (g : F → E)
    (dim : Module.finrank ℝ E = Module.finrank ℝ F)
    {K : Set E} {x : E} (hx : x ∈ K) (hu : UniqueDiffWithinAt ℝ K x)
    (hf : ContDiffAt ℝ ∞ f (1,x)) (hg : ContDiffAt ℝ ∞ g (f (1,x)))
    (he : ∀ y ∈ K, g (f (1,y)) = y) :
    (fderiv ℝ (fun p => (p.1,f p)) (1,x)).IsInvertible := by
  have d := (hf.differentiableAt (by simp)).hasFDerivAt
  have c := (hg.differentiableAt (by simp)).hasFDerivAt.comp x
    (d.comp x (hasFDerivAt_prodMk_right (1 : ℝ) x))
  have eq := hu.eq c.hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜 := ℝ) x).hasFDerivWithinAt.congr_of_eventuallyEq
      (eventually_mem_nhdsWithin.mono he) (he x hx))
  rw [(hasFDerivAt_fst.prodMk d).fderiv]
  let A := (ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ f (1,x))
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨t,v⟩ h
    have ht : t = 0 := congrArg Prod.fst h
    subst t
    have hv : fderiv ℝ f (1,x) (0,v) = 0 := congrArg Prod.snd h
    have e : fderiv ℝ g (f (1,x)) (fderiv ℝ f (1,x) (0,v)) = v := DFunLike.congr_fun eq v
    rw [hv,map_zero] at e
    exact Prod.ext rfl e.symm
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) (by simp [Module.finrank_prod,dim])).mp inj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩

omit [FiniteDimensional ℝ F] in
private theorem nearInverse {K : Set E} (hk : IsCompact K) (f : E → F)
    (hi : InjOn f K) (hd : ∀ x ∈ K, ContDiffAt ℝ ∞ f x ∧ (fderiv ℝ f x).IsInvertible) :
    ∃ (U : Set E) (g : F → E), IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ContDiffAt ℝ ∞ f x →
        g (f x) = x ∧ ContDiffAt ℝ ∞ g (f x) ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  obtain ⟨V,ho,hs,hj⟩ := hi.exists_isOpen_superset hk
    (fun x hx => (hd x hx).1.continuousAt) (by
      intro x hx
      obtain ⟨h,⟨L,e⟩⟩ := hd x hx
      have d : HasFDerivAt f (L : E →L[ℝ] F) x :=
        e.symm ▸ (h.differentiableAt (by simp)).hasFDerivAt
      let j := h.toOpenPartialHomeomorph f d (by simp)
      exact ⟨j.source,j.open_source.mem_nhds
        (h.mem_toOpenPartialHomeomorph_source d (by simp)),j.injOn⟩)
  let g := Function.invFunOn f V
  have inv (x) (hx : x ∈ V) : g (f x) = x := hj.leftInvOn_invFunOn hx
  refine ⟨V ∩ interior {x | (fderiv ℝ f x).IsInvertible},g,ho.inter isOpen_interior,?_,?_⟩
  · intro x hx
    obtain ⟨h,d⟩ := hd x hx
    exact ⟨hs hx,mem_interior_iff_mem_nhds.mpr
      ((h.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.eventually d.eventually_nhds)⟩
  rintro x ⟨hx,hi'⟩ h
  have hi'' := interior_subset hi'
  obtain ⟨L,e⟩ := show (fderiv ℝ f x).IsInvertible from hi''
  have d : HasFDerivAt f (L : E →L[ℝ] F) x :=
    e.symm ▸ (h.differentiableAt (by simp)).hasFDerivAt
  have h' := h.hasStrictFDerivAt' d (by simp)
  refine ⟨inv x hx,(h.to_localInverse d (by simp)).congr_of_eventuallyEq
    (h'.localInverse_unique (g := g) ((ho.eventually_mem hx).mono inv)),?_⟩
  rw [← h'.map_nhds_eq_of_equiv, eventually_map]
  filter_upwards [ho.eventually_mem hx] with z hz using congrArg f (inv z hz)
end

private theorem inside {Y : Type} [TopologicalSpace Y] {A B : Set Y} (ha : IsPreconnected A)
    (hb : IsClosed B) (h : (A ∩ B).Nonempty) (hd : ∀ x ∈ A, x ∉ frontier B) :
    A ⊆ B := by
  have i (x) (hx : x ∈ A) (hy : x ∈ B) : x ∈ interior B := by
    by_contra hn
    exact hd x hx ⟨subset_closure hy,hn⟩
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hb'⟩ := h
  obtain ⟨z,_,hz,hz'⟩ := ha (interior B) Bᶜ isOpen_interior hb.isOpen_compl
    (fun a ha => or_iff_not_imp_right.mpr fun b => i a ha (not_not.mp b))
    ⟨y,hy,i y hy hb'⟩ ⟨x,hx,hn⟩
  exact hz' (interior_subset hz)

variable {k q : ℕ} [NeZero k] [NeZero q] {r : DRound.Rounding} {w : CancelData.Width}
local notation "X" => V (k+1)
local notation "Z" => V q
local notation "Y" => Radial.Space k

private theorem sameImage (T : Balls k q r w) (z : Z) (hz : ‖z‖ < 1/3)
    (f : X → Y) (hc : ContinuousOn f (closedBall 0 1))
    (hi : InjOn f (closedBall 0 1)) (he : ∀ v, ‖v‖ = 1 → f v = T.toBall z v)
    (h0 : f 0 = T.toBall z 0)
    (hop : ∀ v, ‖v‖ < 1 → f v ∈ interior (f '' closedBall 0 1)) :
    f '' closedBall 0 1 = CancelData.B r w z := by
  let B : Set Y := CancelData.B r w z
  let D : Set X := closedBall 0 1
  have mem (v : X) : v ∈ D ↔ ‖v‖ ≤ 1 := by simp [D]
  have op (v : X) : v ∈ ball (0 : X) 1 ↔ ‖v‖ < 1 := by simp
  have ct : ContinuousOn (T.toBall z) D := by
    intro v hv
    exact ((T.forward z hz v ((mem v).mp hv)).2.2.1.continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have eq : T.toBall z '' D = B := by
    apply Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact (T.forward z hz v ((mem v).mp hv)).1
    · intro x hx
      obtain ⟨a,b,_⟩ := T.backward z hz x hx
      exact ⟨_,(mem _).mpr a,b⟩
  have cb : IsClosed B := eq ▸ ((isCompact_closedBall _ _).image_of_continuousOn ct).isClosed
  have co := (convex_ball (0 : X) 1).isPreconnected
  have oz : (0 : X) ∈ ball (0 : X) 1 := by simp
  have dz := ball_subset_closedBall oz
  have incl : f '' ball 0 1 ⊆ B := by
    apply inside (co.image f (hc.mono ball_subset_closedBall)) cb
      ⟨f 0,⟨0,oz,rfl⟩,h0.symm ▸ (T.forward z hz 0 ((mem _).mp dz)).1⟩
    rintro _ ⟨v,hv,rfl⟩ hf
    obtain ⟨u,hu,eu⟩ := show f v ∈ T.toBall z '' D from eq.symm ▸
      (show f v ∈ B from cb.closure_eq ▸ hf.1)
    have su := (T.forward z hz u ((mem _).mp hu)).2.2.2.mpr (eu.symm ▸ hf)
    exact ((op _).mp hv).ne ((hi (ball_subset_closedBall hv) hu
      (eu.symm.trans (he u su).symm)).symm ▸ su)
  apply Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    rcases ((mem _).mp hv).eq_or_lt with e|l
    · rw [he _ e]
      exact (T.forward z hz v e.le).1
    exact incl ⟨_,(op _).mpr l,rfl⟩
  · have cf := ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed
    have rev : T.toBall z '' ball 0 1 ⊆ f '' D := by
      apply inside (co.image _ (ct.mono ball_subset_closedBall)) cf
        ⟨_,⟨0,oz,rfl⟩,⟨0,dz,h0⟩⟩
      rintro _ ⟨v,hv,rfl⟩ hf
      obtain ⟨u,hu,eu⟩ := show T.toBall z v ∈ f '' D from cf.closure_eq ▸ hf.1
      rcases ((mem _).mp hu).eq_or_lt with e|l
      · rw [he u e] at eu
        have a := (T.forward z hz u e.le).2.2.2.mp e
        exact ((op _).mp hv).ne ((T.forward z hz v ((op _).mp hv).le).2.2.2.mpr (eu ▸ a))
      exact hf.2 (eu ▸ hop u l)
    rw [show CancelData.B r w z = T.toBall z '' D from eq.symm]
    rintro _ ⟨v,hv,rfl⟩
    rcases ((mem _).mp hv).eq_or_lt with e|l
    · exact ⟨v,hv,he v e⟩
    exact rev ⟨_,(op _).mpr l,rfl⟩

private def corr (T : Balls k q r w) (p : ℝ × Z × X) : Y :=
  let v := ‖p.2.2‖⁻¹ • p.2.2
  T.toBall p.2.1 (p.1 • p.2.2) + Real.smoothTransition (2*‖p.2.2‖-1) •
    (T.toBall p.2.1 v - T.toBall p.2.1 (p.1 • v))

private theorem fixed (T : Balls k q r w) (t : ℝ) (z : Z) (v : X) (hv : ‖v‖ = 1) :
    corr T (t,z,v) = T.toBall z v := by
  simp [corr,hv,Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2-1 by norm_num)]

private theorem smooth (T : Balls k q r w) (t : ℝ) (z : Z) (v : X)
    (hz : ‖z‖ < 1/3) (ht : ‖t‖ ≤ 1) (hv : ‖t • v‖ ≤ 1) :
    ContDiffAt ℝ ∞ (corr T) (t,z,v) := by
  let p := (t,z,v)
  have a : ContDiffAt ℝ ∞ (@Prod.fst ℝ (Z × X)) p := contDiffAt_fst
  have b : ContDiffAt ℝ ∞ (fun y : ℝ × Z × X => y.2.1) p := contDiffAt_snd.fst
  have c : ContDiffAt ℝ ∞ (fun y : ℝ × Z × X => y.2.2) p := contDiffAt_snd.snd
  have main := (T.forward z hz _ hv).2.2.1.comp p (b.prodMk (a.smul c))
  by_cases h : v = 0
  · apply main.congr_of_eventuallyEq
    filter_upwards [c.continuousAt.norm.eventually (gt_mem_nhds
      (show ‖p.2.2‖ < (1:ℝ)/2 by simp [p,h]))] with y hy
    change ‖y.2.2‖ < (1:ℝ)/2 at hy
    simp [corr,Real.smoothTransition.zero_of_nonpos (show 2*‖y.2.2‖-1 ≤ 0 by linarith)]
  have n := c.norm ℝ h
  have u := (n.inv (norm_ne_zero_iff.mpr h)).smul c
  have e : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have l : ‖t • ‖v‖⁻¹ • v‖ ≤ 1 := by rw [norm_smul,e,mul_one]; exact ht
  exact main.add ((Real.smoothTransition.contDiff.contDiffAt.comp p
    ((contDiffAt_const.mul n).sub contDiffAt_const)).smul
      (((T.forward z hz _ e.le).2.2.1.comp p (b.prodMk u)).sub
        ((T.forward z hz _ l).2.2.1.comp p (b.prodMk (a.smul u)))))

private def track (T : Balls k q r w) (p : ℝ × Z × X) : ℝ × Z × Y :=
  (p.1,p.2.1,corr T p)

private theorem base (T : Balls k q r w) (z : Z) (v : X) :
    track T (1,z,v) = (1,z,T.toBall z v) := by simp [track,corr]

set_option maxHeartbeats 400000 in
private theorem tube (T : Balls k q r w) (ρ : ℝ) (hρ : ρ < 1/3) :
    ∃ (a : Set ℝ) (O : Set (ℝ × Z × X)) (g : ℝ × Z × Y → ℝ × Z × X), IsOpen a ∧ 1 ∈ a ∧ IsOpen O ∧
      (∀ t ∈ a, ∀ z : Z, ‖z‖ < ρ → ∀ v : X, ‖v‖ ≤ 1 → (t,z,v) ∈ O) ∧
      ∀ (t : ℝ), t ∈ a → ‖t‖ ≤ 1 → ∀ z : Z, ‖z‖ < ρ → ∀ v : X, ‖t • v‖ ≤ 1 →
        (t,z,v) ∈ O →
        g (track T (t,z,v)) = (t,z,v) ∧ ContDiffAt ℝ ∞ g (track T (t,z,v)) ∧
          ∀ᶠ y in 𝓝 (track T (t,z,v)), track T (g y) = y := by
  let K := closedBall (0 : Z) ρ ×ˢ closedBall (0 : X) 1
  let C := {(1:ℝ)} ×ˢ K
  let G := fun p : Z × Y => (p.1,T.inv p.1 p.2)
  let F := fun p : ℝ × Z × X => (p.2.1,corr T p)
  have zlt {z : Z} (hz : z ∈ closedBall 0 ρ) : ‖z‖ < 1/3 :=
    lt_of_le_of_lt (by simpa using hz) hρ
  have left (p) (hp : p ∈ K) : G (F (1,p)) = p := by
    rcases p with ⟨z,v⟩
    have hv : ‖v‖ ≤ 1 := by simpa using hp.2
    simp [F,G,corr,(T.forward z (zlt hp.1) v hv).2.1]
  have inj : InjOn (track T) C := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩ ⟨s,y⟩ ⟨hs,hy⟩ e
    obtain rfl : t = 1 := ht
    obtain rfl : s = 1 := hs
    have eq : F (1,x) = F (1,y) := congrArg Prod.snd e
    exact Prod.ext rfl ((left x hx).symm.trans ((congrArg G eq).trans (left y hy)))
  have hd : ∀ p ∈ C, ContDiffAt ℝ ∞ (track T) p ∧ (fderiv ℝ (track T) p).IsInvertible := by
    rintro ⟨t,z,v⟩ ⟨ht,hz,hv⟩
    obtain rfl : t = 1 := ht
    have hv' : ‖v‖ ≤ 1 := by simpa using hv
    have hf : ContDiffAt ℝ ∞ F (1,z,v) := contDiffAt_snd.fst.prodMk
      (smooth T 1 z v (zlt hz) (by simp) (by simpa using hv'))
    have hg : ContDiffAt ℝ ∞ G (F (1,z,v)) := by
      rw [show F (1,z,v) = (z,T.toBall z v) from congrArg Prod.snd (base T z v)]
      exact contDiffAt_fst.prodMk (T.backward z (zlt hz) _ (T.forward z (zlt hz) v hv').1).2.2
    have ud : UniqueDiffOn ℝ (closedBall (0:X) 1) :=
      uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)⟩
    have uz : UniqueDiffOn ℝ (ball (0:Z) (1/3)) := isOpen_ball.uniqueDiffOn
    have hm : (z,v) ∈ ball (0:Z) (1/3) ×ˢ closedBall (0:X) 1 := ⟨by simpa using zlt hz,hv⟩
    have hu := (uz.prod ud) (z,v) hm
    refine ⟨contDiffAt_fst.prodMk hf,trackRegular F G (by simp [Radial.Space,Module.finrank_prod])
      hm hu hf hg ?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    have ha' : ‖a‖ < 1/3 := by simpa using ha
    have hb' : ‖b‖ ≤ 1 := by simpa using hb
    simp [G,F,corr,(T.forward a ha' b hb').2.1]
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨V,g,ho,hs,hi⟩ := nearInverse (isCompact_singleton.prod hk) (track T) inj hd
  obtain ⟨a,b,oa,_,sa,sb,sub⟩ := generalized_tube_lemma isCompact_singleton hk ho hs
  refine ⟨a,V,g,oa,sa rfl,ho,fun t ta z hz v h => sub ⟨ta,sb ⟨by simpa using hz.le,by simpa using h⟩⟩,?_⟩
  intro t ta ht z hz v hv h
  exact hi _ h
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (smooth T t z v (hz.trans hρ) ht hv)))

private def cutoff (a b : ℝ) (z : Z) :=
  Real.smoothTransition ((b^2-‖z‖^2)/(b^2-a^2))

section
omit [NeZero q]
private theorem cutSmooth (a b : ℝ) : ContDiff ℝ ∞ (cutoff (q := q) a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _)

private theorem cutOne {a b : ℝ} (ha : 0 < a) (hb : a < b) (z : Z) (hz : ‖z‖ ≤ a) :
    cutoff a b z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by nlinarith : 0 < b^2-a^2)]
  nlinarith [norm_nonneg z]

private theorem cutZero {a b : ℝ} (ha : 0 < a) (hb : a < b) (z : Z) (hz : b ≤ ‖z‖) :
    cutoff a b z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith)

private theorem chooseScale {a : Set ℝ} (oa : IsOpen a) (ma : (1:ℝ) ∈ a)
    {ρ c : ℝ} (hp : 0 < ρ) (hc : ρ < c) :
    ∃ t : Z → ℝ, ContDiff ℝ ∞ t ∧ (∀ z, t z ∈ a ∧ ‖t z‖ ≤ 1) ∧
      (∀ z, ‖z‖ < ρ → ‖t z‖ < 1) ∧ (∀ z, c ≤ ‖z‖ → t z = 1) := by
  obtain ⟨ε,pe,sub⟩ := Metric.mem_nhds_iff.mp (oa.mem_nhds ma)
  let d := min (ε/2) (1/2)
  have pd : 0 < d := by unfold d; positivity
  have dl : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have du : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨fun z => 1 - d * cutoff ρ c z,contDiff_const.sub (contDiff_const.mul
    (cutSmooth _ _)),?_,?_,?_⟩
  · intro z
    have l : 0 ≤ d * cutoff ρ c z := mul_nonneg pd.le (Real.smoothTransition.nonneg _)
    have u : d * cutoff ρ c z ≤ d := mul_le_of_le_one_right pd.le (Real.smoothTransition.le_one _)
    constructor
    · apply sub
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  · intro z hz
    dsimp only
    rw [cutOne hp hc z hz.le, mul_one,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  · intro z hz
    dsimp only
    rw [cutZero hp hc z hz,mul_zero,sub_zero]
end
private theorem replaceBalls (T : Balls k q r w) (ρ : ℝ) (hρ : ρ < 1/3)
    (hpos : 0 < ρ) :
    ∃ (T' : Balls k q r w) (U : Set (Z × X)) (W : Set (Z × Y)),
      (∀ z : Z, ‖z‖ < ρ → ∀ v : X, ‖v‖ = 1 → T'.toBall z v = T.toBall z v) ∧
      IsOpen U ∧ IsOpen W ∧
      (∀ z : Z, ‖z‖ < ρ → ∀ v : X, ‖v‖ ≤ 1 → (z,v) ∈ U) ∧
      (∀ z : Z, ‖z‖ < ρ → ∀ x ∈ CancelData.B r w z, (z,x) ∈ W) ∧
      ContDiffOn ℝ ∞ (Function.uncurry T'.toBall) U ∧
      ContDiffOn ℝ ∞ (Function.uncurry T'.inv) W := by
  obtain ⟨b,hb,hb'⟩ := exists_between hρ
  obtain ⟨c,hc,cb⟩ := exists_between hb
  obtain ⟨d,cd,db⟩ := exists_between cb
  obtain ⟨a,O,g,oa,ma,oo,inc,reg⟩ := tube T b hb'
  obtain ⟨t,st,ta,shrink,full⟩ := chooseScale (q := q) oa ma hpos hc
  let f := fun z v => corr T (t z,z,v)
  let j := fun z x => (g (t z,z,x)).2.2
  let J := fun z x => T.inv z x + cutoff c d z • (j z x - T.inv z x)
  have mul (z : Z) (v : X) (hv : ‖v‖ ≤ 1) : ‖t z • v‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (ta z).2
  have sf (z : Z) (hz : ‖z‖ < 1/3) (v : X) (hv : ‖t z • v‖ ≤ 1) :
      ContDiffAt ℝ ∞ (Function.uncurry f) (z,v) :=
    (smooth T _ z v hz (ta z).2 hv).comp (f := fun p : Z × X => (t p.1,p)) (z,v)
      ((st.contDiffAt.comp (z,v) contDiffAt_fst).prodMk contDiffAt_id)
  have loc (z : Z) (hz : ‖z‖ < b) (v : X) (hv : ‖v‖ ≤ 1) :=
    reg _ (ta z).1 (ta z).2 z hz v (mul z v hv) (inc _ (ta z).1 z hz v hv)
  have li (z : Z) (hz : ‖z‖ < b) (v : X) (hv : ‖v‖ ≤ 1) : j z (f z v) = v :=
    congrArg (fun p : ℝ × Z × X => p.2.2) (loc z hz v hv).1
  have sj (z : Z) (hz : ‖z‖ < b) (v : X) (hv : ‖t z • v‖ ≤ 1)
      (ho : (t z,z,v) ∈ O) : ContDiffAt ℝ ∞ (Function.uncurry j) (z,f z v) :=
    ((reg _ (ta z).1 (ta z).2 z hz v hv ho).2.1.comp (f := fun p : Z × Y => (t p.1,p)) (z,f z v)
      ((st.contDiffAt.comp (z,f z v) contDiffAt_fst).prodMk contDiffAt_id)).snd.snd
  have right (z : Z) (hz : ‖z‖ < b) (v : X) (hv : ‖v‖ ≤ 1) :
      ∀ᶠ p : Z × Y in 𝓝 (z,f z v), f p.1 (j p.1 p.2) = p.2 := by
    have ct : ContinuousAt (fun p : Z × Y => (t p.1,p)) (z,f z v) :=
      (st.continuous.continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_id
    filter_upwards [ct.eventually (loc z hz v hv).2.2] with p he
    change track T (g (t p.1,p)) = (t p.1,p) at he
    have eg : g (t p.1,p) = (t p.1,p.1,j p.1 p.2) := Prod.ext
      (congrArg (@Prod.fst ℝ (Z × Y)) he)
      (Prod.ext (congrArg (fun y : ℝ × Z × Y => y.2.1) he) rfl)
    rw [eg] at he
    exact congrArg (fun y : ℝ × Z × Y => y.2.2) he
  have im (z : Z) (hz : ‖z‖ < b) : f z '' closedBall 0 1 = CancelData.B r w z := by
    have m (v : X) (hv : v ∈ closedBall (0:X) 1) : ‖v‖ ≤ 1 := by simpa using hv
    apply sameImage T z (hz.trans hb') (f z) _ _ (fixed T (t z) z) (by simp [f,corr])
    · intro v hv
      have h := inc _ (ta z).1 z hz v hv.le
      have e : ContinuousAt (fun x => (z,x)) (f z v) :=
        continuousAt_const.prodMk_nhds continuousAt_id
      have cj : ContinuousAt (j z) (f z v) :=
        (sj z hz v (mul z v hv.le) h).continuousAt.comp e
      have l : j z (f z v) ∈ ball (0:X) 1 := by rw [li z hz v hv.le]; simpa using hv
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [e.eventually (right z hz v hv.le),cj.eventually (isOpen_ball.eventually_mem l)]
        with x hx hx' using ⟨_,ball_subset_closedBall hx',hx⟩
    · intro v hv
      exact ((sf z (hz.trans hb') v (mul z v (m v hv))).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    · intro v hv u hu e
      exact (li z hz v (m v hv)).symm.trans ((congrArg (j z) e).trans (li z hz u (m u hu)))
  have old (z : Z) (hz : c ≤ ‖z‖) (v : X) : f z v = T.toBall z v := by
    simp [f,full z hz,corr]
  have img (z : Z) (hz : ‖z‖ < 1/3) : f z '' closedBall 0 1 = CancelData.B r w z := by
    by_cases h : ‖z‖ < b
    · exact im z h
    have e := old z (cb.le.trans (le_of_not_gt h))
    apply Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      rw [e]
      exact (T.forward z hz v (by simpa using hv)).1
    · intro x hx
      obtain ⟨hv,he,_⟩ := T.backward z hz x hx
      exact ⟨_,by simpa using hv,(e _).trans he⟩
  have cp := hpos.trans hc
  have left (z : Z) (hz : ‖z‖ < 1/3) (v : X) (hv : ‖v‖ ≤ 1) : J z (f z v) = v := by
    by_cases h : ‖z‖ < b
    · by_cases l : ‖z‖ ≤ c
      · simp [J,cutOne cp cd z l,li z h v hv]
      have e : T.inv z (f z v) = v := by
        rw [old z (le_of_not_ge l)]
        exact (T.forward z hz v hv).2.1
      simp [J,li z h v hv,e]
    · have l := le_of_not_gt h
      simp [J,cutZero cp cd z (db.le.trans l),old z (cb.le.trans l),(T.forward z hz v hv).2.1]
  have sJ (z : Z) (hz : ‖z‖ < 1/3) (x : Y) (hx : x ∈ CancelData.B r w z) :
      ContDiffAt ℝ ∞ (Function.uncurry J) (z,x) := by
    have o := (T.backward z hz x hx).2.2
    by_cases h : ‖z‖ < b
    · rw [← im z h] at hx
      obtain ⟨v,hv,rfl⟩ := hx
      have l : ‖v‖ ≤ 1 := by simpa using hv
      have s := sj z h v (mul z v l) (inc _ (ta z).1 z h v l)
      exact o.add (((cutSmooth c d).contDiffAt.comp (z,f z v) contDiffAt_fst).smul (s.sub o))
    · apply o.congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.norm.eventually
        (lt_mem_nhds (show d < ‖(z,x).1‖ from db.trans_le (le_of_not_gt h)))] with p hp
      simp [Function.uncurry,J,cutZero cp cd p.1 (le_of_lt hp)]
  have wall (z : Z) (v : X) (h : ‖v‖ = 1) : f z v = T.toBall z v := fixed T (t z) z v h
  let R : Balls k q r w := {
    toBall := f
    inv := J
    forward := by
      intro z hz v hv
      refine ⟨?_,left z hz v hv,sf z hz v (mul z v hv),?_⟩
      · rw [← img z hz]
        exact ⟨v,by simpa using hv,rfl⟩
      constructor
      · intro h
        rw [wall z v h]
        exact (T.forward z hz v hv).2.2.2.mp h
      · intro h
        have mem : f z v ∈ CancelData.B r w z := by
          rw [← img z hz]
          exact ⟨v,by simpa using hv,rfl⟩
        obtain ⟨hu,eu,_⟩ := T.backward z hz _ mem
        have u := (T.forward z hz _ hu).2.2.2.mpr (eu.symm ▸ h)
        have e := left z hz _ hu
        rw [wall z _ u,eu,left z hz v hv] at e
        exact e ▸ u
    backward := by
      intro z hz x hx
      refine ⟨?_,?_,sJ z hz x hx⟩ <;> rw [← img z hz] at hx <;>
        obtain ⟨v,hv,rfl⟩ := hx <;> have h : ‖v‖ ≤ 1 := by simpa using hv
      · rwa [left z hz v h]
      · rw [left z hz v h] }
  let U := {p : Z × X | ‖p.1‖ < ρ ∧ ‖t p.1 • p.2‖ < 1 ∧ (t p.1,p) ∈ O}
  have ou : IsOpen U := (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt ((st.continuous.comp continuous_fst).smul continuous_snd).norm continuous_const).inter
      (oo.preimage ((st.continuous.comp continuous_fst).prodMk continuous_id)))
  have mu (z : Z) (hz : ‖z‖ < ρ) (v : X) (hv : ‖v‖ ≤ 1) : (z,v) ∈ U := by
    refine ⟨hz,?_,inc _ (ta z).1 z (hz.trans hb) v hv⟩
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt (shrink z hz)
  let W := interior {p : Z × Y | ContDiffAt ℝ ∞ (Function.uncurry J) p}
  refine ⟨R,U,W,fun z _ => wall z,ou,isOpen_interior,mu,?_,?_,?_⟩
  · intro z hz x hx
    have h := hz.trans hb
    rw [← im z h] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    have l : ‖v‖ ≤ 1 := by simpa using hv
    have sj' := sj z h v (mul z v l) (inc _ (ta z).1 z h v l)
    have m : (z,j z (f z v)) ∈ U := by rw [li z h v l]; exact mu z hz v l
    apply mem_interior_iff_mem_nhds.mpr
    have cont : ContinuousAt (fun p : Z × Y => (p.1,j p.1 p.2)) (z,f z v) :=
      continuousAt_fst.prodMk_nhds sj'.continuousAt
    filter_upwards [cont.eventually (ou.eventually_mem m),right z h v l] with p hu he
    have s := sj p.1 (lt_trans hu.1 hb) (j p.1 p.2) hu.2.1.le hu.2.2
    rw [he] at s
    apply s.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.norm.eventually
      (gt_mem_nhds (show ‖p.1‖ < c from lt_trans hu.1 hc))] with y hy
    simp [Function.uncurry,J,cutOne cp cd y.1 (le_of_lt hy)]
  · rintro ⟨z,v⟩ h
    exact (sf z (lt_trans h.1 hρ) v h.2.1.le).contDiffWithinAt
  · intro p hp
    have s : ContDiffAt ℝ ∞ (Function.uncurry J) p := by
      have e := interior_subset hp
      exact e
    exact s.contDiffWithinAt

end BallCorrection

universe u
theorem SignedModel.smoothBalls_conditional : SignedModel.smoothBallsType.{u} := by
  intro d k q hk hq A L M C D a N c S hS p
  exact BallCorrection.replaceBalls p.T p.ρ (p.rhoSmall.trans (by norm_num))
    (p.δ.property.1.trans p.margin)

end JointTopology.Cancellation

section
universe manual_level0
theorem _root_.«JointTopology».«Cancellation».«SignedModel».«smoothBalls» : _root_.«JointTopology».«Cancellation».«SignedModel».«smoothBallsType».{manual_level0} :=
  @_root_.«JointTopology».«Cancellation».«SignedModel».«smoothBalls_conditional».{manual_level0}
end
