import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRayTubes
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRayTubes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_8
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SliceStructures
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.SmoothExhaustion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace JointTopology.Erase
open SmoothManifolds ModelData MapData Set Filter Topology
open scoped ContDiff
noncomputable section
universe u

/- The profile is the identity for nonpositive t. For positive t its derivative
   is 1 - (1 + 1/t) exp(-1/t), strictly positive by the exponential inequality. -/
private def B (t : ℝ) := t - t * expNegInvGlue t

private lemma B_deriv (t : ℝ) : ∃ d : ℝ, 0 < d ∧ HasDerivAt B d t := by
  have h : HasDerivAt expNegInvGlue (t⁻¹ ^ 2 * expNegInvGlue t) t := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  refine ⟨_, ?_, (hasDerivAt_id' t).sub ((hasDerivAt_id' t).mul h)⟩
  rcases le_or_gt t 0 with ht|ht
  · simp [expNegInvGlue.zero_of_nonpos ht]
  rw [expNegInvGlue, ite_eq_right ht.not_ge, Real.exp_neg]
  have he := Real.add_one_lt_exp (inv_pos.mpr ht).ne'
  rw [show 1 * (Real.exp t⁻¹)⁻¹ + t * (t⁻¹ ^ 2 * (Real.exp t⁻¹)⁻¹) =
    (t⁻¹ + 1) / Real.exp t⁻¹ by field_simp; ring]
  exact sub_pos.mpr ((div_lt_one (Real.exp_pos _)).mpr he)

private lemma B_lt (t : ℝ) : B t < 1 := by
  unfold B
  rcases le_or_gt t 0 with ht|ht
  · rw [expNegInvGlue.zero_of_nonpos ht]; linarith
  rw [expNegInvGlue, ite_eq_right ht.not_ge]
  have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (neg_ne_zero.mpr (inv_pos.mpr ht).ne')) ht
  rw [mul_add, mul_neg, mul_inv_cancel₀ ht.ne'] at h
  linarith

section Compression
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def χ : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩

private def height (z : E) (s : ℝ) :=
  (1 - (χ (E := E)) z) * s + (χ (E := E)) z * ((B (4*s+3) - 3) / 4)

private def push (x : E × ℝ) := (x.1, height x.1 x.2)

private lemma smoothPush : ContDiff ℝ ∞ (push (E := E)) := by
  have hb : ContDiff ℝ ∞ B := contDiff_id.sub (contDiff_id.mul expNegInvGlue.contDiff)
  have hc : ContDiff ℝ ∞ (χ (E := E)) := (χ (E := E)).contDiff
  unfold push height
  fun_prop

private lemma positive (z : E) (s : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (height z) d s := by
  obtain ⟨d,hd,h⟩ := B_deriv (4*s+3)
  have h' := ((h.comp s (((hasDerivAt_id' s).const_mul 4).add_const 3)).sub_const 3).div_const 4
  refine ⟨_, ?_, ((hasDerivAt_id' s).const_mul (1 - (χ (E := E)) z)).add (h'.const_mul ((χ (E := E)) z))⟩
  have hz : 0 ≤ (χ (E := E)) z := (χ (E := E)).nonneg
  have hz' : (χ (E := E)) z ≤ 1 := (χ (E := E)).le_one
  by_cases he : (χ (E := E)) z = 0
  · simp [he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hz') zero_le_one) (by have := hz.lt_of_ne' he; positivity)

private lemma mono (z : E) : StrictMono (height z) := by
  apply strictMono_of_deriv_pos
  intro s
  obtain ⟨d,hd,h⟩ := positive z s
  rwa [h.deriv]

private lemma inject : Function.Injective (push (E := E)) := by
  rintro ⟨z,s⟩ ⟨w,t⟩ h
  obtain ⟨rfl,h'⟩ := Prod.mk.inj h
  exact Prod.ext rfl ((mono z).injective h')

private lemma fixed (x : E × ℝ) (h : x ∉ Metric.closedBall 0 2 ×ˢ Ici (-3/4 : ℝ)) :
    push x = x := by
  refine Prod.ext rfl ?_
  change height x.1 x.2 = x.2
  by_cases hz : x.1 ∈ Metric.closedBall (0 : E) 2
  · have hs : 4*x.2+3 ≤ 0 := by
      have : x.2 < -3/4 := lt_of_not_ge fun he => h ⟨hz,he⟩
      linarith
    unfold height B
    rw [expNegInvGlue.zero_of_nonpos hs]
    ring
  · have he : (χ (E := E)) x.1 = 0 := (χ (E := E)).zero_of_le_dist (le_of_not_ge (mt Metric.mem_closedBall.mpr hz))
    simp [height,he]

private lemma lower (z : E) (s : ℝ) (hs : -1 < s) : -1 < height z s := by
  have he := congrArg Prod.snd (fixed (z,-1) (fun h => by
    have : (-3/4 : ℝ) ≤ -1 := h.2
    norm_num at this))
  exact lt_of_eq_of_lt he.symm (mono z hs)

private lemma upper (z : E) (s : ℝ) (hz : z ∈ Metric.ball 0 1) : height z s < -1/2 := by
  have he : (χ (E := E)) z = 1 := (χ (E := E)).one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  rw [height,he]
  linarith [B_lt (4*s+3)]

private lemma localPush (x : E × ℝ) :
    ∃ e : OpenPartialHomeomorph (E × ℝ) (E × ℝ), (⇑e = push) ∧ x ∈ e.source ∧
      ContDiffAt ℝ ∞ e.symm (push x) := by
  let L := fderiv ℝ push x
  have hL : HasFDerivAt push L x := (smoothPush.differentiable (by simp) x).hasFDerivAt
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨z,t⟩ ht
    have hf : HasFDerivAt (fun y : E × ℝ => y.1) (ContinuousLinearMap.fst ℝ E ℝ) x :=
      (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
    have hz : z = 0 := by
      have he := congrArg (fun A : E × ℝ →L[ℝ] E => A (z,t)) (hf.unique hL.fst)
      change z = (L (z,t)).1 at he
      simpa [ht] using he
    subst z
    obtain ⟨d,hd,h⟩ := positive x.1 x.2
    have hv := hL.snd.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
    have he : (L (0,1)).2 = d := hv.unique h
    have ht' : t * d = 0 := by
      have heq := congrArg Prod.snd (map_smul L t (0,1))
      simp [Prod.smul_mk,ht,he] at heq
      simpa [he] using heq
    simp [(mul_eq_zero.mp ht').resolve_right hd.ne']
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have ha : HasFDerivAt push (A : E × ℝ →L[ℝ] E × ℝ) x := hL
  have hs : ContDiffAt ℝ ∞ push x := smoothPush.contDiffAt
  exact ⟨hs.toOpenPartialHomeomorph push ha (by simp),rfl,
    hs.mem_toOpenPartialHomeomorph_source ha (by simp), hs.to_localInverse ha (by simp)⟩

end Compression

open RayTubes
variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M} {P Q : Set M} {h : M → ℝ}

private def Germ (i j : M → ModelData.Euclidean m) (x : M) : Prop :=
  ∃ F : ModelData.Euclidean m → ModelData.Euclidean m,
    ContDiffAt ℝ ∞ F (i x) ∧ (F ∘ i) =ᶠ[𝓝 x] j

/- On an open coordinate image the inverse gives a single representative.
   At every nearby point it agrees with the given smooth germ. -/
private lemma extend {i j : M → ModelData.Euclidean m} {x : M} {V : Set M}
    (hv : V ∈ 𝓝 x) (hi : InjOn i V)
    (hg : ∀ᶠ y in 𝓝 x, map i (𝓝 y) = 𝓝 (i y) ∧ Germ i j y) :
    MapData.LocalCoordinateExtension ⊤ i j x := by
  let : Nonempty M := ⟨x⟩
  let F := j ∘ Function.invFunOn i V
  have he : F ∘ i =ᶠ[𝓝 x] j := by
    filter_upwards [hv] with y hy
    exact congrArg j (hi.leftInvOn_invFunOn hy)
  have hd : ∀ᶠ z in 𝓝 (i x), ContDiffAt ℝ ∞ F z := by
    rw [← hg.self_of_nhds.1, eventually_map]
    filter_upwards [hg, eventually_eventually_nhds.mpr he] with y hy hey
    obtain ⟨g,hg',he'⟩ := hy.2
    apply hg'.congr_of_eventuallyEq
    rw [← hy.1]
    exact eventually_map.mpr (Filter.EventuallyEq.trans hey he'.symm)
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hd
  exact ⟨U,ho,hx,F,fun z hz => (show ContDiffAt ℝ ∞ F z from hu hz).contDiffWithinAt,he⟩

private lemma coords (hb : IsBoundaryless S) (c : ModelData.ModelChart m a M)
    (hc : c ∈ S.smoothStructure.val) (x : M) (hx : x ∈ c.source) :
    map (fun y => (c y).val) (𝓝 x) = 𝓝 (c x).val := by
  have hi : (c x).val ∈ interior (ModelData.modelSet m a) := by
    by_contra hn
    have he : x ∈ boundary S := (intrinsicBoundary_iff_chart S c hc x hx).mpr
      ((mem_modelFace_iff_not_mem_interior (c x)).mpr hn)
    rw [hb] at he
    exact he
  change map (Subtype.val ∘ c) (𝓝 x) = _
  rw [← map_map,c.map_nhds_eq hx,map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr
    (mem_interior_iff_mem_nhds.mp hi)]

private lemma embedding (hb : IsBoundaryless S) (f : M → M) (inj : Function.Injective f)
    (hn : ∀ x, map f (𝓝 x) = 𝓝 (f x))
    (hs : ∀ x, ∀ c ∈ S.smoothStructure.val, ∀ d ∈ S.smoothStructure.val,
      x ∈ c.source → f x ∈ d.source →
      Germ (fun y => (c y).val) (fun y => (d (f y)).val) x ∧
      Germ (fun y => (d (f y)).val) (fun y => (c y).val) x) :
    IsSmoothEmbedding S S f ∧ IsOpen (range f) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hn x).le
  have ho : IsOpenEmbedding f := isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hc,inj,IsOpenMap.of_nhds_le fun x => (hn x).ge⟩
  have sm : IsSmooth S S f := by
    intro x
    refine ⟨hc.continuousAt,?_⟩
    intro c he d hd hx hy
    apply extend (c.open_source.mem_nhds hx) (fun _ h₁ _ h₂ h' => c.injOn h₁ h₂ (Subtype.ext h'))
    filter_upwards [c.open_source.mem_nhds hx,(d.open_source.preimage hc).mem_nhds hy] with y h₁ h₂
    exact ⟨coords hb c he y h₁,(hs y c he d hd h₁ h₂).1⟩
  refine ⟨⟨sm,inj,?_,ho.isEmbedding.toHomeomorph,fun _ => rfl⟩,ho.isOpen_range⟩
  intro x
  obtain ⟨c,he,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hy⟩ := S.smoothStructure.property.1.1 (f x)
  apply SliceStructures.immersion_of_coordinate_retraction S S f sm x c d he hd hx hy
  apply extend ((d.open_source.preimage hc).mem_nhds hy)
    (fun _ h₁ _ h₂ h' => inj (d.injOn h₁ h₂ (Subtype.ext h')))
  filter_upwards [c.open_source.mem_nhds hx,(d.open_source.preimage hc).mem_nhds hy] with y h₁ h₂
  refine ⟨?_,(hs y c he d hd h₁ h₂).2⟩
  change map ((fun z => (d z).val) ∘ f) (𝓝 y) = _
  rw [← map_map, hn, coords hb d hd _ h₂]

private lemma through {e : OpenPartialHomeomorph (Cylinder m) M} (he : SmoothChart S e)
    {u v : M → M} {x : M} (hu : ContinuousAt u x)
    (hx : u x ∈ e.target) (hy : v x ∈ e.target)
    {H : Cylinder m → Cylinder m} (hs : ContDiffAt ℝ ∞ H (e.symm (u x)))
    (hr : ∀ᶠ y in 𝓝 x, H (e.symm (u y)) = e.symm (v y))
    (c : ModelData.ModelChart m a M) (hc : c ∈ S.smoothStructure.val)
    (d : ModelData.ModelChart m a M) (hd : d ∈ S.smoothStructure.val)
    (h₁ : u x ∈ c.source) (h₂ : v x ∈ d.source) (hv : ContinuousAt v x) :
    Germ (fun y => (c (u y)).val) (fun y => (d (v y)).val) x := by
  have aux (z : M) (hz : z ∈ e.target) (b : ModelData.ModelChart m a M)
      (hb : b ∈ S.smoothStructure.val) (hzb : z ∈ b.source) :=
    he (e.symm z) (e.map_target hz) b hb (by rwa [e.right_inv hz])
  have h := aux (u x) hx c hc h₁
  rw [e.right_inv hx] at h
  obtain ⟨g,hg,hg'⟩ := h.2
  have hg₀ : g (c (u x)).val = e.symm (u x) := hg'.eq_of_nhds
  let D := fun z => (d (e z)).val
  have hD : ContDiffAt ℝ ∞ D (e.symm (v x)) := (aux (v x) hy d hd h₂).1
  refine ⟨D ∘ H ∘ g, ?_, ?_⟩
  · apply ContDiffAt.comp _ _ (ContDiffAt.comp _ _ hg)
    · simpa only [Function.comp_apply,hg₀,hr.self_of_nhds] using hD
    · rwa [hg₀]
  · filter_upwards [hr,hu.eventually hg',hv (e.open_target.mem_nhds hy)] with y h₃ h₄ h₅
    change g (c (u y)).val = e.symm (u y) at h₄
    change (d (e (H (g (c (u y)).val)))).val = _
    rw [h₄,h₃,e.right_inv h₅]

variable (T : Family S P Q h)

private lemma stays (p : P) {z : Cylinder m} (hz : z ∈ (T.chart p).source) :
    push z ∈ (T.chart p).source := by
  by_cases he : z ∈ Metric.closedBall 0 2 ×ˢ Ici (-3/4 : ℝ)
  · have hl : -3/4 ≤ z.2 := he.2
    exact T.double p ⟨he.1, lower z.1 z.2 (by linarith)⟩
  rwa [fixed z he]

private def erase (x : M) : M := by
  classical
  exact if hx : ∃ p, x ∈ (T.chart p).target then
    T.chart hx.choose (push ((T.chart hx.choose).symm x)) else x

private lemma inside (p : P) {x : M} (hx : x ∈ (T.chart p).target) :
    erase T x = T.chart p (push ((T.chart p).symm x)) := by
  have he : ∃ q, x ∈ (T.chart q).target := ⟨p,hx⟩
  have hp : he.choose = p := by
    by_contra hne
    exact disjoint_left.mp (T.separate hne) he.choose_spec hx
  rw [erase,dite_eq_left he,hp]

/- The chart targets may have extra points beyond the working cylinders.
   Only the closed strips can support a change, and their union is closed. -/
private lemma outside {x : M} (hx : ¬ ∃ p, x ∈ (T.chart p).target) :
    erase T =ᶠ[𝓝 x] id := by
  let V := Metric.closedBall (0 : Transverse m) 2 ×ˢ Ici (-3/4 : ℝ)
  have sub (p : P) : T.chart p '' V ⊆ (T.chart p).target := by
    rintro _ ⟨z,hz,rfl⟩
    have hl : -3/4 ≤ z.2 := hz.2
    exact (T.chart p).map_source (T.double p ⟨hz.1,show -1 < z.2 by linarith⟩)
  have hcl := (T.finite.subset sub).isClosed_iUnion (fun p => T.closedStrip p (-3/4) (by norm_num))
  have hn : x ∉ ⋃ p, T.chart p '' V := fun h' => hx (by
    obtain ⟨p,hp⟩ := mem_iUnion.mp h'
    exact ⟨p,sub p hp⟩)
  filter_upwards [hcl.isOpen_compl.mem_nhds hn] with y hy
  by_cases h' : ∃ p, y ∈ (T.chart p).target
  · obtain ⟨p,hp⟩ := h'
    have hn' : (T.chart p).symm y ∉ V :=
      fun hv => hy (mem_iUnion.mpr ⟨p,_,hv,(T.chart p).right_inv hp⟩)
    rw [inside T p hp,fixed _ hn',(T.chart p).right_inv hp]
    rfl
  · rw [erase,dite_eq_right h']; rfl

private lemma invariant (p : P) (x : M) :
    erase T x ∈ (T.chart p).target ↔ x ∈ (T.chart p).target := by
  have forward (q : P) (hq : x ∈ (T.chart q).target) : erase T x ∈ (T.chart q).target := by
    rw [inside T q hq]
    exact (T.chart q).map_source (stays T q ((T.chart q).map_target hq))
  refine ⟨fun hx => ?_,forward p⟩
  by_cases he : ∃ q, x ∈ (T.chart q).target
  · obtain ⟨q,hq⟩ := he
    have : p = q := by
      by_contra hn
      exact disjoint_left.mp (T.separate hn) hx (forward q hq)
    rwa [this]
  · rwa [(outside T he).eq_of_nhds] at hx

private lemma oneToOne : Function.Injective (erase T) := by
  intro x y he
  by_cases hx : ∃ p, x ∈ (T.chart p).target
  · obtain ⟨p,hp⟩ := hx
    have hy := (invariant T p y).mp (he ▸ (invariant T p x).mpr hp)
    rw [inside T p hp,inside T p hy] at he
    exact (T.chart p).symm.injOn hp hy (inject ((T.chart p).injOn
      (stays T p ((T.chart p).map_target hp)) (stays T p ((T.chart p).map_target hy)) he))
  · have hy : ¬ ∃ p, y ∈ (T.chart p).target := by
      rintro ⟨p,hp⟩
      exact hx ⟨p,(invariant T p x).mp (he.symm ▸ (invariant T p y).mpr hp)⟩
    exact (outside T hx).eq_of_nhds.symm.trans (he.trans (outside T hy).eq_of_nhds)

private lemma neighborhoods (x : M) : map (erase T) (𝓝 x) = 𝓝 (erase T x) := by
  by_cases hx : ∃ p, x ∈ (T.chart p).target
  · obtain ⟨p,hp⟩ := hx
    let e := T.chart p
    obtain ⟨b,hb,hz,_⟩ := localPush (e.symm x)
    have he : erase T =ᶠ[𝓝 x] e ∘ b ∘ e.symm := by
      filter_upwards [e.open_target.mem_nhds hp] with y hy
      rw [inside T p hy,Function.comp_apply,Function.comp_apply,hb]
    rw [map_congr he,he.eq_of_nhds,← map_map,← map_map,e.symm.map_nhds_eq hp,
      b.map_nhds_eq hz,e.map_nhds_eq (by rw [hb]; exact stays T p (e.map_target hp))]
    rfl
  · rw [map_congr (outside T hx),(outside T hx).eq_of_nhds,map_id,id_eq]

private lemma smoothEmbedding (hb : IsBoundaryless S) :
    IsSmoothEmbedding S S (erase T) ∧ IsOpen (range (erase T)) := by
  apply embedding hb _ (oneToOne T) (neighborhoods T)
  intro x c hc d hd h₁ h₂
  by_cases hx : ∃ p, x ∈ (T.chart p).target
  · obtain ⟨p,hp⟩ := hx
    let e := T.chart p
    have hy := (invariant T p x).mpr hp
    have hcont : ContinuousAt (erase T) x := (neighborhoods T x).le
    have hr : ∀ᶠ y in 𝓝 x, push (e.symm y) = e.symm (erase T y) := by
      filter_upwards [e.open_target.mem_nhds hp] with y hy'
      rw [inside T p hy', e.left_inv (stays T p (e.map_target hy'))]
    refine ⟨through (T.smooth p) (u := id) (v := erase T) continuousAt_id hp hy
      smoothPush.contDiffAt hr c hc d hd h₁ h₂ hcont,?_⟩
    obtain ⟨b,he,hz,hs⟩ := localPush (e.symm x)
    rw [hr.self_of_nhds] at hs
    apply through (T.smooth p) (u := erase T) (v := id) hcont hy hp hs _ d hd c hc h₂ h₁
      continuousAt_id
    filter_upwards [hr,(e.symm.continuousAt hp) (b.open_source.mem_nhds hz)] with y heq hy'
    rw [← heq,← he,b.left_inv hy']
    rfl
  · have he := outside T hx
    have h₂' : x ∈ d.source := by rwa [he.eq_of_nhds] at h₂
    have hi := manifoldContDiff_id ⊤ _ S.smoothStructure.property.1 x
    obtain ⟨U,ho,hu,F,hF,heF⟩ := hi.2 c hc d hd h₁ h₂'
    obtain ⟨V,hv,hx',G,hG,heG⟩ := hi.2 d hd c hc h₂' h₁
    refine ⟨⟨F,hF.contDiffAt (ho.mem_nhds hu),?_⟩,⟨G,?_,?_⟩⟩
    · exact heF.trans (he.symm.fun_comp (fun z => (d z).val))
    · change ContDiffAt ℝ ∞ G (d (erase T x)).val
      rw [he.eq_of_nhds]
      exact hG.contDiffAt (hv.mem_nhds hx')
    · exact (he.fun_comp (fun z => G (d z).val)).trans heG

private lemma omission (p : P) :
    ∃ U : Set M, IsOpen U ∧ p.val ∈ U ∧ Disjoint U (range (erase T)) := by
  let e := T.chart p
  let W := Metric.ball (0 : Transverse m) 1 ×ˢ Ioi (-1/2 : ℝ)
  have sub : W ⊆ e.source := by
    intro z hz
    have hl : -1/2 < z.2 := hz.2
    exact T.double p ⟨Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)
      (Metric.ball_subset_closedBall hz.1),show -1 < z.2 by linarith⟩
  refine ⟨e '' W,e.isOpen_image_of_subset_source (Metric.isOpen_ball.prod isOpen_Ioi) sub,
    ⟨(0,0),by simp [W]; norm_num,(T.axis p 0 (by norm_num)).trans (T.start p)⟩,?_⟩
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨x,he⟩
  have hx : x ∈ e.target := (invariant T p x).mp (by rw [he]; exact e.map_source (sub hz))
  rw [inside T p hx] at he
  have he' := e.injOn (stays T p (e.map_target hx)) (sub hz) he
  subst z
  exact (not_lt_of_ge (le_of_lt (upper (e.symm x).1 (e.symm x).2 hz.1))) hz.2

end
end JointTopology.Erase

namespace JointTopology.Contracts
open SmoothManifolds Erase
universe u

theorem eraseDiscrete_conditional (tubes : RayTubes.tubesType.{u}) : eraseDiscreteType.{u} := by
  intro m a M _ _ S hb hm hn P Q hd hc hi
  obtain ⟨h,hs,_,hk⟩ := exists_smooth_exhaustion S
  have hcont : Continuous h := continuous_iff_continuousAt.mpr
    (fun x => ((scalarContDiffAt_iff _ _ _ x).mp (hs x)).1)
  obtain ⟨T⟩ := tubes S hb hm hn P Q hd hc hi h hcont hk
  obtain ⟨he,ho⟩ := smoothEmbedding T hb
  refine ⟨erase T,he,ho,fun p hp => omission T ⟨p,hp⟩,?_⟩
  intro q hq
  refine ⟨q,(outside T ?_).eq_of_nhds⟩
  rintro ⟨p,hp⟩
  exact Set.disjoint_left.mp (T.avoids p) hp hq

end JointTopology.Contracts

section
universe manual_level0
theorem _root_.«JointTopology».«Contracts».«eraseDiscrete» : _root_.«JointTopology».«Contracts».«eraseDiscreteType».{manual_level0} :=
  @_root_.«JointTopology».«Contracts».«eraseDiscrete_conditional».{manual_level0} (@_root_.«JointTopology».«RayTubes».«tubes».{manual_level0})
end
