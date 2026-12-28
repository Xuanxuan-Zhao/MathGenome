import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCollapseSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFramedTube
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSphereInfinity
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace JointTopology.Collapse
open SmoothManifolds hiding Euclidean ModelChart SmoothVectorBundle IsSmoothMap ManifoldSmoothOn
open ModelData AtlasData BundleData BundleOperationsData Set Filter Topology
open StableNormalDefs Framed SphereInfinity
open scoped Manifold ContDiff
open private inversion at_zero from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSphereInfinity
noncomputable section
set_option maxHeartbeats 400000
variable {m n k : ℕ} {X : Type} [TopologicalSpace X]
  {p : S n} {L : V n →ₗᵢ[ℝ] V (n+1)} {c : OpenPartialHomeomorph (S n) (V n)}
  {q : S k} {K : V k →ₗᵢ[ℝ] V (k+1)} {d e : OpenPartialHomeomorph (S k) (V k)}

private def lp (n : ℕ) : V n ≃L[ℝ] Euclidean n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

private lemma radCont : Continuous (radius (k := k)) :=
  (lp k).symm.continuous.norm

private lemma radZero : radius (0 : Euclidean k) = 0 := norm_zero

private lemma pointMem (hc : Parametrizes p L c) (x : Euclidean n) :
    point c x ∈ c.source :=
  c.map_target (by rw [hc.2.1]; trivial)

private lemma pointNe (hc : Parametrizes p L c) (x : Euclidean n) :
    point c x ≠ p := by
  have h := pointMem hc x
  rwa [hc.1] at h

private lemma pointInv (hc : Parametrizes p L c) (x : Euclidean n) :
    lp n (c (point c x)) = x := by
  unfold point
  rw [c.right_inv (by rw [hc.2.1]; trivial)]
  rfl

private lemma pointInj (hc : Parametrizes p L c) : Function.Injective (point c) :=
  Function.LeftInverse.injective (f := point c) (g := lp n ∘ c) (pointInv hc)

private lemma pointSmooth (hc : Parametrizes p L c) :
    ContMDiff 𝓘(ℝ, Euclidean n) (𝓡 n) ∞ (point c) := by
  intro x
  exact ((contMDiffOn_symm_of_mem_maximalAtlas hc.2.2.1).contMDiffAt
    (c.open_target.mem_nhds (show (lp n).symm x ∈ c.target by rw [hc.2.1]; trivial))).comp x
      ((lp n).symm.contDiff.contMDiff x)

private def factor (v : Euclidean k) := Real.exp (1 / (1 - radius v ^ 2))
private def radial (v : Euclidean k) := factor v • v
private def flat (v : Euclidean k) :=
  expNegInvGlue (1 - radius v ^ 2) • (radius v ^ 2)⁻¹ • v

private lemma gapSmooth (v : Euclidean k) :
    ContDiffAt ℝ ∞ (fun w => 1 - radius w ^ 2) v :=
  contDiffAt_const.sub ((lp k).symm.contDiff.contDiffAt.norm_sq (𝕜 := ℝ))

private lemma factorSmooth {v : Euclidean k} (hv : radius v < 1) :
    ContDiffAt ℝ ∞ factor v := by
  have h : 0 ≤ radius v := norm_nonneg _
  exact (contDiffAt_const.div (gapSmooth v) (by dsimp; nlinarith)).exp

private lemma flatSmooth {v : Euclidean k} (hv : 0 < radius v) :
    ContDiffAt ℝ ∞ flat v :=
  (expNegInvGlue.contDiff.contDiffAt.comp v (gapSmooth v)).smul
    ((((lp k).symm.contDiff.contDiffAt.norm_sq (𝕜 := ℝ)).inv (pow_ne_zero 2 hv.ne')).smul contDiffAt_id)

private lemma radialDeriv :
    HasFDerivAt (radial (k := k)) (Real.exp 1 • ContinuousLinearMap.id ℝ _) 0 := by
  have h := ((factorSmooth (k := k) (v := 0) (by rw [radZero]; norm_num)).differentiableAt
    (by simp)).hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : Euclidean k))
  simpa [radial, factor, radZero] using h

private lemma invertRadial (hd : Parametrizes q K d) (he : Parametrizes (-q) K e)
    {v : Euclidean k} (hv : 0 < radius v) (hv' : radius v < 1) :
    point d (radial v) = point e (flat v) := by
  have hz : (lp k).symm v ≠ 0 := norm_pos_iff.mp hv
  have hf : 0 < factor v := Real.exp_pos _
  have hw : (lp k).symm (radial v) ≠ 0 := by
    rw [radial,map_smul]; exact smul_ne_zero hf.ne' hz
  have hm : point d (radial v) ∈ e.source := by
    rw [he.1]
    change point d (radial v) ≠ -q
    rw [← at_zero hd]
    exact fun h => hw (d.symm.injOn (by rw [OpenPartialHomeomorph.symm_source, hd.2.1]; trivial) (by rw [OpenPartialHomeomorph.symm_source, hd.2.1]; trivial) h)
  rw [← e.left_inv hm]
  change e.symm (e (d.symm ((lp k).symm (radial v)))) = e.symm ((lp k).symm (flat v))
  rw [inversion q K hd he _ hw]
  congr 1
  have hg : expNegInvGlue (1 - radius v ^ 2) = (factor v)⁻¹ := by
    rw [expNegInvGlue, ite_eq_right (by nlinarith), Real.exp_neg, factor, one_div]
  rw [flat,hg,radial,map_smul,map_smul,map_smul,norm_smul,Real.norm_of_nonneg hf.le,
    smul_smul, smul_smul]
  change (((factor v * radius v) ^ 2)⁻¹ * factor v) • (lp k).symm v = _ 
  congr 1
  field_simp

private def back (a : ModelChart m .euclidean X) (x : Euclidean m) : X :=
  a.symm ⟨x,by trivial⟩

private lemma backAt {a : ModelChart m .euclidean X} {p : X} (hp : p ∈ a.source) :
    back a (a p).val = p := a.left_inv hp

private lemma backLim {a : ModelChart m .euclidean X} {p : X} (hp : p ∈ a.source) :
    Tendsto (back a) (𝓝 (a p).val) (𝓝 p) := by
  have h : ContinuousAt (back a) (a p).val :=
    (a.continuousAt_symm (a.map_source hp)).comp
      (f := fun x : Euclidean m => (⟨x,by trivial⟩ : ModelData.ModelSpace m .euclidean))
      ((fiberChart m).continuousAt (mem_univ _))
  change Tendsto _ _ (𝓝 (back a (a p).val)) at h
  rwa [backAt hp] at h

private lemma backInv {a : ModelChart m .euclidean X} {p : X} (hp : p ∈ a.source) :
    ∀ᶠ x in 𝓝 (a p).val, (a (back a x)).val = x := by
  have h : ContinuousAt (fun x : Euclidean m => (⟨x,by trivial⟩ : ModelData.ModelSpace m .euclidean))
      (a p).val := (fiberChart m).continuousAt (mem_univ _)
  filter_upwards [h.eventually (a.open_target.eventually_mem (a.map_source hp))] with x hx
  exact congrArg Subtype.val (a.right_inv hx)

variable {T : Manifold n .euclidean (Euclidean n)}
  {B : Manifold m .euclidean X}
  {F : X × Euclidean k → Euclidean n}

private lemma transition {a b : ModelChart n .euclidean (Euclidean n)}
    (ha : a ∈ T.smoothStructure.val) (hb : b ∈ T.smoothStructure.val)
    {x} (hx : x ∈ a.source) (hy : x ∈ b.source) :
    ContDiffAt ℝ ∞ (fun u => (b (back a u)).val) (a x).val := by
  obtain ⟨U,hU,hu,G,hG,hg⟩ := chartContDiffAt_of_compatible
    (T.smoothStructure.property.1.2 a ha b hb) hx hy
  apply (hG.contDiffAt (hU.mem_nhds hu)).congr_of_eventuallyEq
  filter_upwards [(backLim hx).eventually hg, backInv hx] with u h he
  change G (a (back a u)).val = (b (back a u)).val at h
  rw [he] at h
  exact h.symm

/-- The inverse function theorem supplies a smooth normal coordinate
on an ambient open neighborhood, including at the unit rim. -/
private lemma localCoord (hT : fiberChart n ∈ T.smoothStructure.val)
    {z} (h : Regular B T F z) :
    ∃ v : Euclidean n → Euclidean k, ContDiffAt ℝ ∞ v (F z) ∧ v (F z) = z.2 ∧
      ∀ᶠ x in 𝓝 (F z), ∃ y, F (y,v x) = x := by
  obtain ⟨hf,a,_,ha,b,hb,hb',G,hGnear,hbij,he⟩ := h
  let u := ((a z.1).val,z.2)
  have hG : ContDiffAt ℝ ∞ G u := hGnear.self_of_nhds
  let A := (LinearEquiv.ofBijective (fderiv ℝ G u).toLinearMap hbij).toContinuousLinearEquiv
  have hA : HasFDerivAt G A.toContinuousLinearMap u :=
    (hG.differentiableAt (by simp)).hasFDerivAt
  let E := hG.toOpenPartialHomeomorph G hA (by simp)
  let D := fun x => (b x).val
  have hD : ContDiffAt ℝ ∞ D (F z) := transition hT hb (mem_univ _) hb'
  have h0 : G u = D (F z) := he.self_of_nhds
  have hE : ContDiffAt ℝ ∞ E.symm (D (F z)) := by
    rw [← h0]; exact hG.to_localInverse hA (by simp)
  let W := E.symm ∘ D
  have hW : ContDiffAt ℝ ∞ W (F z) := hE.comp _ hD
  have hw : W (F z) = u := by
    unfold W; rw [Function.comp_apply,← h0]; exact hG.localInverse_apply_image hA (by simp)
  let Z := fun x => (back a (W x).1,(W x).2)
  have hw' : Tendsto W (𝓝 (F z)) (𝓝 u) := hw ▸ hW.continuousAt
  have hz : Tendsto Z (𝓝 (F z)) (𝓝 z) :=
    ((backLim ha).comp hw'.fst_nhds).prodMk_nhds hw'.snd_nhds
  have ht : D (F z) ∈ E.target := by
    rw [← h0]; exact hG.image_mem_toOpenPartialHomeomorph_target hA (by simp)
  refine ⟨fun x => (W x).2,hW.snd,congrArg Prod.snd hw,?_⟩
  filter_upwards [hz.eventually he, hw'.fst_nhds.eventually (backInv ha),
    hD.continuousAt.eventually (E.open_target.eventually_mem ht),
    (hf.tendsto.comp hz).eventually (b.open_source.eventually_mem hb'),
    b.open_source.eventually_mem hb'] with x hx hx' ht' h1 h2
  refine ⟨(Z x).1,b.injOn h1 h2 (Subtype.ext ?_)⟩
  change G ((a (back a (W x).1)).val,(W x).2) = (b (F (Z x))).val at hx
  rw [hx'] at hx
  exact hx.symm.trans (E.right_inv ht')

private lemma tubeInj (hc : Parametrizes p L c) {b} (h : DiskEmbedding B T F b) :
    InjOn (point c ∘ F) {z | radius z.2 ≤ b} := by
  intro x hx y hy he
  exact congrArg Subtype.val (h.1.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (pointInj hc he))

private lemma existsFormula (hc : Parametrizes p L c) (h : DiskEmbedding B T F 1)
    (d : OpenPartialHomeomorph (S k) (V k)) (q : S k) :
    ∃ f, Formula F c d q f := by
  classical
  let U := (point c ∘ F) '' {z | radius z.2 < 1}
  let f := fun y => if hy : y ∈ U then point d (radial hy.choose.2) else q
  refine ⟨f,?_,fun y hy => dite_eq_right hy⟩
  intro z hz
  have hy : point c (F z) ∈ U := ⟨z,hz,rfl⟩
  have he : hy.choose = z :=
    tubeInj hc h ((show radius hy.choose.2 < 1 from hy.choose_spec.1).le) hz.le hy.choose_spec.2
  unfold f
  rw [dite_eq_left hy,he]
  rfl

variable {f : S n → S k}

private lemma nearTube (hc : Parametrizes p L c) (hd : Parametrizes q K d)
    (he : Parametrizes (-q) K e) (hT : fiberChart n ∈ T.smoothStructure.val)
    {b : ℝ} (hb : 1 < b) (h : DiskEmbedding B T F b) (hf : Formula F c d q f)
    {z : X × Euclidean k} (hz : radius z.2 ≤ 1) :
    ContMDiffAt 𝓘(ℝ, Euclidean n) (𝓡 k) ∞ (f ∘ point c) (F z) := by
  obtain ⟨v,hv,hv0,hy⟩ := localCoord hT (h.2 z (hz.trans hb.le))
  have hr : ContinuousAt (fun x => radius (v x)) (F z) :=
    radCont.continuousAt.comp hv.continuousAt
  rcases hz.lt_or_eq with hl|hl
  · have h₁ : radius (v (F z)) < 1 := hv0.symm ▸ hl
    have H : ContDiffAt ℝ ∞ radial (v (F z)) := (factorSmooth h₁).smul contDiffAt_id
    apply ((pointSmooth hd _).comp (F z) (H.comp _ hv).contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hy,hr.eventually (gt_mem_nhds h₁)] with x hx hx'
    obtain ⟨y,hy'⟩ := hx
    exact (congrArg (f ∘ point c) hy'.symm).trans (hf.1 (y,v x) hx')
  · have h₁ : 0 < radius (v (F z)) := by rw [hv0,hl]; norm_num
    have h₂ : radius (v (F z)) < b := by rw [hv0,hl]; exact hb
    apply ((pointSmooth he _).comp (F z)
      ((flatSmooth h₁).comp _ hv).contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hy,hr.eventually (lt_mem_nhds h₁),hr.eventually (gt_mem_nhds h₂)]
      with x hx hx' hx''
    obtain ⟨y,hy'⟩ := hx
    change f (point c x) = point e (flat (v x))
    rcases lt_or_ge (radius (v x)) 1 with hlt|hge
    · exact (congrArg (f ∘ point c) hy'.symm).trans
        ((hf.1 (y,v x) hlt).trans (invertRadial hd he hx' hlt))
    have hz' : flat (v x) = 0 := by
      rw [flat,expNegInvGlue.zero_of_nonpos (by nlinarith),zero_smul]
    rw [hz',show point e 0 = q from (at_zero he).trans (neg_neg q)]
    apply hf.2
    rintro ⟨w,hw,hw'⟩
    change radius w.2 < 1 at hw
    have eq : w = (y,v x) := tubeInj hc h (hw.trans hb).le (le_of_lt hx'')
      (hw'.trans (congrArg (point c) hy'.symm))
    rw [eq] at hw
    exact hge.not_gt hw

private lemma smooth [CompactSpace X] (hc : Parametrizes p L c) (hd : Parametrizes q K d)
    (he : Parametrizes (-q) K e) (hT : fiberChart n ∈ T.smoothStructure.val)
    {b : ℝ} (hb : 1 < b) (h : DiskEmbedding B T F b) (hf : Formula F c d q f) :
    ContMDiff (𝓡 n) (𝓡 k) ∞ f ∧ ∀ᶠ y in 𝓝 p, f y = q := by
  let U := {z : X × Euclidean k | radius z.2 ≤ 1}
  let C := (point c ∘ F) '' U
  have hv : IsCompact {v : Euclidean k | radius v ≤ 1} := by
    convert (isCompact_closedBall (0 : V k) 1).image (lp k).continuous using 1
    ext v
    constructor
    · intro hv
      exact ⟨(lp k).symm v, by rwa [Metric.mem_closedBall,dist_zero_right], (lp k).apply_symm_apply _⟩
    · rintro ⟨w,hw,rfl⟩
      rwa [Metric.mem_closedBall,dist_zero_right] at hw
  have hu : IsCompact U := by
    convert (isCompact_univ (X := X)).prod hv using 1
    ext; simp [U]
  have hC : IsClosed C :=
    (hu.image_of_continuousOn (fun z hz =>
      ((pointSmooth hc).continuous.continuousAt.comp
        (h.2 z (le_trans hz hb.le)).1).continuousWithinAt)).isClosed
  have out (x) (hx : x ∉ C) : ∀ᶠ y in 𝓝 x, f y = q := by
    filter_upwards [hC.isOpen_compl.eventually_mem hx] with y hy
    apply hf.2
    rintro ⟨z,hz,rfl⟩
    exact hy ⟨z,(show radius z.2 < 1 from hz).le,rfl⟩
  refine ⟨fun x => ?_,out p ?_⟩
  · by_cases hx : x ∈ C
    · obtain ⟨z,hz,rfl⟩ := hx
      let g := lp n ∘ c
      have hg : ContMDiffAt (𝓡 n) 𝓘(ℝ, Euclidean n) ∞ g (point c (F z)) :=
        ((lp n).contDiff.contMDiff _).comp _
          ((contMDiffOn_of_mem_maximalAtlas hc.2.2.1).contMDiffAt
            (c.open_source.mem_nhds (pointMem hc _)))
      apply ((nearTube hc hd he hT hb h hf hz).comp_of_eq hg
        (pointInv hc _)).congr_of_eventuallyEq
      filter_upwards [c.open_source.eventually_mem (pointMem hc (F z))] with y hy
      exact congrArg f (c.left_inv hy).symm
    exact (contMDiffAt_const (c := q)).congr_of_eventuallyEq (out x hx)
  · rintro ⟨z,_,hz⟩
    exact pointNe hc _ hz

omit [TopologicalSpace X] in
private lemma onZero {i : X → Euclidean n} (hi : ∀ x, F (x,0) = i x)
    (hf : Formula F c d q f) (x : X) : f (point c (i x)) = point d 0 := by
  rw [← hi x,hf.1 (x,0) (by simp [radZero])]
  simp

omit [TopologicalSpace X] in
private lemma fiber (hd : Parametrizes q K d)
    {i : X → Euclidean n} (hi : ∀ x, F (x,0) = i x)
    (hf : Formula F c d q f) : f ⁻¹' {-q} = range (point c ∘ i) := by
  have h0 : point d 0 = -q := at_zero hd
  ext x
  change f x = -q ↔ _
  rw [← h0]
  constructor
  · intro hx
    by_cases h : x ∈ (point c ∘ F) '' {z | radius z.2 < 1}
    · obtain ⟨⟨y,v⟩,hv,rfl⟩ := h
      have he : factor v • v = 0 := pointInj hd ((hf.1 (y,v) hv).symm.trans hx)
      have hz := (smul_eq_zero.mp he).resolve_left (Real.exp_pos _).ne'
      subst v
      exact ⟨y,congrArg (point c) (hi y).symm⟩
    exact (pointNe hd 0 (hx.symm.trans (hf.2 _ h))).elim
  · rintro ⟨y,rfl⟩
    exact onZero hi hf y

private lemma normalLinear {Y Z : Type} [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (J : Y →ₗ[ℝ] Z) (E : Z ≃ₗ[ℝ] Euclidean n)
    (φ : Euclidean k ≃ₗ[ℝ] Z ⧸ J.range) (A : Euclidean n →L[ℝ] Euclidean k)
    (W : Euclidean k →L[ℝ] Euclidean n) {s : ℝ} (hs : 0 < s)
    (hJ : ∀ y, A (E (J y)) = 0)
    (hW : ∀ v, A (W v) = Real.exp 1 • v)
    (hφ : ∀ v, J.range.mkQ (E.symm (W v)) = s • φ v) :
    ∀ w v, J.range.mkQ (E.symm w) = φ v → A w = (Real.exp 1 / s) • v := by
  intro w v h
  have hm : E.symm w - E.symm (W (s⁻¹ • v)) ∈ J.range := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change J.range.mkQ (_ - _) = 0
    rw [map_sub,h,hφ,map_smul,smul_inv_smul₀ hs.ne',sub_self]
  obtain ⟨y,hy⟩ := hm
  have h0 := hJ y
  rw [hy,map_sub,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    map_sub,hW,smul_smul,← div_eq_mul_inv] at h0
  exact sub_eq_zero.mp h0

private lemma alongFiber {x : X} {a : ModelChart n .euclidean (Euclidean n)}
    {G : Euclidean n → Euclidean k} {A : Euclidean n →L[ℝ] Euclidean k}
    {W : Euclidean k →L[ℝ] Euclidean n}
    (ha : F (x,0) ∈ a.source) (hc : ContinuousAt F (x,0))
    (hA : HasFDerivAt (G ∘ back a) A (a (F (x,0))).val)
    (hW : HasFDerivAt (fun v => (a (F (x,v))).val) W 0)
    (hG : ∀ v, radius v < 1 → G (F (x,v)) = radial v) :
    ∀ v, A (W v) = Real.exp 1 • v := by
  have hv : ContinuousAt (fun v => F (x,v)) 0 :=
    hc.comp (f := fun v => (x,v)) (by fun_prop)
  have h : A.comp W = Real.exp 1 • ContinuousLinearMap.id ℝ _ := by
    apply HasFDerivAt.unique _ radialDeriv
    apply (hA.comp 0 hW).congr_of_eventuallyEq
    filter_upwards [hv.eventually (a.open_source.eventually_mem ha),
      radCont.continuousAt.eventually (gt_mem_nhds
        (show radius (0 : Euclidean k) < 1 by rw [radZero]; norm_num))] with v hv hr
    change radial v = G (back a (a (F (x,v))).val)
    rw [backAt hv,hG v hr]
  exact fun v => DFunLike.congr_fun h v

variable {i : X → Euclidean n} {hi : IsSmoothEmbedding B T i}

private lemma alongBase (N : StableNormalDefs.NormalBundle hi)
    {x : X} {a : ModelChart n .euclidean (Euclidean n)}
    (ha : a ∈ T.smoothStructure.val) (hx : i x ∈ a.source)
    {G : Euclidean n → Euclidean k} {A : Euclidean n →L[ℝ] Euclidean k}
    (hA : HasFDerivAt (G ∘ back a) A (a (i x)).val)
    (hG : ∀ y, G (i y) = 0) :
    ∀ y, A (N.ambientTangent.fiberCoordinates.equiv a ha (i x) hx
      (N.differential x y)) = 0 := by
  obtain ⟨b,hb,hx'⟩ := B.smoothStructure.property.1.1 x
  obtain ⟨U,hU,hu,H,hH,he⟩ := (hi.1 x).2 b hb a ha hx' hx
  let C := N.sourceTangent.fiberCoordinates.equiv b hb x hx'
  let E := N.ambientTangent.fiberCoordinates.equiv a ha (i x) hx
  have h0 : H (b x).val = (a (i x)).val := he.eq_of_nhds
  rw [← h0] at hA
  have hh := (hH.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
  have hz : A.comp (fderiv ℝ H (b x).val) = 0 := by
    apply HasFDerivAt.unique _ (hasFDerivAt_const (𝕜 := ℝ) (0 : Euclidean k) (b x).val)
    apply (hA.comp _ hh.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [(backLim hx').eventually he,backInv hx',
      (backLim hx').eventually ((hi.1 x).1.eventually (a.open_source.eventually_mem hx))]
      with u hu' hb' ha'
    change H (b (back b u)).val = (a (i (back b u))).val at hu'
    rw [hb'] at hu'
    change 0 = G (back a (H u))
    rw [hu',backAt ha',hG]
  intro y
  have hj := differential_jacobian B T i hi.1 x (N.differential x) (N.isDifferential x)
    b a hb ha hx' hx C E (N.sourceTangent.fiberCoordinates.isCoordinates b hb x hx')
    (N.ambientTangent.fiberCoordinates.isCoordinates a ha (i x) hx) U H hU hu hH he y
  change A (E (N.differential x y)) = 0
  rw [hj]
  exact DFunLike.congr_fun hz (C y)

private lemma inCoordinates (hc : Parametrizes p L c) (hd : Parametrizes q K d)
    (hT : fiberChart n ∈ T.smoothStructure.val)
    {a : ModelChart n .euclidean (Euclidean n)} (ha : a ∈ T.smoothStructure.val)
    {x} (hx : x ∈ a.source) (hs : ContMDiff (𝓡 n) (𝓡 k) ∞ f)
    (hz : f (point c x) = point d 0) :
    DifferentiableAt ℝ ((lp k ∘ d ∘ f ∘ point c) ∘ back a) (a x).val := by
  have hm : f (point c x) ∈ d.source := hz.symm ▸ pointMem hd _
  have h : ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞
      (lp k ∘ d ∘ f ∘ point c) x :=
    ((lp k).contDiff.contMDiff _).comp _
      (((contMDiffOn_of_mem_maximalAtlas hd.2.2.1).contMDiffAt
        (d.open_source.mem_nhds hm)).comp (f := f ∘ point c) x ((hs _).comp (f := point c) x (pointSmooth hc x)))
  have hb : ContDiffAt ℝ ∞ (back a) (a x).val := transition ha hT hx (mem_univ _)
  exact (h.comp_of_eq hb.contMDiffAt (backAt hx)).contDiffAt.differentiableAt (by simp)

private lemma derivative {F : X × Euclidean (n-m) → Euclidean n}
    {N : StableNormalDefs.NormalBundle hi} {D : TrivialBundle B (n-m)} {φ : Framing N D}
    {s} (hn : Normalized N φ F s)
    {q : S (n-m)} {K : V (n-m) →ₗᵢ[ℝ] V (n-m+1)}
    {d : OpenPartialHomeomorph (S (n-m)) (V (n-m))} {f : S n → S (n-m)}
    (hc : Parametrizes p L c) (hd : Parametrizes q K d)
    (hT : fiberChart n ∈ T.smoothStructure.val) (hf : Formula F c d q f)
    (hs : ContMDiff (𝓡 n) (𝓡 (n-m)) ∞ f) : NormalDerivative N φ s c d f := by
  obtain ⟨hs',h0,hv,hu,_⟩ := hn
  refine ⟨div_pos (Real.exp_pos _) hs',fun x => ?_⟩
  obtain ⟨a,ha,hx,W,hW,hw⟩ := hv x
  let G := lp (n-m) ∘ d ∘ f ∘ point c
  let A := fderiv ℝ (G ∘ back a) (a (i x)).val
  have hA : HasFDerivAt (G ∘ back a) A (a (i x)).val :=
    (inCoordinates hc hd hT ha hx hs (onZero h0 hf x)).hasFDerivAt
  refine ⟨a,ha,hx,A,hA,?_⟩
  let E := N.ambientTangent.fiberCoordinates.equiv a ha (i x) hx
  refine @normalLinear n (n-m) (TangentData.TangentSpace B x)
    (TangentData.TangentSpace T (i x)) (inferInstance) (inferInstance) (inferInstance) (inferInstance) (N.differential x) E (φ.val x) A W s hs'
      (alongBase (G := G) N ha hx hA ?_) ?_ hw
  · intro y
    change lp (n-m) (d (f (point c (i y)))) = 0
    rw [onZero h0 hf,pointInv hd]
  · apply alongFiber (G := G) (x := x) (a := a) (F := F) (A := A) (by rwa [h0])
      (hu.2 (x,0) (by simp [radZero])).1 (by rwa [h0]) hW
    intro v hv'
    change lp (n-m) (d (f (point c (F (x,v))))) = _
    rw [hf.1 (x,v) hv',pointInv hd]
    rfl

end
end JointTopology.Collapse

namespace JointTopology
open Collapse SmoothManifolds

theorem collapseSmooth : Specs.JointTopology.collapseSmooth := by
  intro m n X _ _ B T std i hi N D φ _ F s hn p q L K c d e hc hd he
  obtain ⟨hT,_⟩ := (NormalSplit.split std hi).2
  obtain ⟨f,hf⟩ := existsFormula hc hn.2.2.2.1 d q
  obtain ⟨b,hb,h⟩ := hn.2.2.2.2
  obtain ⟨hs,hp⟩ := smooth hc hd he hT hb h hf
  exact ⟨f,hf,hs,hp.self_of_nhds,hp,fiber hd hn.2.1 hf,derivative hn hc hd hT hf hs⟩

end JointTopology
