import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C7_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SHemisphere
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace JointTopology.Twisted
open HandleData SHemisphere Set Filter Topology Real
open scoped ContDiff
variable {n : ℕ}

@[simp] lemma cone_zero (h : Sphere n → Sphere n) : cone h 0 = 0 := by simp [cone]

lemma cone_ray (h : Sphere n → Sphere n) (u : Sphere n) {r : ℝ} (hr : 0 < r) :
    cone h (r • u.val) = r • (h u).val := by
  have e : ‖r • u.val‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, u.property, mul_one]
  have ne := norm_ne_zero_iff.mp (e.symm ▸ hr.ne' : ‖r • u.val‖ ≠ 0)
  have d : direction (r • u.val) ne = u := by
    apply Subtype.ext
    change ‖r • u.val‖⁻¹ • r • u.val = _
    rw [e, inv_smul_smul₀ hr.ne']
  rw [cone, dite_eq_right ne, d, e]

@[simp] lemma cone_norm (h : Sphere n → Sphere n) (x : V n) : ‖cone h x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [cone, dite_eq_right hx, norm_smul, Real.norm_eq_abs, abs_norm, (h (direction x hx)).property, mul_one]

lemma cone_left (h : Equiv.Perm (Sphere n)) (x : V n) : cone h.symm (cone h x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  conv => lhs; arg 2; unfold cone
  rw [dite_eq_right hx, cone_ray _ _ (norm_pos_iff.mpr hx), h.symm_apply_apply]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x

private lemma polarSmooth {H : ℝ → Equiv.Perm (Sphere n)}
    {f : ℝ × V n → V n}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Sphere n, f (t,u.val) = (H t u).val)
    (hs : ContDiffOn ℝ ∞ f (Icc 0 1 ×ˢ {x | ‖x‖ = 1})) :
    ContDiffOn ℝ ∞ (fun p : ℝ × V n => cone (H p.1) p.2)
      (Icc 0 1 ×ˢ {x | x ≠ 0}) := by
  let s : Set (ℝ × V n) := Icc 0 1 ×ˢ {x | x ≠ 0}
  let g (p : ℝ × V n) := (p.1, ‖p.2‖⁻¹ • p.2)
  have hn : ContDiffOn ℝ ∞ (fun p : ℝ × V n => ‖p.2‖) s :=
    fun p hp => (contDiffAt_snd.norm ℝ hp.2).contDiffWithinAt
  have hg : ContDiffOn ℝ ∞ g s :=
    contDiffOn_fst.prodMk ((hn.inv (fun _ hp => norm_ne_zero_iff.mpr hp.2)).smul contDiffOn_snd)
  have hm : MapsTo g s (Icc 0 1 ×ˢ {x | ‖x‖ = 1}) :=
    fun p hp => ⟨hp.1,(direction p.2 hp.2).property⟩
  apply (hn.smul (hs.comp hg hm)).congr
  intro p hp
  rw [cone, dite_eq_right hp.2]
  exact congrArg (fun z : V n => ‖p.2‖ • z) (hf _ hp.1 (direction p.2 hp.2)).symm

private lemma regular.smooth {h : Sphere n → Sphere n} (hh : regular h)
    (x : V n) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (cone h) x := by
  obtain ⟨f,he,hs⟩ := hh
  let g (y : V n) := ‖y‖⁻¹ • y
  have hn : ContDiffOn ℝ ∞ (fun y : V n => ‖y‖) {y | y ≠ 0} :=
    fun y hy => (contDiffAt_id.norm ℝ hy).contDiffWithinAt
  have hg : ContDiffOn ℝ ∞ g {y | y ≠ 0} :=
    (hn.inv (fun _ hy => norm_ne_zero_iff.mpr hy)).smul contDiffOn_id
  have hm : MapsTo g {y | y ≠ 0} {y | ‖y‖ = 1} := fun y hy => (direction y hy).property
  have hc : ContDiffOn ℝ ∞ (cone h) {y | y ≠ 0} := by
    apply (hn.smul (hs.comp hg hm)).congr
    intro y hy
    rw [cone, dite_eq_right hy]
    exact congrArg (fun z : V n => ‖y‖ • z) (he (direction y hy)).symm
  exact (hc x hx).contDiffAt (continuousAt_id.eventually_ne hx)

def liftPerm (h : Equiv.Perm (Sphere n)) : Equiv.Perm (V n) :=
  ⟨cone h, cone h.symm, cone_left h, cone_left h.symm⟩

lemma jointInverse (B : ℝ → Equiv.Perm (V n)) (t : ℝ) (x : V n)
    (hs : ContDiffAt ℝ ∞ (fun p : ℝ × V n => B p.1 p.2) (t,x))
    (hi : ContDiffAt ℝ ∞ (B t).symm (B t x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V n => (B p.1).symm p.2) (t,B t x) := by
  let f (p : ℝ × V n) := (p.1, B p.1 p.2)
  have hf : ContDiffAt ℝ ∞ f (t,x) := contDiffAt_fst.prodMk hs
  let D := fderiv ℝ f (t,x)
  have hd : HasFDerivAt f D (t,x) := (hf.differentiableAt (by simp)).hasFDerivAt
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨s,v⟩ hv
    have e := (hd.fst.unique (hasFDerivAt_fst (𝕜 := ℝ)))
    have es : s = 0 := by
      have ee := DFunLike.congr_fun e (s,v)
      simpa [hv] using ee.symm
    subst s
    have l := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
    have d := ((hi.differentiableAt (by simp)).hasFDerivAt.comp x
      ((hd.comp x l).snd))
    have eq : (B t).symm ∘ (fun y => (f (t,y)).2) = id := by ext y; simp [f]
    change HasFDerivAt ((B t).symm ∘ (fun y => (f (t,y)).2)) _ x at d
    rw [eq] at d
    have ee := DFunLike.congr_fun (d.unique (hasFDerivAt_id (𝕜 := ℝ) x)) v
    have ev : v = 0 := by simpa [hv] using ee.symm
    simp [ev]
  let L := (LinearEquiv.ofInjectiveEndo D.toLinearMap inj).toContinuousLinearEquiv
  have dl : HasFDerivAt f L.toContinuousLinearMap (t,x) := hd
  have nz : (∞ : ℕ∞ω) ≠ 0 := by simp
  apply (hf.to_localInverse dl nz).snd.congr_of_eventuallyEq
  filter_upwards [(hf.hasStrictFDerivAt' dl nz).eventually_right_inverse] with y hy
  conv => lhs; rw [← hy]
  exact (B _).symm_apply_apply _

private def time (s : ℝ) := smoothTransition (4*s - 1)
private lemma time_mem (s : ℝ) : time s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

private lemma family (h : Equiv.Perm (Sphere n)) (hh : diffeo h) :
    ∃ B : ℝ → Equiv.Perm (V n),
    (∀ t x, ‖B t x‖ = ‖x‖) ∧
    (∀ t, 1/2 ≤ t → B t = liftPerm h) ∧
    (∀ t x, x ≠ 0 → ContDiffAt ℝ ∞ (fun p : ℝ × V n => B p.1 p.2) (t,x) ∧
      ContDiffAt ℝ ∞ (B t).symm x) ∧
    (isotopic h → ∃ A : V n ≃ₗᵢ[ℝ] V n, ∀ t, t < 1/4 → ∀ x, B t x = A x) := by
  by_cases hi : isotopic h
  · obtain ⟨A,H,h0,h1,hd,f,hf,hfs⟩ := hi
    have hs := polarSmooth hf hfs
    refine ⟨fun t => liftPerm (H (time t)), fun _ _ => cone_norm _ _, ?_, ?_, ?_⟩
    · intro t ht
      change liftPerm (H (time t)) = liftPerm h
      rw [time, smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*t-1), h1]
    · intro t x hx
      refine ⟨?_, (hd _ (time_mem t)).2.smooth x hx⟩
      let g (p : ℝ × V n) := (time p.1,p.2)
      have hg : ContDiffAt ℝ ∞ g (t,x) := by
        exact (smoothTransition.contDiffAt.comp (t,x)
          (show ContDiffAt ℝ ∞ (fun p : ℝ × V n => 4*p.1-1) (t,x) by fun_prop)).prodMk contDiffAt_snd
      have hm : MapsTo g {p | p.2 ≠ 0} (Icc 0 1 ×ˢ {x | x ≠ 0}) :=
        fun p hp => ⟨time_mem _,hp⟩
      exact ((hs _ (hm (show (t,x) ∈ {p : ℝ × V n | p.2 ≠ 0} from hx))).comp (t,x)
        hg.contDiffWithinAt hm).contDiffAt (continuous_snd.continuousAt.eventually_ne hx)
    · intro _
      refine ⟨A, fun t ht x => ?_⟩
      change cone (H (time t)) x = _
      rw [time, smoothTransition.zero_of_nonpos (by linarith : 4*t-1 ≤ 0)]
      by_cases hx : x = 0
      · simp [hx]
      rw [cone, dite_eq_right hx, h0, ← map_smul]
      exact congrArg A (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x)
  · exact ⟨fun _ => liftPerm h, fun _ _ => cone_norm _ _, fun _ _ => rfl,
      fun t x hx => ⟨(hh.1.smooth x hx).comp (t,x) contDiffAt_snd, hh.2.smooth x hx⟩,
      fun e => (hi e).elim⟩

theorem extension (h : Equiv.Perm (Sphere n)) (hh : diffeo h) :
    ∃ e : Equiv.Perm (V n), (∀ x, ‖e x‖ = ‖x‖) ∧
      (∀ u : Sphere n, ∀ r : ℝ, 1/2 ≤ r → e (r • u.val) = r • (h u).val) ∧
      ∀ x, (x ≠ 0 ∨ isotopic h) → ContDiffAt ℝ ∞ e x ∧ ContDiffAt ℝ ∞ e.symm x := by
  obtain ⟨B,bn,br,bs,ba⟩ := family h hh
  have bi (t : ℝ) (x : V n) : ‖(B t).symm x‖ = ‖x‖ := by
    simpa using (bn t ((B t).symm x)).symm
  let e : Equiv.Perm (V n) :=
    ⟨fun x => B ‖x‖ x, fun x => (B ‖x‖).symm x,
      fun x => by simp only [bn, Equiv.symm_apply_apply],
      fun x => by simp only [bi, Equiv.apply_symm_apply]⟩
  refine ⟨e, fun x => bn _ _, ?_, ?_⟩
  · intro u r hr
    change B ‖r • u.val‖ _ = _
    have hp : 0 < r := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, u.property, mul_one, br r hr]
    exact cone_ray h u hp
  intro x hx
  by_cases hz : x = 0
  · subst x
    obtain ⟨A,ha⟩ := ba (hx.resolve_left (not_not.mpr rfl))
    have near : ∀ᶠ y : V n in 𝓝 0, ‖y‖ < 1/4 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
    constructor
    · apply A.toContinuousLinearEquiv.contDiff.contDiffAt.congr_of_eventuallyEq
      filter_upwards [near] with y hy using ha _ hy y
    · apply A.symm.toContinuousLinearEquiv.contDiff.contDiffAt.congr_of_eventuallyEq
      filter_upwards [near] with y hy
      apply A.injective
      change A ((B ‖y‖).symm y) = A (A.symm y)
      rw [← ha _ hy, Equiv.apply_symm_apply, A.apply_symm_apply]
  have hg : ContDiffAt ℝ ∞ (fun y : V n => (‖y‖,y)) x :=
    (contDiffAt_id.norm ℝ hz).prodMk contDiffAt_id
  refine ⟨(bs ‖x‖ x hz).1.comp (f := fun y : V n => (‖y‖,y)) x hg, ?_⟩
  have hy : (B ‖x‖).symm x ≠ 0 := norm_ne_zero_iff.mp (by rw [bi]; exact norm_ne_zero_iff.mpr hz)
  have hi := jointInverse B ‖x‖ _ (bs ‖x‖ _ hy).1 (by
    rw [Equiv.apply_symm_apply]
    exact (bs ‖x‖ x hz).2)
  rw [Equiv.apply_symm_apply] at hi
  exact hi.comp (f := fun y : V n => (‖y‖,y)) x hg

private lemma rechart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set E} {F : E → V n × ℝ} (hf : smoothPatch s F)
    (ht : IsOpen t) (e : Equiv.Perm E) (hm : MapsTo e t s)
    (he : ∀ x ∈ t, ContDiffAt ℝ ∞ e x ∧ ContDiffAt ℝ ∞ e.symm (e x)) :
    smoothPatch t (F ∘ e) := by
  intro x hx
  obtain ⟨hs,G,hg,hl,hr⟩ := hf _ (hm hx)
  obtain ⟨ha,hb⟩ := he x hx
  have hge := hl.self_of_nhdsWithin (hm hx)
  rw [← hge] at hb
  have hk := hb.comp (F (e x)) hg
  refine ⟨hs.comp x ha, e.symm ∘ G, hk, ?_, ?_⟩
  · have h := ha.continuousAt.continuousWithinAt.tendsto_nhdsWithin hm
    filter_upwards [h.eventually hl] with y hy
    simp only [Function.comp_apply, hy, Equiv.symm_apply_apply]
  · have hmem : (e.symm ∘ G) (F (e x)) ∈ t := by simpa [hge] using hx
    filter_upwards [hr, (hk.continuousAt.eventually (ht.eventually_mem hmem)).filter_mono
      nhdsWithin_le_nhds] with z hz hz'
    exact ⟨hz', by simp [hz.2]⟩

private lemma continuousRadial (f : V n → V n) (hn : ∀ x, ‖f x‖ = ‖x‖)
    (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have h0 : f 0 = 0 := norm_eq_zero.mp (by rw [hn, norm_zero])
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hn, norm_zero] using (continuous_norm.tendsto (0 : V n))
  exact (hs x hx).continuousAt

private lemma openInterior {i j : Disk n → Round n}
    (hq : IsQuotientMap (Sum.elim i j)) (hj : IsEmbedding j)
    (h : Equiv.Perm (Sphere n))
    (hm : ∀ x y, i x = j y ↔ ∃ u : Sphere n, edge u = x ∧ edge (h u) = y) :
    IsOpen (i '' {x | ‖x.val‖ < 1}) := by
  have hc : IsCompact {x : V n | ‖x‖ ≤ 1} := by
    rw [show {x : V n | ‖x‖ ≤ 1} = Metric.closedBall 0 1 by ext; simp]
    exact isCompact_closedBall _ _
  let : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp hc
  suffices i '' {x | ‖x.val‖ < 1} = (range j)ᶜ by
    rw [this]
    exact (isCompact_range hj.continuous).isClosed.isOpen_compl
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩ ⟨y,hy⟩
    obtain ⟨u,rfl,_⟩ := (hm x y).mp hy.symm
    exact (ne_of_lt (show ‖u.val‖ < 1 from hx)) u.property
  · intro hz
    obtain ⟨x|y,rfl⟩ := hq.surjective z
    · refine ⟨x,lt_of_le_of_ne x.property ?_,rfl⟩
      intro he
      let u : Sphere n := ⟨x.val,he⟩
      exact hz ⟨edge (h u), ((hm _ _).mpr ⟨u,rfl,rfl⟩).symm⟩
    · exact (hz ⟨y,rfl⟩).elim

theorem spheres : spheresType := by
  intro n hn h hh
  obtain ⟨i,j,F,G,C,hq,hi,hj,hm,hv,hF,hG,hC,hP⟩ := comparison n hn
  obtain ⟨e,en,er,es⟩ := extension h hh
  have ein (x : V n) : ‖e.symm x‖ = ‖x‖ := by simpa using (en (e.symm x)).symm
  have ec := continuousRadial e en (fun x hx => (es x (.inl hx)).1)
  have eic := continuousRadial e.symm ein (fun x hx => (es x (.inl hx)).2)
  let d : Disk n ≃ₜ Disk n := {
    toFun := fun x => ⟨e x.val, by rw [en]; exact x.property⟩
    invFun := fun x => ⟨e.symm x.val, by rw [ein]; exact x.property⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply _)
    continuous_toFun := (ec.comp continuous_subtype_val).subtype_mk (fun x : Disk n => (en x.val).le.trans x.property)
    continuous_invFun := (eic.comp continuous_subtype_val).subtype_mk (fun x : Disk n => (ein x.val).le.trans x.property) }
  have de (u : Sphere n) : d (edge u) = edge (h u) := by
    apply Subtype.ext
    change e u.val = (h u).val
    simpa only [one_smul] using er u 1 (by norm_num)
  have meet (x y : Disk n) : (i ∘ d) x = j y ↔
      ∃ u : Sphere n, edge u = x ∧ edge (h u) = y := by
    rw [Function.comp_apply, hm]
    constructor
    · rintro ⟨v,hx,hy⟩
      refine ⟨h.symm v, d.injective ?_, ?_⟩
      · rw [de,h.apply_symm_apply,hx]
      · rw [h.apply_symm_apply,hy]
    · rintro ⟨u,rfl,rfl⟩
      exact ⟨h u,(de u).symm,rfl⟩
  have quot : IsQuotientMap (Sum.elim (i ∘ d) j) := by
    let a := d.sumCongr (Homeomorph.refl (Disk n))
    rw [show Sum.elim (i ∘ d) j = Sum.elim i j ∘ a by funext z; cases z <;> rfl]
    exact hq.comp a.isQuotientMap
  refine ⟨i ∘ d,j,F ∘ e,G,C,quot,hi.comp d.isEmbedding,hj,meet,
    fun x => ⟨(hv (d x)).1,(hv x).2.1⟩,openInterior quot hj h meet,?_,hG,?_,?_,?_⟩
  · apply rechart hF ((isOpen_lt continuous_norm continuous_const).inter (isOpen_ne_fun continuous_id continuous_const)) e
    · intro x hx
      change ‖e x‖ < 1
      rw [en]
      exact hx.1
    · intro x hx
      exact ⟨(es x (.inl hx.2)).1,(es (e x) (.inl (norm_ne_zero_iff.mp (by
        rw [en]; exact norm_ne_zero_iff.mpr hx.2)))).2⟩
  · intro u t ht ht'
    have dr : d (radial u t ht') = radial (h u) t ht' :=
      Subtype.ext (er u (1-|t|) (by linarith))
    rw [hC (h u) t ht',Function.comp_apply,dr]
  · have ho : IsOpen {p : V n × ℝ | |p.2| < 1/4} :=
      isOpen_lt continuous_snd.abs continuous_const
    intro p hp
    have ht : |p.2| < 1 := by linarith [hp.2]
    obtain ⟨hc,K,hk,hl,hr⟩ := hP p ⟨hp.1,ht⟩
    refine ⟨hc,K,hk,hl.filter_mono (nhdsWithin_mono _ ?_),?_⟩
    · intro q hq'
      exact ⟨hq'.1,by linarith [hq'.2]⟩
    · have he := hl.self_of_nhdsWithin ⟨hp.1,ht⟩
      have hmem : K (C p) ∈ {q : V n × ℝ | |q.2| < 1/4} := he.symm ▸ hp.2
      filter_upwards [hr,(hk.continuousAt.eventually (ho.eventually_mem hmem)).filter_mono
        nhdsWithin_le_nhds] with z hz hz'
      exact ⟨⟨hz.1.1,hz'⟩,hz.2⟩
  · intro hi'
    apply rechart hF (isOpen_lt continuous_norm continuous_const) e
    · intro x hx
      change ‖e x‖ < 1
      rw [en]
      exact hx
    · exact fun x _ => ⟨(es x (.inr hi')).1,(es _ (.inr hi')).2⟩

end JointTopology.Twisted
