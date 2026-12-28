import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAbsorb
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointTopology.Absorption
open HandleData SmoothManifolds SmoothManifolds.MapData Set Filter Topology
universe u
variable {n : ℕ} {B : Closed.{u} (n-1)} {W Y : Body.{u} n}
local notation "∞ₛ" => (⊤ : ℕ∞)
abbrev Plane := ℝ × ℝ

private theorem localSolve {F : Plane → Plane} (h : ContDiff ℝ ∞ₛ F)
    (p : Plane) (hi : (fderiv ℝ F p).IsInvertible) :
    ∃ V, IsOpen V ∧ F p ∈ V ∧ ∃ G : Plane → Plane, ContDiffOn ℝ ∞ₛ G V ∧
      ∀ y ∈ V, F (G y) = y := by
  have hn : (∞ₛ : WithTop ℕ∞) ≠ 0 := by simp
  have hd := (h.differentiable hn p).hasFDerivAt
  obtain ⟨A,hA⟩ := hi
  rw [← hA] at hd
  let e := h.contDiffAt.toOpenPartialHomeomorph F hd hn
  have hp : F p ∈ e.target := h.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd hn
  have he : e.symm (F p) = p := e.left_inv (h.contDiffAt.mem_toOpenPartialHomeomorph_source hd hn)
  have ev : ∀ᶠ y in 𝓝 (F p), (fderiv ℝ F (e.symm y)).IsInvertible := by
    have a := (h.continuous_fderiv hn).continuousAt.comp (e.continuousAt_symm hp)
    apply a.eventually
    rw [Function.comp_apply,he]
    exact ContinuousLinearMap.IsInvertible.eventually_nhds ⟨A,hA⟩
  obtain ⟨V,hV,ho,hm⟩ := mem_nhds_iff.mp (ev.and (e.open_target.eventually_mem hp))
  refine ⟨V,ho,hm,e.symm,?_,fun y hy => e.right_inv (hV hy).2⟩
  intro y hy
  obtain ⟨⟨D,hD⟩,ht⟩ := hV hy
  have hd' := (h.differentiable hn (e.symm y)).hasFDerivAt
  rw [← hD] at hd'
  exact (e.contDiffAt_symm ht (f₀' := D) hd' h.contDiffAt).contDiffWithinAt

def shear (ρ : ℝ → ℝ) (p : Plane) : Plane := (p.1,p.2 + p.1 * ρ p.2)

private lemma shearSmooth {ρ : ℝ → ℝ} (h : ContDiff ℝ ∞ₛ ρ) :
    ContDiff ℝ ∞ₛ (shear ρ) :=
  contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.mul (h.comp contDiff_snd)))

private lemma shearReg {ρ : ℝ → ℝ} (h : ContDiff ℝ ∞ₛ ρ) (m : Monotone ρ)
    (p : Plane) (hp : 0 ≤ p.1) : (fderiv ℝ (shear ρ) p).IsInvertible := by
  have a : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have b : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have c := (h.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p b
  have hd := a.prodMk (b.add (a.mul c))
  let L := fderiv ℝ (shear ρ) p
  have hl : L.toLinearMap.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change fderiv ℝ (shear ρ) p v = 0 at hv
    erw [hd.fderiv] at hv
    have h1 : v.1 = 0 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    change v.2 + (p.1 * (deriv ρ p.2 * v.2) + ρ p.2 * v.1) = 0 at h2
    have pos : 0 < 1 + p.1 * deriv ρ p.2 := by
      exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp m.deriv_nonneg)
    exact Prod.ext h1 ((mul_eq_zero.mp (show (1 + p.1 * deriv ρ p.2) * v.2 = 0 by
      rw [h1, mul_zero, add_zero] at h2
      rw [add_mul, one_mul, mul_assoc]; exact h2)).resolve_left pos.ne')
  exact ⟨ContinuousLinearEquiv.ofBijective L hl (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hl))),rfl⟩

private lemma germId (X : Body.{u} n) (x : X.X) : Germ X X id x := by
  refine ⟨continuousAt_id, ?_⟩
  intro c hc d hd hx hy
  obtain ⟨U,ho,hm,G,hG,he⟩ :=
    (X.smooth.smoothStructure.property.1.2 c hc d hd).1 (c x)
      ⟨c.map_source hx, by simpa [c.left_inv hx] using (show x ∈ d.source from hy)⟩
  refine ⟨U,ho,hm,G,hG,?_⟩
  filter_upwards [c.open_source.mem_nhds hx, d.open_source.mem_nhds hy,
    (continuous_subtype_val.continuousAt.comp (c.continuousAt hx)).eventually
      (ho.eventually_mem hm)] with y h1 h2 h3
  have eq := he (c y) ⟨c.map_source h1, by change c.symm (c y) ∈ d.source; rw [c.left_inv h1]; exact h2⟩ h3
  change G (c y).val = (d (c.symm (c y))).val at eq
  rw [c.left_inv h1] at eq
  exact eq

private lemma germCongr {f g : W.X → Y.X} {x : W.X}
    (h : Germ W Y f x) (e : f =ᶠ[𝓝 x] g) : Germ W Y g x := by
  refine ⟨h.1.congr e, ?_⟩
  intro c hc d hd hx hy
  rw [← e.eq_of_nhds] at hy
  obtain ⟨U,o,m,G,s,a⟩ := h.2 c hc d hd hx hy
  exact ⟨U,o,m,G,s,a.trans (e.mono fun y hy => congrArg (fun z => (d z).val) hy)⟩

private lemma scalarComp {a t : W.X → ℝ} {x : W.X} (ha : Scalar W a x)
    (ht : Scalar W t x) {V : Set Plane} (o : IsOpen V) (m : (a x,t x) ∈ V)
    {G : Plane → Plane} (hg : ContDiffOn ℝ ∞ₛ G V) {s : W.X → ℝ}
    (eq : ∀ᶠ y in 𝓝 x, (a y,t y) ∈ V → (G (a y,t y)).2 = s y) : Scalar W s x := by
  intro c hc hx
  obtain ⟨U,ou,mu,A,hA,eA⟩ := ha c hc hx
  obtain ⟨R,orr,mr,T,hT,eT⟩ := ht c hc hx
  let H := fun z => (A z,T z)
  have hs : ContDiffOn ℝ ∞ₛ H (U ∩ R) :=
    (hA.mono inter_subset_left).prodMk (hT.mono inter_subset_right)
  have mem : H (c x).val ∈ V := by
    change (A (c x).val,T (c x).val) ∈ V
    rw [show A (c x).val = a x from eA.eq_of_nhds, show T (c x).val = t x from eT.eq_of_nhds]
    exact m
  have op := hs.continuousOn.isOpen_inter_preimage (ou.inter orr) o
  refine ⟨_,op,⟨⟨mu,mr⟩,mem⟩,_,(hg.comp (hs.mono inter_subset_left)
    (fun z hz => hz.2)).snd,?_⟩
  filter_upwards [eq,eA,eT,(continuous_subtype_val.continuousAt.comp (c.continuousAt hx)).eventually
    (op.eventually_mem ⟨⟨mu,mr⟩,mem⟩)] with y e ay ty h
  have ey : H (c y).val = (a y,t y) := Prod.ext ay ty
  have hy : H (c y).val ∈ V := h.2
  change (G (H (c y).val)).2 = _
  rw [ey] at hy ⊢
  exact e hy

structure Cut (d : ℝ) where
  r : ℝ → ℝ
  sm : ContDiff ℝ ∞ₛ r
  mono : Monotone r
  lo : ∀ t, t ≤ -d/2 → r t = 0
  hi : ∀ t, -d/4 ≤ t → r t = 1

def cutoff (d : ℝ) (hd : 0 < d) : Cut d where
  r t := Real.smoothTransition ((t + d/2) / (d/4))
  sm := Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  mono := Real.smoothTransition.monotone.comp (fun _ _ h =>
    div_le_div_of_nonneg_right (add_le_add_left h _) (by linarith))
  lo t h := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  hi t h := Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0 < d/4)).mpr
    (by linarith))

namespace Extension
variable (E : Extension B W Y) (C : Cut E.d)
def up (b : B.X) (t : ℝ) := t + E.len b * C.r t

lemma increasing (b : B.X) : StrictMono (E.up C b) := fun _ _ h =>
  add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (C.mono h.le) (E.nonneg b))

lemma ends (b : B.X) : E.up C b (-E.d) = -E.d ∧ E.up C b 0 = E.len b := by
  have := E.pos
  simp [up,C.lo _ (show -E.d ≤ -E.d/2 by linarith),C.hi _ (show -E.d/4 ≤ 0 by linarith)]

lemma maps (b : B.X) {t : ℝ} (h : t ∈ Ioc (-E.d) 0) :
    E.up C b t ∈ Ioc (-E.d) (E.len b) := by
  exact ⟨(E.ends C b).1 ▸ E.increasing C b h.1,
    (E.increasing C b).monotone h.2 |>.trans_eq (E.ends C b).2⟩

lemma onto (b : B.X) {s : ℝ} (hs : s ∈ Ioc (-E.d) (E.len b)) :
    ∃ t ∈ Ioc (-E.d) 0, E.up C b t = s := by
  have h : Continuous (E.up C b) := continuous_id.add (continuous_const.mul C.sm.continuous)
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc (neg_nonpos.mpr E.pos.le) h.continuousOn
    (show s ∈ Icc (E.up C b (-E.d)) (E.up C b 0) by
      rw [(E.ends C b).1,(E.ends C b).2]; exact ⟨hs.1.le,hs.2⟩)
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2⟩,et⟩
  rintro rfl
  exact hs.1.ne ((E.ends C b).1.symm.trans et)

def down (b : B.X) (s : ℝ) : ℝ := by
  classical
  exact if h : s ∈ Ioc (-E.d) (E.len b) then (E.onto C b h).choose else 0

lemma back (b : B.X) {s : ℝ} (h : s ∈ Ioc (-E.d) (E.len b)) :
    E.down C b s ∈ Ioc (-E.d) 0 ∧ E.up C b (E.down C b s) = s := by
  unfold down
  rw [dite_eq_left h]
  exact (E.onto C b h).choose_spec

lemma downSmooth {X : Body.{u} n} {x : X.X} {b : X.X → B.X} {t : X.X → ℝ}
    (hb : BaseGerm B X b x) (ht : Scalar X t x)
    (hv : ∀ᶠ y in 𝓝 x, t y ∈ Ioc (-E.d) (E.len (b y))) :
    Scalar X (fun y => E.down C (b y) (t y)) x := by
  let p : Plane := (E.len (b x), E.down C (b x) (t x))
  obtain ⟨V,o,m,G,hG,hq⟩ := localSolve (shearSmooth C.sm) p
    (shearReg C.sm C.mono p (E.nonneg _))
  have ep : shear C.r p = (E.len (b x), t x) :=
    Prod.ext rfl (E.back C _ hv.self_of_nhds).2
  rw [ep] at m
  apply scalarComp (E.smooth X b x hb) ht o m hG
  filter_upwards [hv] with y hy
  intro h
  let z : Plane := (E.len (b y),t y)
  have eq := hq z h
  have eq1 : (G z).1 = E.len (b y) := congrArg Prod.fst eq
  have eq2 : (G z).2 + (G z).1 * C.r (G z).2 = t y := congrArg Prod.snd eq
  rw [eq1] at eq2
  exact (E.increasing C (b y)).injective (eq2.trans (E.back C _ hy).2.symm)

lemma construct : ∃ f : W.X → Y.X, EqOn f E.old E.U ∧
    ∀ b t, t ∈ Ioc (-E.d) 0 → f (E.inner.j b t) = E.full.j b (E.up C b t) := by
  have ex (x : W.X) : ∃ y : Y.X, (x ∈ E.U → y = E.old x) ∧
      ∀ b t, t ∈ Ioc (-E.d) 0 → x = E.inner.j b t → y = E.full.j b (E.up C b t) := by
    rcases E.cover x with h | ⟨b,t,ht,rfl⟩
    · refine ⟨E.old x,fun _ => rfl,?_⟩
      rintro b t ht rfl
      rw [E.glue b t ht]
      simp [up,C.lo t ((E.deep b t ht).mp h).le]
    · refine ⟨E.full.j b (E.up C b t),?_,?_⟩
      · intro h
        rw [E.glue b t ht]
        simp [up,C.lo t ((E.deep b t ht).mp h).le]
      · intro c s hs eq
        obtain ⟨rfl,rfl⟩ := E.inner.inj _ _ _ _ ht hs eq
        rfl
  choose f hf using ex
  exact ⟨f,fun x hx => (hf x).1 hx,fun b t ht => (hf _).2 b t ht rfl⟩

variable {E C} {f : W.X → Y.X}

lemma bij (hf : EqOn f E.old E.U)
    (hc : ∀ b t, t ∈ Ioc (-E.d) 0 → f (E.inner.j b t) = E.full.j b (E.up C b t)) :
    Function.Bijective f := by
  have mixed {x : W.X} (hx : x ∈ E.U) {b : B.X} {t : ℝ} (ht : t ∈ Ioc (-E.d) 0)
      (eq : f x = f (E.inner.j b t)) : x = E.inner.j b t := by
    rw [hf hx,hc b t ht] at eq
    have small := E.overlap b _ (E.maps C b ht) ⟨x,hx,eq⟩
    have le : t ≤ -E.d/2 := by
      apply (E.increasing C b).le_iff_le.mp
      simpa [up,C.lo _ le_rfl] using small.le
    apply E.injective
    rw [eq,E.glue b t ht]
    simp [up,C.lo _ le]
  constructor
  · intro x y eq
    rcases E.cover x with hx | ⟨b,t,ht,rfl⟩ <;>
      rcases E.cover y with hy | ⟨c,s,hs,rfl⟩
    · rw [hf hx,hf hy] at eq
      exact E.injective eq
    · exact mixed hx hs eq
    · exact (mixed hy ht eq.symm).symm
    · rw [hc b t ht,hc c s hs] at eq
      obtain ⟨rfl,h⟩ := E.full.inj _ _ _ _ (E.maps C b ht) (E.maps C c hs) eq
      rw [(E.increasing C b).injective h]
  · intro y
    rcases E.enlarged y with ⟨x,hx,rfl⟩ | ⟨b,s,hs,rfl⟩
    · exact ⟨x,hf hx⟩
    obtain ⟨t,ht,rfl⟩ := E.onto C b hs
    exact ⟨_,hc b t ht⟩

lemma forward (hf : EqOn f E.old E.U)
    (hc : ∀ b t, t ∈ Ioc (-E.d) 0 → f (E.inner.j b t) = E.full.j b (E.up C b t)) :
    IsSmooth W.smooth Y.smooth f := by
  intro x
  rcases E.cover x with hx | hx
  · apply germCongr ((E.unchanged W id x hx).mp (germId W x))
    filter_upwards [E.opened.mem_nhds hx] with y hy
    exact (hf hy).symm
  obtain ⟨b,t,hb,ht,ev⟩ := (E.inner.test W id x hx).mp (germId W x)
  have point := ev.self_of_nhds
  apply (E.full.test W f x ⟨b x,_,E.maps C _ point.1,
    (congrArg f point.2).trans (hc _ _ point.1)⟩).mpr
  refine ⟨b,fun y => E.up C (b y) (t y),hb,?_,?_⟩
  · exact scalarComp (E.smooth W b x hb) ht isOpen_univ (mem_univ _)
      (shearSmooth C.sm).contDiffOn (Eventually.of_forall fun _ _ => rfl)
  · filter_upwards [ev] with y hy
    exact ⟨E.maps C _ hy.1,(congrArg f hy.2).trans (hc _ _ hy.1)⟩

lemma backward (hf : EqOn f E.old E.U)
    (hc : ∀ b t, t ∈ Ioc (-E.d) 0 → f (E.inner.j b t) = E.full.j b (E.up C b t))
    {g : Y.X → W.X} (hg : Function.LeftInverse g f) :
    IsSmooth Y.smooth W.smooth g := by
  intro x
  rcases E.enlarged x with hx | hx
  · have h : ∀ y ∈ E.old '' E.U, g y ∈ E.U ∧ E.old (g y) = y := by
      rintro _ ⟨z,hz,rfl⟩
      have eq : g (E.old z) = z := (congrArg g (hf hz).symm).trans (hg z)
      rw [eq]
      exact ⟨hz,rfl⟩
    apply (E.unchanged Y g x (h x hx).1).mpr
    apply germCongr (germId Y x)
    filter_upwards [E.imageOpen.mem_nhds hx] with y hy
    exact (h y hy).2.symm
  have backEq (b : B.X) (s : ℝ) (hs : s ∈ Ioc (-E.d) (E.len b)) :
      g (E.full.j b s) = E.inner.j b (E.down C b s) := by
    have eq := hc b _ (E.back C b hs).1
    rw [(E.back C b hs).2] at eq
    exact (congrArg g eq.symm).trans (hg _)
  obtain ⟨b,t,hb,ht,ev⟩ := (E.full.test Y id x hx).mp (germId Y x)
  have point := ev.self_of_nhds
  apply (E.inner.test Y g x ⟨b x,_,(E.back C _ point.1).1,
    (congrArg g point.2).trans (backEq _ _ point.1)⟩).mpr
  refine ⟨b,fun y => E.down C (b y) (t y),hb,
    E.downSmooth C hb ht (ev.mono fun _ hy => hy.1),?_⟩
  filter_upwards [ev] with y hy
  exact ⟨(E.back C _ hy.1).1,(congrArg g hy.2).trans (backEq _ _ hy.1)⟩
end Extension

theorem absorb : absorbType.{u} := by
  intro n B W Y E
  let C := cutoff E.d E.pos
  obtain ⟨f,hf,hc⟩ := E.construct C
  let e := Equiv.ofBijective f (Extension.bij hf hc)
  exact ⟨f,C.r,⟨Extension.forward hf hc,e.symm,
    Extension.backward hf hc e.left_inv,e.left_inv,e.right_inv⟩,
    hf,C.sm,C.mono,C.lo,C.hi,fun b => ⟨E.increasing C b,hc b⟩⟩

end JointTopology.Absorption
