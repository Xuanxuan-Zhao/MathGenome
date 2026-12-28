import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SModelRadii
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace JointTopology.Surgery.ModelRadii
open HandleData SmoothHandle Set Filter Topology
open scoped ContDiff

private def mix (a l : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  f x + Real.smoothTransition ((x-a)/l) * (g x - f x)

variable {a l : ℝ} {f g : ℝ → ℝ}
private lemma mixLow (hl : 0 < l) {x : ℝ} (hx : x ≤ a) :
    mix a l f g x = f x := by
  simp [mix, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hl.le)]

private lemma mixHigh (hl : 0 < l) {x : ℝ} (hx : a+l ≤ x) :
    mix a l f g x = g x := by
  rw [mix, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hl).mpr (by linarith))]
  ring

private lemma mixSmooth (a l : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (mix a l f g) := by unfold mix; fun_prop

private lemma mixPos (hl : 0 < l) {x : ℝ} (hf : 0 < deriv f x) (hg : 0 < deriv g x)
    (h : f x ≤ g x) : 0 < deriv (mix a l f g) x := by
  let t := fun y : ℝ => Real.smoothTransition ((y-a)/l)
  have ht : Monotone t := fun u v huv => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hl.le)
  have hs : ContDiff ℝ ∞ t := by unfold t; fun_prop
  have df := (differentiableAt_of_deriv_ne_zero hf.ne').hasDerivAt
  have dg := (differentiableAt_of_deriv_ne_zero hg.ne').hasDerivAt
  have dt := (hs.differentiable (by simp) x).hasDerivAt
  change 0 < deriv (f + t * (g - f)) x
  rw [(df.add (dt.mul (dg.sub df))).deriv]
  simp only [Pi.sub_apply]
  have h0 : 0 ≤ t x := Real.smoothTransition.nonneg _
  have h1 : t x ≤ 1 := Real.smoothTransition.le_one _
  have hn := mul_nonneg (ht.deriv_nonneg (x := x)) (sub_nonneg.mpr h)
  rcases h0.eq_or_lt with e|e
  · rw [← e]; linarith
  nlinarith [mul_pos e hg]

variable {s r ε b c : ℝ}
private lemma stretch (hs : 0 < s) :
    ∃ η : ℝ ≃ₜ ℝ, StrictMono η ∧ (∀ x, x ≤ s/25 → η x = 5*x) ∧
      (∀ x, s/2 ≤ x → η x = x) ∧ ContDiff ℝ ∞ η ∧ ∀ x, 0 < deriv η x := by
  let F := mix (s/5) (s/5) (fun x => x/5) id
  have hl : 0 < s/5 := by positivity
  have low (x) (hx : x ≤ s/5) : F x = x/5 := mixLow hl hx
  have high (x) (hx : s/2 ≤ x) : F x = x := mixHigh hl (by linarith : s/5+s/5 ≤ x)
  have sm : ContDiff ℝ ∞ F := mixSmooth _ _ (by fun_prop) contDiff_id
  have pos (x) : 0 < deriv F x := by
    have d : 0 < deriv (fun x : ℝ => x/5) x := by simp
    rcases lt_or_ge x 0 with hx|hx
    · have he : F =ᶠ[𝓝 x] (fun x => x/5) :=
        (gt_mem_nhds (hx.trans hl)).mono fun y hy => low y (le_of_lt hy)
      rwa [he.deriv_eq]
    exact mixPos hl d (by simp) (by dsimp; linarith)
  have sur : Function.Surjective F := by
    intro y
    let u := min (5*y) 0
    let v := max y (s/2)
    have hu : u ≤ 0 := min_le_right _ _
    have hv : s/2 ≤ v := le_max_right _ _
    obtain ⟨x,_,e⟩ := intermediate_value_Icc (show u ≤ v by linarith) sm.continuous.continuousOn
      (show y ∈ Icc (F u) (F v) by
        rw [low u (by linarith), high v hv]
        exact ⟨by linarith [show u ≤ 5*y from min_le_left _ _], le_max_left _ _⟩)
    exact ⟨x,e⟩
  let e := (strictMono_of_deriv_pos pos).orderIsoOfSurjective F sur
  let H := e.toHomeomorph
  have dh (x) : HasDerivAt H (deriv F x) x := (sm.differentiable (by simp) x).hasDerivAt
  refine ⟨H.symm, e.symm.strictMono, ?_, ?_, H.contDiff_symm_deriv
    (fun x => (pos x).ne') dh sm, ?_⟩
  · intro x hx
    apply H.injective
    rw [H.apply_symm_apply]
    change x = F (5*x)
    rw [low _ (by linarith)]
    ring
  · intro x hx
    apply H.injective
    rw [H.apply_symm_apply]
    exact (high x hx).symm
  · intro x
    rw [(HasDerivAt.of_local_left_inverse (H.symm.continuous.continuousAt)
      (dh (H.symm x)) (pos _).ne' (Eventually.of_forall H.apply_symm_apply)).deriv]
    exact inv_pos.mpr (pos _)

private lemma triangular (F : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry F))
    (hm : ∀ u, StrictMono (F u)) (hs : ∀ u, Function.Surjective (F u)) :
    ∃ H : Plane ≃ₜ Plane, ∀ p, H p = (p.1, F p.1 p.2) := by
  let e (u) := (hm u).orderIsoOfSurjective (F u) (hs u)
  let G (p : Plane) := (e p.1).symm p.2
  have cg : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have h : F p.1 a < p.2 := (e p.1).lt_symm_apply.mp ha
      have ca : Continuous (fun z : Plane => F z.1 a) :=
        hc.comp (continuous_fst.prodMk continuous_const)
      filter_upwards [isOpen_lt ca continuous_snd |>.mem_nhds h] with z hz
      exact (e z.1).lt_symm_apply.mpr hz
    · intro a ha
      have h : p.2 < F p.1 a := (e p.1).symm_apply_lt.mp ha
      have ca : Continuous (fun z : Plane => F z.1 a) :=
        hc.comp (continuous_fst.prodMk continuous_const)
      filter_upwards [isOpen_lt continuous_snd ca |>.mem_nhds h] with z hz
      exact (e z.1).symm_apply_lt.mpr hz
  refine ⟨{ toFun := fun p => (p.1, e p.1 p.2)
            invFun := fun p => (p.1, G p)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := continuous_fst.prodMk hc
            continuous_invFun := continuous_fst.prodMk cg }, fun _ => rfl⟩
  · intro p; simp [G]
  · intro p; simp [G]

private lemma changeAngle (B : Profile r s) (hs : 0 < s) (hr : s < r) (hb : Balanced B)
    (η : ℝ ≃ₜ ℝ) (hm : StrictMono η) (hz : η 0 = 0) (hi : ∀ x, s/2 ≤ x → η x = x) :
    ∃ B' : Profile r s, B'.φ = B.φ ∧
    ∀ p : angle r, p.val.1 + p.val.2 = -|p.val.1 - p.val.2| →
      let d := p.val.1 - p.val.2
      let d' := if d ≤ 0 then d else η d
      let z := (B'.change p).val
      z.1 - z.2 = d' ∧ z.1 + z.2 = -B.φ (-d') := by
  let χ := fun u : ℝ => Real.smoothTransition (1 - |u|/(s/2))
  let g := fun v : ℝ => max v 0 - η (max (-v) 0)
  have gl (v : ℝ) (hv : v ≤ 0) : g v = -η (-v) := by
    simp [g,max_eq_right hv,max_eq_left (neg_nonneg.mpr hv)]
  have gu (v : ℝ) (hv : 0 ≤ v) : g v = v := by
    simp [g,max_eq_left hv,max_eq_right (neg_nonpos.mpr hv),hz]
  have gm : StrictMono g := by
    intro x y h
    rcases le_total 0 x with hx|hx
    · rwa [gu x hx,gu y (hx.trans h.le)]
    rcases le_total y 0 with hy|hy
    · rw [gl x hx,gl y hy]; exact neg_lt_neg (hm (neg_lt_neg h))
    rw [gl x hx,gu y hy]
    rcases hx.eq_or_lt with e|e
    · simp [e,hz] at *; assumption
    have := hm (neg_pos.mpr e)
    linarith
  let F := fun u v : ℝ => v + χ u * (g v - v)
  have fl (u v : ℝ) (hv : v ≤ -(s/2)) : F u v = v := by
    simp [F,gl v (by linarith), hi (-v) (by linarith)]
  have fu (u v : ℝ) (hv : 0 ≤ v) : F u v = v := by simp [F,gu v hv]
  have fm (u : ℝ) : StrictMono (F u) := by
    intro x y h
    have h0 : 0 ≤ χ u := Real.smoothTransition.nonneg _
    have h1 : χ u ≤ 1 := Real.smoothTransition.le_one _
    unfold F
    rcases h0.eq_or_lt with e|e
    · simpa [← e]
    nlinarith [mul_pos e (sub_pos.mpr (gm h)),mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h.le)]
  have cf : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F χ g
    fun_prop
  have fs (u : ℝ) : Function.Surjective (F u) := by
    intro y
    have cc : Continuous (F u) := cf.comp (continuous_const.prodMk continuous_id)
    obtain ⟨v,_,e⟩ := intermediate_value_Icc
      (show min y (-(s/2)) ≤ max y 0 from (min_le_left _ _).trans (le_max_left _ _))
      cc.continuousOn (show y ∈ Icc _ _ by
        rw [fl u _ (min_le_right _ _),fu u _ (le_max_right _ _)]
        exact ⟨min_le_left _ _,le_max_left _ _⟩)
    exact ⟨v,e⟩
  obtain ⟨H,hH⟩ := triangular F cf fm fs
  have mem (p : Plane) : p ∈ angle r ↔ H p ∈ angle r := by
    rw [hH]
    have lo := fl p.1 (-r) (by linarith)
    have up := fu p.1 r (by linarith)
    have ze := fu p.1 0 le_rfl
    simp only [angle,square,mem_ofPred_eq,abs_lt]
    have m := fm p.1
    have l : F p.1 (-r) < F p.1 p.2 ↔ -r < p.2 := m.lt_iff_lt
    have u : F p.1 p.2 < F p.1 r ↔ p.2 < r := m.lt_iff_lt
    have z : F p.1 0 ≤ F p.1 p.2 ↔ 0 ≤ p.2 := m.le_iff_le
    rw [lo] at l
    rw [up] at u
    rw [ze] at z
    rw [l,u,z]
  let E : angle r ≃ₜ angle r := H.subtype mem
  have ev (p : angle r) : (E p).val = (p.val.1,F p.val.1 p.val.2) := hH _
  have fix (p : angle r) (hp : p.val ∉ square (s/2)) : E p = p := by
    apply Subtype.ext
    rw [ev]
    by_cases h : |p.val.1| < s/2
    · have hv : s/2 ≤ |p.val.2| := le_of_not_gt fun k => hp ⟨h,k⟩
      rcases le_total 0 p.val.2 with k|k
      · rw [fu _ _ k]
      · rw [abs_of_nonpos k] at hv
        rw [fl _ _ (by linarith)]
    have he : χ p.val.1 = 0 := Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((le_div_iff₀ (by positivity : 0 < s/2)).mpr (by linarith)))
    simp [F,he]
  let B' : Profile r s := { B with
    change := E.trans B.change
    fixed := by intro p hp; rw [Homeomorph.trans_apply,fix p hp]; exact B.fixed p hp }
  refine ⟨B',rfl,?_⟩
  intro p hp
  dsimp only
  have aux : (E p).val.1 + (E p).val.2 = -|(E p).val.1 - (E p).val.2| ∧
      (E p).val.1 - (E p).val.2 =
        (if p.val.1 - p.val.2 ≤ 0 then p.val.1 - p.val.2 else η (p.val.1 - p.val.2)) := by
    rw [ev]
    dsimp
    split
    next h =>
      rw [abs_of_nonpos h] at hp
      rw [fu _ _ (by linarith),abs_of_nonpos h]
      exact ⟨hp,rfl⟩
    next h =>
      rw [abs_of_pos (by linarith : 0 < p.val.1 - p.val.2)] at hp
      have he : p.val.1 = 0 := by linarith
      have hn : 0 ≤ η (-p.val.2) := hz ▸ hm.monotone (by linarith : 0 ≤ -p.val.2)
      simp [he,F,χ,gl _ (by linarith : p.val.2 ≤ 0),abs_of_nonneg hn]
  have h := hb (E p) aux.1
  dsimp only at h
  rw [aux.2] at h
  exact h

/-- Smooth extension of the nonnegative solution to y(a+y)=x. -/
private lemma root (ha : 0 < a) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ ∀ x, 0 ≤ x →
      0 ≤ R x ∧ R x * (a + R x) = x ∧ 0 < deriv R x ∧
      R x = (Real.sqrt (a^2+4*x)-a)/2 := by
  let t := fun x => Real.smoothTransition ((x+a^2/8)/(a^2/16))
  let F := fun x => a^2+4*x*t x
  have fp (x) : 0 < F x := by
    have hs := sq_pos_of_pos ha
    unfold F
    rcases le_total x (-(a^2/8)) with h|h
    · have ht : t x = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      rw [ht]; linarith
    have hl : 0 ≤ t x := Real.smoothTransition.nonneg _
    have hu : t x ≤ 1 := Real.smoothTransition.le_one _
    nlinarith [mul_nonneg (show 0 ≤ x+a^2/8 by linarith) hl,mul_le_mul_of_nonneg_left hu hs.le]
  let R := fun x => (Real.sqrt (F x)-a)/2
  have sm : ContDiff ℝ ∞ F := by unfold F t; fun_prop
  refine ⟨R, ((sm.sqrt (fun x => (fp x).ne')).sub contDiff_const).div_const _, ?_⟩
  intro x hx
  have he : F =ᶠ[𝓝 x] (fun y => a^2+4*y) := by
    filter_upwards [lt_mem_nhds (show -(a^2/16) < x by nlinarith [sq_pos_of_pos ha])] with y hy
    have ht : t y = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by positivity : 0 < a^2/16)).mpr (by linarith))
    simp [F,ht]
  have hd : HasDerivAt F (0 + 4*1) x :=
    ((hasDerivAt_const x (a^2)).add ((hasDerivAt_id' x).const_mul 4)).congr_of_eventuallyEq he
  have dr : HasDerivAt R _ x := ((hd.sqrt (fp x).ne').sub_const a).div_const 2
  have eq : R x = (Real.sqrt (a^2+4*x)-a)/2 := by unfold R; rw [he.eq_of_nhds]
  refine ⟨?_,?_,?_,eq⟩
  · rw [eq]
    exact div_nonneg (sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith))) (by norm_num)
  · rw [eq]
    linear_combination Real.sq_sqrt (show 0 ≤ a^2+4*x by positivity) / 4
  · rw [dr.deriv]
    have := fp x
    positivity

private lemma uniqueRoot {x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x*(a+x) = y*(a+y)) : x = y := by
  have z : (x-y)*(a+x+y) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by positivity))

private lemma coordinate (he : 0 < ε) (he' : ε < 1/2) (hb : 4*ε^2 < b) (hc : 0 < c) :
    let L := (QuadraticData.radius (-1) b)^2
    ∃ t : ℝ → ℝ, ContDiff ℝ ∞ t ∧ t 0 = 0 ∧
      (∀ v, 0 ≤ v → 0 < deriv t v) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, t (L*x*(1+L*x)) = ε/4*x) ∧
      (∀ v, b ≤ v → ε/4 ≤ t v) ∧
      (∀ v, b+c ≤ v → t v * (ε+t v) = v) := by
  have bp : 0 < b := by linarith [sq_nonneg ε]
  obtain ⟨R,hR,rR⟩ := root (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨S,hS,rS⟩ := root he
  let L := R b
  obtain ⟨hl,eq,_,form⟩ := rR b bp.le
  have leq : L*(1+L) = b := eq
  have lp : 0 < L := by unfold L; nlinarith
  have hL : (QuadraticData.radius (-1) b)^2 = L := by
    unfold QuadraticData.radius
    rw [neg_sq, ← sub_eq_add_neg, ← form, Real.sq_sqrt hl]
  dsimp only
  rw [hL]
  let d := ε/4
  have dp : 0 < d := by unfold d; positivity
  let f := fun v => d/L * R v
  let l := min c b
  have pl : 0 < l := lt_min hc bp
  let t := mix b l f S
  have sm : ContDiff ℝ ∞ t := mixSmooth _ _ (by unfold f; fun_prop) hS
  have pos (v) (hv : 0 ≤ v) : 0 < deriv t v := by
    obtain ⟨pr,er,dr,_⟩ := rR v hv
    obtain ⟨ps,es,ds,_⟩ := rS v hv
    have df : 0 < deriv f v := by
      unfold f
      rw [deriv_const_mul _ (hR.differentiable (by simp) v)]
      positivity
    rcases lt_or_ge v b with k|k
    · have h : t =ᶠ[𝓝 v] f := (gt_mem_nhds k).mono fun _ h => mixLow pl (le_of_lt h)
      rwa [h.deriv_eq]
    rcases lt_or_ge (b+l) v with u|u
    · have h : t =ᶠ[𝓝 v] S := (lt_mem_nhds u).mono fun _ h => mixHigh pl (le_of_lt h)
      rwa [h.deriv_eq]
    apply mixPos pl df ds
    have rv : R v ≤ 2*L := by
      by_contra! h
      have vv : v ≤ 2*b := by linarith [show l ≤ b from min_le_right _ _]
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < R v + 2*L by positivity)]
    have fv : f v ≤ 2*d := calc
      _ ≤ d/L*(2*L) := mul_le_mul_of_nonneg_left rv (by positivity)
      _ = _ := by field_simp
    apply fv.trans
    by_contra! h
    unfold d at h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ε + 2*(ε/4) + S v by positivity)]
  have low (x) (hx : x ∈ Icc (0 : ℝ) 1) : t (L*x*(1+L*x)) = d*x := by
    obtain ⟨hx,ux⟩ := hx
    have v : L*x*(1+L*x) ≤ b := by rw [← leq]; gcongr <;> nlinarith
    have p : 0 ≤ L*x*(1+L*x) := by positivity
    obtain ⟨pr,er,_⟩ := rR _ p
    unfold t
    rw [mixLow pl v]
    unfold f
    rw [uniqueRoot zero_lt_one pr (by positivity : 0 ≤ L*x) er]
    field_simp
  have mono := (strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) sm.continuous.continuousOn
    (fun x hx => pos x (interior_subset hx))).monotoneOn
  refine ⟨t,sm,?_,pos,low,?_,?_⟩
  · simpa using low 0 (by simp)
  · intro v hv
    have q := low 1 (by simp)
    simp only [mul_one,leq] at q
    change d ≤ t v
    rw [← q]
    exact mono (show b ∈ Ici (0 : ℝ) from bp.le) (show v ∈ Ici (0 : ℝ) from bp.le.trans hv) hv
  · intro v hv
    unfold t
    rw [mixHigh pl (by linarith [show l ≤ c from min_le_left _ _] : b+l ≤ v)]
    exact (rS v (by linarith)).2.1

private def graph (B : Profile r s) (ε w : ℝ) :=
  (ε+ε/4+w)*(ε/4+(B.φ (-w)+w)/2)

private lemma graphPos (B : Profile r s) (he : 0 < ε) {w : ℝ}
    (hw : 0 ≤ ε+ε/4+w) : 0 < deriv (graph B ε) w := by
  have d := (B.smooth.differentiable (by simp) (-w)).hasDerivAt.comp w (hasDerivAt_id' w).neg
  have h : HasDerivAt (graph B ε) _ w :=
    ((hasDerivAt_id' w).const_add (ε+ε/4)).mul
      ((((d.add (hasDerivAt_id' w)).div_const 2)).const_add (ε/4))
  rw [h.deriv]
  obtain ⟨hl,_,hd,_⟩ := B.bounds (-w)
  have pos : 0 < ε/4+(B.φ (-w)+w)/2 := by linarith [le_abs_self (-w)]
  have nn : 0 ≤ (deriv B.φ (-w)*(-1)+1)/2 := by linarith [(abs_le.mp hd).2]
  exact add_pos_of_pos_of_nonneg (mul_pos one_pos pos) (mul_nonneg hw nn)

theorem synchronize : synchronizeType := by
  intro r s ε b c B hs hr hr' he he' hb hc hB
  obtain ⟨η,hm,low,high,sm,pos⟩ := stretch hs
  have hz : η 0 = 0 := by simpa using low 0 (by positivity)
  obtain ⟨B',hφ,angleEq⟩ := changeAngle B hs hr hB η hm hz high
  obtain ⟨t,st,tz,dt,tx,tb,ti⟩ := coordinate he he' hb hc
  let D := ε/4
  let A := ε+D
  let w := fun v => η (t v - D)
  let β := fun v => t v * (ε + t v)
  let α := graph B ε ∘ w
  have dp : 0 < D := by unfold D; positivity
  have bp : 0 < b := by linarith [sq_nonneg ε]
  have w0 : w 0 = -A := by
    unfold w A D
    rw [tz,low _ (by linarith)]
    ring
  have sw : ContDiff ℝ ∞ w := sm.comp (st.sub contDiff_const)
  have dw (v) (hv : 0 ≤ v) : 0 < deriv w v := by
    have h : HasDerivAt w _ v := ((sm.differentiable (by simp) (t v-D)).hasDerivAt).comp v
      (((st.differentiable (by simp) v).hasDerivAt).sub_const D)
    rw [h.deriv]
    exact mul_pos (pos _) (dt v hv)
  have nonneg (g : ℝ → ℝ) (sg : ContDiff ℝ ∞ g) (dg : ∀ v, 0 ≤ v → 0 < deriv g v)
      (v : ℝ) (hv : 0 ≤ v) : g 0 ≤ g v :=
    (strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) sg.continuous.continuousOn
      (fun x hx => dg x (interior_subset hx))).monotoneOn
        (show (0 : ℝ) ∈ Ici 0 by simp) (show v ∈ Ici 0 from hv) hv
  have beq (v) : β v = (A+(t v-D))*(D+(t v-D)) := by unfold β A; ring
  have same (v) (hv : b ≤ v) (h : b ≤ β v) : α v = β v := by
    have ht : D ≤ t v := tb v hv
    have hs' : s/2 ≤ t v-D := by
      by_contra! hlt
      have tv : t v ≤ ε := by unfold D at *; linarith
      have tn := dp.le.trans ht
      unfold β at h
      nlinarith [mul_nonneg (sub_nonneg.mpr tv) (show 0 ≤ 2*ε+t v by positivity)]
    have abs : |-(t v-D)| = t v-D := by rw [abs_neg,abs_of_nonneg (by linarith)]
    have eq := (B.bounds (-(t v-D))).2.2.2 (by linarith)
    change graph B ε (η (t v-D)) = β v
    rw [high _ hs',graph,eq,abs,beq]
    unfold A D
    ring
  have rb : Radial b c β := by
    refine ⟨by unfold β; fun_prop, by simp [β,tz],?_,ti⟩
    intro v hv
    have h := (st.differentiable (by simp) v).hasDerivAt
    have der : HasDerivAt β _ v := h.mul (h.const_add ε)
    rw [der.deriv]
    have tn := nonneg t st dt v hv
    rw [tz] at tn
    have := dt v hv
    positivity
  have ra : Radial b c α := by
    refine ⟨ContDiff.comp ?_ sw,?_,?_,?_⟩
    · have := B.smooth
      unfold graph
      fun_prop
    · simp [α,graph,w0,A,D]
    · intro v hv
      have hn := nonneg w sw dw v hv
      rw [w0] at hn
      have gp := graphPos B he (w := w v) (by unfold A D at hn; linarith)
      have der := (differentiableAt_of_deriv_ne_zero gp.ne').hasDerivAt.comp v
        (differentiableAt_of_deriv_ne_zero (dw v hv).ne').hasDerivAt
      exact der.deriv.symm ▸ mul_pos gp (dw v hv)
    · intro v hv
      have e : β v = v := ti v hv
      exact (same v (by linarith) (by linarith)).trans e
  refine ⟨B',η,β,α,hφ,hm,hz,high,?_,sm,fun x _ => pos x,rb,ra,?_,?_,angleEq⟩
  · filter_upwards [gt_mem_nhds (by positivity : 0 < s/25)] with x hx
    exact low x (le_of_lt hx)
  · intro x hx
    constructor
    · unfold β
      rw [tx x hx]
    · change graph B ε (η (t _ - D)) = graph B ε (A*(x-1))
      rw [tx x hx]
      have aux : ε/4*x-D ≤ s/25 := by unfold D; nlinarith [hx.2]
      rw [low _ aux]
      congr 1
      unfold A D
      ring
  · intro v hv
    exact ⟨fun _ => ⟨t v-D,sub_nonneg.mpr (tb v hv),beq v,rfl⟩,same v hv⟩

end JointTopology.Surgery.ModelRadii
