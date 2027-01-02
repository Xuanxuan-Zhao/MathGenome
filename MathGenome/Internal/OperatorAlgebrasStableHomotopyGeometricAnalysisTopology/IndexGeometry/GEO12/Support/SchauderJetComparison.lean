import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SchauderJetComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
open Set Filter Topology ContinuousMultilinearMap
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.Localization.Higher
open Sobolev Parabolic.Systems Flat
namespace Comparison
variable {M : Manifold} {K : Type} [RCLike K]
variable {k r s : ℕ} {α B : ℝ} {D : Set (X M)} {I : Set ℝ} {v : Fn M K}

def timeFn (M : Manifold) (I : Set ℝ) (s : ℕ) (v : Fn M K) : Fn M K :=
  fun p => iteratedDerivWithin s (fun t => v (p.1,t)) I p.2

theorem time_zero : timeFn M I 0 v = v := by ext; simp [timeFn]
theorem time_succ : timeFn M I (s+1) v = timeFn M I s (dt M I v) := by
  funext p
  simp only [timeFn,iteratedDerivWithin_succ',dt]

def valD (M : Manifold) (D : Set (X M)) {r : ℕ} (m : Fin r → X M) (v : Fn M K) : Fn M K :=
  fun p => iteratedFDerivWithin ℝ r (fun x => v (x,p.2)) D p.1 m

theorem space_eq (t : ℝ) :
    (fun x => iteratedFDerivWithin ℝ s (fun u => v (x,u)) I t) =
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin s) K).toContinuousLinearEquiv ∘ (fun x => timeFn M I s v (x,t)) := by
  funext x
  rw [iteratedFDerivWithin_eq_equiv_comp]
  rfl

theorem mixed_eval (ho : IsOpen D) {p : X M × ℝ} (hp : p.1 ∈ D) (m : Fin r → X M) :
    mixed (M := M) D I r s v p m (fun _ => 1) = valD M D m (timeFn M I s v) p := by
  unfold mixed
  rw [space_eq]
  let L := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin s) K).toContinuousLinearEquiv
  rw [L.iteratedFDerivWithin_comp_left _ ho.uniqueDiffOn hp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin s) K).symm_apply_apply _

def SmoothX (M : Manifold) (D : Set (X M)) (I : Set ℝ) (k : ℕ) (v : Fn M K) :=
  ∀ t ∈ I, ContDiffOn ℝ k (fun x => v (x,t)) D

theorem smooth_dx (ho : IsOpen D) (h : SmoothX M D I k v) (hk : 1 ≤ k) (e : X M) :
    SmoothX M D I (k-1) (dx M e v) := by
  intro t ht
  exact ((h t ht).fderiv_of_isOpen ho (by exact_mod_cast (show k-1+1 ≤ k by omega))).clm_apply
    contDiffOn_const

theorem val_succ (ho : IsOpen D) (h : SmoothX M D I k v) (hr : r+1 ≤ k)
    {p : X M × ℝ} (hp : p ∈ D ×ˢ I) (m : Fin (r+1) → X M) :
    valD M D m v p = valD M D (Fin.init m) (dx M (m (Fin.last r)) v) p := by
  unfold valD dx
  rw [iteratedFDerivWithin_succ_apply_right ho.uniqueDiffOn hp.1]
  let L := ContinuousLinearMap.apply ℝ K (m (Fin.last r))
  have hf := (h p.2 hp.2).fderivWithin ho.uniqueDiffOn
    (show (r : ℕ∞ω) + 1 ≤ k by exact_mod_cast hr)
  have he : EqOn (fun x => fderiv ℝ (fun y => v (y,p.2)) x (m (Fin.last r)))
      (L ∘ fderivWithin ℝ (fun y => v (y,p.2)) D) D := by
    intro x hx
    simp only [Function.comp_apply,fderivWithin_of_isOpen ho hx]; rfl
  rw [iteratedFDerivWithin_congr he hp.1,
    L.iteratedFDerivWithin_comp_left (hf _ hp.1) ho.uniqueDiffOn hp.1 le_rfl]
  rfl

structure Slice (M : Manifold) (D : Set (X M)) (I : Set ℝ) (k : ℕ) (α B : ℝ)
    (v : Fn M K) : Prop where
  smooth : SmoothX M D I k v
  sup : ∀ r ≤ k, ∀ m : Fin r → X M, (∀ i, ‖m i‖ ≤ 1) →
    ∀ p ∈ D ×ˢ I, ‖valD M D m v p‖ ≤ B
  top : ∀ m : Fin k → X M, (∀ i, ‖m i‖ ≤ 1) →
    BoundOn M (D ×ˢ I) α B (valD M D m v)
  prev : ∀ r, r+1 = k → ∀ m : Fin r → X M, (∀ i, ‖m i‖ ≤ 1) →
    TimeBound M D I α B (valD M D m v)

theorem Slice.step (ho : IsOpen D) (h : Slice M D I k α B v) (hk : 1 ≤ k)
    (e : X M) (he : ‖e‖ ≤ 1) : Slice M D I (k-1) α B (dx M e v) := by
  have unit {n : ℕ} {m : Fin n → X M} (hm : ∀ i, ‖m i‖ ≤ 1) :
      ∀ i, ‖(Fin.snoc m e : Fin (n+1) → X M) i‖ ≤ 1 := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa using he
    | cast j => simpa using hm j
  have eq {n : ℕ} (hn : n+1 ≤ k) (m : Fin n → X M) (p) (hp : p ∈ D ×ˢ I) :
      valD M D m (dx M e v) p = valD M D (Fin.snoc m e : Fin (n+1) → X M) v p := by
    rw [val_succ ho h.smooth hn hp,Fin.init_snoc,Fin.snoc_last]
  refine ⟨smooth_dx ho h.smooth hk e,?_,?_,?_⟩
  · intro n hn m hm p hp
    rw [eq (by omega) m p hp]
    exact h.sup _ (by omega) _ (unit hm) p hp
  · intro m hm
    have ht : BoundOn M (D ×ˢ I) α B
        (valD M D (Fin.snoc m e : Fin (k-1+1) → X M) v) := by
      have aux (n) (hn : n = k) (u : Fin n → X M) (hu : ∀ i, ‖u i‖ ≤ 1) :
          BoundOn M (D ×ˢ I) α B (valD M D u v) := by subst n; exact h.top u hu
      exact aux _ (by omega) _ (unit hm)
    refine ⟨ht.pos,fun p hp => ?_,fun p hp q hq => ?_⟩
    · rw [eq (by omega) m p hp]; exact ht.norm p hp
    rw [eq (by omega) m p hp,eq (by omega) m q hq]; exact ht.diff p hp q hq
  intro n hn m hm x hx t ht u hu
  rw [eq (by omega) m (x,t) ⟨hx,ht⟩,eq (by omega) m (x,u) ⟨hx,hu⟩]
  exact h.prev _ (by omega) _ (unit hm) x hx t ht u hu

theorem val_zero (m : Fin 0 → X M) : valD M D m v = v := by
  funext p
  simp [valD]

theorem eval_le (F : X M [×r]→L[ℝ] ℝ [×s]→L[ℝ] K)
    {m : Fin r → X M} (hm : ∀ i, ‖m i‖ ≤ 1) :
    ‖F m (fun _ => 1)‖ ≤ ‖F‖ :=
  ((F m).unit_le_opNorm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simp))).trans
    (F.unit_le_opNorm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hm))
def rowTime (M : Manifold) {V : Type} [NormedAddCommGroup V]
    (D : Set (X M)) (I : Set ℝ) (α : ℝ) (g : Fn M V) :=
  ⨆ x ∈ D, ⨆ t ∈ I, ⨆ u ∈ I, ⨆ _ : t ≠ u,
    ENNReal.ofReal (‖g (x,t) - g (x,u)‖ / |t-u| ^ ((1+α)/2))

theorem row_summand {k i j : ℕ} (hij : i + 2*j ≤ k) :
    let g := mixed (M := M) D I i j v
    supCost (M := M) (D ×ˢ I) g +
      (if i + 2*j = k then seminorm (M := M) (D ×ˢ I) α g else 0) +
      (if i + 2*j + 1 = k then rowTime M D I α g else 0) ≤
    localNorm (M := M) D I k α v := by
  unfold localNorm
  dsimp only
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_range.mpr (show j < k / 2 + 1 by omega)))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => (zero_le : (0:ℝ≥0∞) ≤ _))
    (Finset.mem_range.mpr (show i < k - 2*j + 1 by omega)))
  exact le_rfl

theorem slice_of_control (ho : IsOpen D) (hB : 0 ≤ B)
    (h : controlled (M := M) D I k α B v) (hs : 2*s ≤ k) :
    Slice M D I (k-2*s) α B (timeFn M I s v) := by
  have sup (n) (hn : n ≤ k-2*s) (m : Fin n → X M) (hm : ∀ i, ‖m i‖ ≤ 1)
      (p) (hp : p ∈ D ×ˢ I) : ‖valD M D m (timeFn M I s v) p‖ ≤ B := by
    rw [← mixed_eval ho hp.1]
    refine (eval_le (M := M) _ hm).trans ((ENNReal.ofReal_le_ofReal_iff hB).mp ?_)
    refine le_trans ?_ ((row_summand (i := n) (j := s) (by omega)).trans h.2)
    refine le_trans ?_ (le_self_add.trans le_self_add)
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  refine ⟨?_,sup,?_,?_⟩
  · intro t ht
    have ht' := (h.1 s hs).2.1 t ht
    rw [space_eq,ContinuousLinearEquiv.comp_contDiffOn_iff] at ht'
    exact ht'
  · intro m hm
    refine ⟨hB,sup _ le_rfl m hm,?_⟩
    intro p hp q hq
    by_cases he : p = q
    · subst q; rw [sub_self,norm_zero]; exact mul_nonneg hB (Real.rpow_nonneg (distance_nonneg _ _) _)
    rw [← mixed_eval ho hp.1,← mixed_eval ho hq.1]
    let g := mixed (M := M) D I (k-2*s) s v
    refine (eval_le (M := M) (g p - g q) hm).trans ?_
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (distance_pos he) α)).mp
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    have hh := (row_summand (i := k-2*s) (j := s) (by omega)).trans h.2
    rw [ite_eq_left (show k-2*s+2*s = k by omega)] at hh
    refine le_trans ?_ ((le_add_self.trans le_self_add).trans hh)
    exact le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le q (le_iSup_of_le hq
      (le_iSup_of_le he le_rfl))))
  intro n hn m hm x hx t ht u hu
  by_cases he : t = u
  · subst u; rw [sub_self,norm_zero]; positivity
  rw [← mixed_eval ho (p := (x,t)) hx,← mixed_eval ho (p := (x,u)) hx]
  let g := mixed (M := M) D I n s v
  refine (eval_le (M := M) (g (x,t) - g (x,u)) hm).trans ?_
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr he)) _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  have hh := (row_summand (i := n) (j := s) (by omega)).trans h.2
  rw [ite_eq_left (show n+2*s+1 = k by omega)] at hh
  refine le_trans ?_ (le_add_self.trans hh)
  exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le t (le_iSup_of_le ht
    (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le he le_rfl))))))

theorem commute (ho : IsOpen D) (hc : Convex ℝ D) (hi : Convex ℝ I)
    (hu : UniqueDiffOn ℝ I) (ha : 0 < α) (hv : Spatial M D I v) (ht : Temporal M D I v)
    (hd : Jets M D I k α B (dt M I v)) (hk : 1 ≤ k) (e : X M) (he : ‖e‖ ≤ 1) :
    Temporal M D I (dx M e v) ∧
    EqOn (dt M I (dx M e v)) (dx M e (dt M I v)) (D ×ˢ I) := by
  suffices ∀ p ∈ D ×ˢ I, HasDerivWithinAt (fun t => dx M e v (p.1,t))
      (dx M e (dt M I v) p) I p.2 from
    ⟨fun p hp => (this p hp).differentiableWithinAt,
      fun p hp => (this p hp).derivWithin (hu _ hp.2)⟩
  rintro ⟨x,t⟩ ⟨hx,ht'⟩
  let l := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hl := Ultrafilter.of_le (𝓝[>] (0:ℝ))
  have lim {w : Fn M K} (hw : Spatial M D I w) (u) (hu' : u ∈ I) :
      Tendsto (fun h => diffQ M h e w (x,u)) (l : Filter ℝ) (𝓝 (dx M e w (x,u))) :=
    ((hw (x,u) ⟨hx,hu'⟩).hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right.mono_left hl
  have ev : ∀ᶠ h in (l : Filter ℝ), 0 < h ∧ x+h • e ∈ D := by
    have h0 : ContinuousAt (fun h : ℝ => x+h • e) 0 := by fun_prop
    exact (eventually_mem_nhdsWithin.and
      ((h0.eventually (eventually_mem_set.mpr (ho.mem_nhds (by simpa using hx)))).filter_mono
        nhdsWithin_le_nhds)).filter_mono hl
  obtain ⟨_,sd,gd⟩ := hd.space hk
  let f := fun h u => diffQ M h e v (x,u)
  have eq (h) (hh : x+h • e ∈ D) (u) (hu' : u ∈ I) :
      derivWithin (f h) I u = diffQ M h e (dt M I v) (x,u) :=
    dt_delta ht hu (p := (x,u)) ⟨hx,hu'⟩ ⟨hh,hu'⟩
  obtain ⟨d,L⟩ := time_limit (l := l) (f := f) (B := B) hi hu ha ht' (by
    filter_upwards [ev] with h hh
    have hb := (diffQ_bound (U := {x}) hh.1 sd (e := e) (by
      rintro _ rfl s hs
      have hm : s/h ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg hs.1 hh.1.le,(div_le_one hh.1).mpr hs.2⟩
      simpa only [smul_smul,div_mul_cancel₀ _ hh.1.ne'] using hc.add_smul_mem hx hh.2 hm)
      (gd e he).val).1
    rw [eq h hh.2 t ht']
    refine ⟨fun u hu' => ((ht (x+h • e,u) ⟨hh.2,hu'⟩).sub
      (ht (x,u) ⟨hx,hu'⟩)).const_smul h⁻¹,hb.norm _ ⟨rfl,ht'⟩,?_⟩
    intro u hu'
    rw [eq h hh.2 u hu']
    simpa [distance] using hb.diff (x,u) ⟨rfl,hu'⟩ (x,t) ⟨rfl,ht'⟩)
    (g := fun u => dx M e v (x,u)) (lim hv)
  have heq := tendsto_nhds_unique L ((lim sd t ht').congr'
    (ev.mono fun h hh => (eq h hh.2 t ht').symm))
  exact heq ▸ d.hasDerivWithinAt

theorem Slice.sup0 (h : Slice M D I k α B v) (p) (hp : p ∈ D ×ˢ I) : ‖v p‖ ≤ B := by
  simpa only [val_zero] using h.sup 0 (Nat.zero_le _) 0 (fun i => Fin.elim0 i) p hp

theorem Slice.spatial (h : Slice M D I k α B v) (ho : IsOpen D) (hk : 1 ≤ k) :
    Spatial M D I v := fun p hp =>
  ((h.smooth p.2 hp.2).differentiableOn (by exact_mod_cast (show k ≠ 0 by omega)) _ hp.1).differentiableAt
    (ho.mem_nhds hp.1)

theorem short_power {x y z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 < z) (hy : z ≤ y) :
    x^y ≤ x^z := by
  rcases hx.eq_or_lt with rfl|hp
  · rw [Real.zero_rpow (hz.trans_le hy).ne',Real.zero_rpow hz.ne']
  exact Real.rpow_le_rpow_of_exponent_ge hp hx' hy

theorem from_slice {A : ℝ} (ho : IsOpen D) (hc : Convex ℝ D) (hi : Convex ℝ I)
    (hu : UniqueDiffOn ℝ I) (ha : 0 < α) (ha' : α < 1) (hB : 0 ≤ B) (hA : B ≤ A)
    (hv : Slice M D I k α B v)
    (hd : 2 ≤ k → Temporal M D I v ∧ Jets M D I (k-2) α A (dt M I v)) :
    Jets M D I k α (2*A) v := by
  have h0 := hB.trans hA
  have h2 : A ≤ 2*A := by linarith
  induction k generalizing v with
  | zero =>
    have ht := hv.top 0 (fun i => Fin.elim0 i)
    rw [val_zero] at ht
    rw [Jets]
    exact ⟨ht.mono Subset.rfl (hA.trans h2), by omega, by omega⟩
  | succ k ih =>
    have hs := hv.spatial ho (by omega)
    have large (p) (hp : p ∈ D ×ˢ I) (q) (hq : q ∈ D ×ˢ I) {d z : ℝ}
        (hd' : 1 ≤ d) (hz : 0 ≤ z) : ‖v p - v q‖ ≤ 2*A * d^z := by
      apply (norm_sub_le _ _).trans
      exact (add_le_add (hv.sup0 p hp) (hv.sup0 q hq)).trans
        ((show B+B ≤ 2*A by linarith).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd' hz)))
    have small (x) (hx : x ∈ D) (t) (ht : t ∈ I) (u) (hu' : u ∈ I)
        (h : |t-u| ≤ 1) : ‖v (x,t)-v (x,u)‖ ≤ A * |t-u|^((1+α)/2) := by
      by_cases hk : k = 0
      · subst k
        have ht0 := hv.prev 0 rfl 0 (fun i => Fin.elim0 i)
        rw [val_zero] at ht0
        exact (ht0 x hx t ht u hu').trans (mul_le_mul_of_nonneg_right hA (by positivity))
      obtain ⟨tv,dv⟩ := hd (by omega)
      have ht0 := hi.norm_image_sub_le_of_norm_derivWithin_le (f := fun y => v (x,y))
        (fun y hy => tv (x,y) ⟨hx,hy⟩) (fun y hy => dv.val.norm (x,y) ⟨hx,hy⟩) hu' ht
      rw [Real.norm_eq_abs] at ht0
      exact ht0.trans (mul_le_mul_of_nonneg_left
        (by simpa using short_power (abs_nonneg (t-u)) h (show 0 < (1+α)/2 by positivity) (show (1+α)/2 ≤ 1 by linarith)) h0)
    rw [Jets]
    refine ⟨⟨by positivity,fun p hp => (hv.sup0 p hp).trans (hA.trans h2),?_⟩,
      fun hk => ⟨?_,hs,?_⟩,fun hk => ⟨(hd hk).1,(hd hk).2.lower le_rfl h2⟩⟩
    · rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,u⟩ ⟨hy,hy'⟩
      let d := distance (M := M) (x,t) (y,u)
      rcases le_total 1 d with h|h
      · exact large _ ⟨hx,ht⟩ _ ⟨hy,hy'⟩ h ha.le
      have hx' : dist x y ≤ d := le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have ht' : Real.sqrt |t-u| ≤ d := le_add_of_nonneg_left dist_nonneg
      have hh : |t-u| ≤ 1 := Real.sqrt_le_one.mp (ht'.trans h)
      have hd0 : 0 ≤ d := dist_nonneg.trans hx'
      have hpow : d ≤ d^α := by simpa using short_power hd0 h ha ha'.le
      have hsp := hc.norm_image_sub_le_of_norm_fderiv_le (f := fun z => v (z,t))
        (fun z hz => hs (z,t) ⟨hz,ht⟩) (C := A) (fun z hz =>
          ContinuousLinearMap.opNorm_le_of_unit_norm h0 (fun e he =>
            ((hv.step ho (by omega) e he.le).sup0 (z,t) ⟨hz,ht⟩).trans hA)) hy hx
      rw [← dist_eq_norm (a := x) (b := y)] at hsp
      have htm := small y hy t ht u hy' hh
      have htime : |t-u|^((1+α)/2) ≤ d := by
        rw [Real.sqrt_eq_rpow] at ht'
        exact (short_power (abs_nonneg _) hh (by norm_num : (0:ℝ) < 1/2)
          (by linarith : (1:ℝ)/2 ≤ (1+α)/2)).trans ht'
      refine (norm_sub_le_norm_sub_add_norm_sub _ (v (y,t)) _).trans ?_
      exact (add_le_add (hsp.trans (mul_le_mul_of_nonneg_left (hx'.trans hpow) h0))
        (htm.trans (mul_le_mul_of_nonneg_left (htime.trans hpow) h0))).trans_eq
          (show A * d^α + A * d^α = 2*A*d^α by ring)
    · intro x hx t ht u hu'
      rcases le_total |t-u| 1 with hl|hl
      · exact (small x hx t ht u hu' hl).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      exact large _ ⟨hx,ht⟩ _ ⟨hx,hu'⟩ hl (by positivity)
    intro e he
    apply ih (hv.step ho (by omega) e he)
    intro hk
    obtain ⟨tv,dv⟩ := hd (by omega)
    obtain ⟨tx,eq⟩ := commute ho hc hi hu ha hs tv dv (by omega) e he
    refine ⟨tx,?_⟩
    exact (((dv.space (by omega)).2.2 e he).lower (by omega : k-2 ≤ _) le_rfl).restrict
      ho hu Subset.rfl Subset.rfl eq

theorem all_rows (ho : IsOpen D) (hc : Convex ℝ D) (hi : Convex ℝ I)
    (hu : UniqueDiffOn ℝ I) (ha : 0 < α) (ha' : α < 1) (hB : 0 ≤ B)
    (h : controlled (M := M) D I k α B v)
    (n s : ℕ) (hn : n + 2*s = k) :
    Jets M D I n α (2^(n+1)*B) (timeFn M I s v) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    have hv := slice_of_control ho hB h (s := s) (by omega)
    rw [show k-2*s = n by omega] at hv
    rw [pow_succ',mul_assoc]
    apply from_slice ho hc hi hu ha ha' hB (le_mul_of_one_le_left hB
      (one_le_pow₀ (by norm_num))) hv
    intro hk
    constructor
    · rintro ⟨x,t⟩ ⟨hx,ht⟩
      have hd := (h.1 (s+1) (by omega)).1 x hx
      exact ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu).mp hd).2 s
        (by omega) t ht
    have eq : dt M I (timeFn M I s v) = timeFn M I (s+1) v := by
      funext p
      simp only [timeFn,dt,iteratedDerivWithin_succ]
    rw [eq]
    exact (ih (n-2) (by omega) (s+1) (by omega)).lower le_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hB)

end Comparison
open Comparison
theorem controlled_to_jets : expected_controlled_to_jets := by
  intro M K _ k α T ha ha' _
  refine ⟨2^(k+1),by positivity,?_⟩
  intro x R a b B hab _ hB v hv
  simpa only [time_zero] using all_rows Metric.isOpen_ball (convex_ball x R)
    (convex_Icc a b) (uniqueDiffOn_Icc hab) ha ha' hB hv k 0 (by omega)

namespace Comparison
variable {M : Manifold} {K : Type} [RCLike K]
variable {k r s : ℕ} {α B : ℝ} {D : Set (X M)} {I : Set ℝ} {v : Fn M K}

theorem continuous_bound {V : Type} [NormedAddCommGroup V] {f : Fn M V}
    (ha : 0 < α) (h : BoundOn M (D ×ˢ I) α B f) : ContinuousOn f (D ×ˢ I) := by
  intro p hp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun q => B * distance (M := M) q p ^ α) := by
    apply Continuous.mul continuous_const
    apply (Real.continuous_rpow_const ha.le).comp
    unfold distance
    fun_prop
  have ht := (hc.tendsto p).mono_left (nhdsWithin_le_nhds (s := D ×ˢ I))
  simp only [distance,dist_self, sub_self, abs_zero, Real.sqrt_zero, add_zero,
    Real.zero_rpow ha.ne', mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun q hq => h.diff q hq p hp) ht

theorem jets_space (ho : IsOpen D) (ha : 0 < α)
    (h : Jets M D I k α B v) : SmoothX M D I k v := by
  intro t ht
  induction k generalizing v with
  | zero =>
    simp only [Nat.cast_zero,contDiffOn_zero]
    exact (continuous_bound ha h.val).comp (f := fun x => (x,t))
      (by fun_prop) (fun x hx => ⟨hx,ht⟩)
  | succ k ih =>
    obtain ⟨_,hs,hg⟩ := h.space (by omega)
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_apply ho.uniqueDiffOn]
    refine ⟨fun x hx => (hs (x,t) ⟨hx,ht⟩).differentiableWithinAt,by simp,?_⟩
    intro e
    by_cases he : e = 0
    · subst e; simp; exact contDiffOn_const
    have h1 : ‖‖e‖⁻¹ • e‖ ≤ 1 := by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
    have hr := (ih (hg _ h1)).const_smul ‖e‖
    apply hr.congr
    intro x hx
    simp only [fderivWithin_of_isOpen ho hx,dx,map_smul,smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr he),one_smul]

theorem jets_time (h : Jets M D I k α B v) (hs : 2*s ≤ k) :
    Jets M D I (k-2*s) α B (timeFn M I s v) := by
  induction s generalizing v k with
  | zero => simpa [time_zero]
  | succ s ih =>
    rw [time_succ,show k-2*(s+1) = k-2-2*s by omega]
    exact ih (h.time (by omega)).2 (by omega)

theorem jets_eval (ho : IsOpen D) (ha : 0 < α) (h : Jets M D I k α B v)
    (hr : r ≤ k) (m : Fin r → X M) (hm : ∀ i, ‖m i‖ ≤ 1) :
    ∃ w : Fn M K, Jets M D I (k-r) α B w ∧ EqOn (valD M D m v) w (D ×ˢ I) := by
  induction r generalizing v k with
  | zero => exact ⟨v,h,by rw [val_zero]; exact fun _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨w,hw,eq⟩ := ih ((h.space (by omega)).2.2 _ (hm (Fin.last r))) (by omega)
      (Fin.init m) (fun i => hm i.castSucc)
    rw [show k-(r+1) = k-1-r by omega]
    refine ⟨w,hw,fun p hp => ?_⟩
    rw [val_succ ho (jets_space ho ha h) hr hp,eq hp]

theorem norm_test (F : X M [×r]→L[ℝ] ℝ [×s]→L[ℝ] K) (hB : 0 ≤ B)
    (h : ∀ m : Fin r → X M, (∀ i, ‖m i‖ ≤ 1) → ‖F m (fun _ => 1)‖ ≤ B) :
    ‖F‖ ≤ B := by
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro m
  let u := fun i => ‖m i‖⁻¹ • m i
  have hu (i) : ‖u i‖ ≤ 1 := by
    by_cases hi : m i = 0
    · simp [u,hi]
    simp [u,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
  have eq : (fun i => ‖m i‖ • u i) = m := by
    funext i
    by_cases hi : m i = 0
    · simp [hi]
    simp [u,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hi)]
  have hb : ‖F u‖ ≤ B := by
    rw [← (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin s) K).symm.norm_map]
    exact h u hu
  conv_lhs => rw [← eq]
  rw [F.map_smul_univ (fun i => ‖m i‖) u,norm_smul,Real.norm_of_nonneg
    (Finset.prod_nonneg (fun i _ => norm_nonneg _)),mul_comm]
  exact mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun i _ => norm_nonneg _)

theorem mixed_bound (ho : IsOpen D) (ha : 0 < α) (h : Jets M D I k α B v)
    (hr : r+2*s ≤ k) :
    BoundOn M (D ×ˢ I) α B (mixed (M := M) D I r s v) ∧
    (r+2*s+1 = k → ∀ x ∈ D, ∀ t ∈ I, ∀ u ∈ I,
      ‖mixed (M := M) D I r s v (x,t) - mixed (M := M) D I r s v (x,u)‖ ≤
        B * |t-u|^((1+α)/2)) := by
  have hB := h.val.pos
  have ev (m : Fin r → X M) (hm : ∀ i, ‖m i‖ ≤ 1) :
      ∃ w : Fn M K, Jets M D I (k-2*s-r) α B w ∧
        ∀ p ∈ D ×ˢ I, mixed (M := M) D I r s v p m (fun _ => 1) = w p := by
    obtain ⟨w,hw,eq⟩ := jets_eval ho ha (jets_time h (s := s) (by omega)) (by omega) m hm
    exact ⟨w,hw,fun p hp => (mixed_eval ho hp.1 m).trans (eq hp)⟩
  refine ⟨⟨hB,fun p hp => ?_,fun p hp q hq => ?_⟩,?_⟩
  · apply norm_test (M := M) _ hB
    intro m hm
    obtain ⟨w,hw,eq⟩ := ev m hm
    rw [eq p hp]
    exact hw.val.norm p hp
  · apply norm_test (M := M) _ (mul_nonneg hB (Real.rpow_nonneg (distance_nonneg _ _) _))
    intro m hm
    obtain ⟨w,hw,eq⟩ := ev m hm
    rw [sub_apply,sub_apply,eq p hp,eq q hq]
    exact hw.val.diff p hp q hq
  intro hn x hx t ht u hu
  apply norm_test (M := M) _ (by positivity)
  intro m hm
  obtain ⟨w,hw,eq⟩ := ev m hm
  rw [sub_apply,sub_apply,
    eq (x,t) ⟨hx,ht⟩,eq (x,u) ⟨hx,hu⟩]
  exact (hw.space (by omega)).1 x hx t ht u hu

theorem jets_regular (ho : IsOpen D) (hu : UniqueDiffOn ℝ I) (ha : 0 < α)
    (h : Jets M D I k α B v) : Regular (M := M) D I k v := by
  intro s hs
  refine ⟨?_,?_,fun r hr => continuous_bound ha (mixed_bound ho ha h hr).1⟩
  · intro x hx
    rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu]
    constructor
    · intro n hn
      exact (continuous_bound ha (jets_time h (s := n) (by omega)).val).comp
        (f := fun t => (x,t)) (by fun_prop) (fun t ht => ⟨hx,ht⟩)
    intro n hn t ht
    exact ((jets_time h (s := n) (by omega)).time (by omega)).1 (x,t) ⟨hx,ht⟩
  intro t ht
  rw [space_eq,ContinuousLinearEquiv.comp_contDiffOn_iff]
  exact jets_space ho ha (jets_time h hs) t ht

theorem jets_cost (ho : IsOpen D) (ha : 0 < α)
    (h : Jets M D I k α B v) :
    localNorm (M := M) D I k α v ≤ ENNReal.ofReal (((k:ℝ)+1)^2*3*B) := by
  have hB := h.val.pos
  have term (i j : ℕ) (hij : i + 2*j ≤ k) :
      let g := mixed (M := M) D I i j v
      supCost (M := M) (D ×ˢ I) g +
        (if i + 2*j = k then seminorm (M := M) (D ×ˢ I) α g else 0) +
        (if i + 2*j + 1 = k then rowTime M D I α g else 0) ≤
      ENNReal.ofReal (3*B) := by
    obtain ⟨hb,ht⟩ := mixed_bound ho ha h hij
    rw [show 3*B = B+B+B by ring,ENNReal.ofReal_add (by positivity) hB,
      ENNReal.ofReal_add hB hB]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal (hb.norm p hp)
    · split
      · exact iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq =>
          iSup_le fun he => ENNReal.ofReal_le_ofReal
            ((div_le_iff₀ (Real.rpow_pos_of_pos (distance_pos he) α)).mpr (hb.diff p hp q hq))
      exact zero_le
    split
    · rename_i he
      exact iSup_le fun x => iSup_le fun hx => iSup_le fun t => iSup_le fun ht' =>
        iSup_le fun u => iSup_le fun hu => iSup_le fun hn => ENNReal.ofReal_le_ofReal
          ((div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) _)).mpr
            (ht he x hx t ht' u hu))
    exact zero_le
  have sum_le (n : ℕ) (hn : n ≤ k+1) (f : ℕ → ℝ≥0∞) (C : ℝ) (hC : 0 ≤ C)
      (hf : ∀ i < n, f i ≤ ENNReal.ofReal C) :
      ∑ i ∈ Finset.range n, f i ≤ ENNReal.ofReal (((k:ℝ)+1)*C) := by
    refine (Finset.sum_le_sum (fun i hi => hf i (Finset.mem_range.mp hi))).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_one]
    exact mul_le_mul_left (by exact_mod_cast hn) _
  rw [show ((k:ℝ)+1)^2*3*B = ((k:ℝ)+1)*(((k:ℝ)+1)*(3*B)) by ring]
  unfold localNorm
  dsimp only
  apply sum_le _ (by omega) _ _ (by positivity)
  intro j hj
  apply sum_le _ (by omega) _ _ (by positivity)
  intro i hi
  exact term i j (by omega)

end Comparison
theorem jets_to_controlled : expected_jets_to_controlled := by
  intro M K _ k α T ha _ _
  refine ⟨((k:ℝ)+1)^2*3,by positivity,?_⟩
  intro x R a b B hab _ _ v h
  exact ⟨jets_regular Metric.isOpen_ball (uniqueDiffOn_Icc hab) ha h,
    jets_cost Metric.isOpen_ball ha h⟩

end IndexGeometry.GEO12.Localization.Higher
