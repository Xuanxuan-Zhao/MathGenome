import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_13
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_08

open Set Filter intervalIntegral
open scoped Topology
namespace FourVolumes.EQ02.History
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s b T U : ℝ} {τ : ℝ → ℝ} {f : ℝ → E → E} {φ x y : ℝ → E}

section
omit [FiniteDimensional ℝ E]
theorem Piece.cut (h : Piece s b τ f φ T x) (hu : U ≤ T) : Piece s b τ f φ U x :=
  ⟨h.1.mono (Icc_subset_Icc_right hu), h.2.1,
   fun t ht => h.2.2 t ⟨ht.1, ht.2.trans hu⟩⟩

private theorem pasting (hx : Piece s b τ f φ T x) (hy : Piece s b τ f φ U y)
    (h : T ≤ U)
    (he : ∀ t ∈ Icc s T, x (t - τ t) = y (t - τ t)) :
    EqOn x y (Icc (s-b) T) := by
  intro t ht
  rcases le_total t s with q|q
  · exact (hx.2.1 ⟨ht.1,q⟩).trans (hy.2.1 ⟨ht.1,q⟩).symm
  rw [hx.2.2 t ⟨q,ht.2⟩, hy.2.2 t ⟨q,ht.2.trans h⟩]
  congr 1
  apply integral_congr
  rw [uIcc_of_le q]
  exact fun r hr => congrArg (f r) (he r ⟨hr.1,hr.2.trans ht.2⟩)

private theorem extend (d : Data s b τ f φ) (hu : s ≤ U) (hut : U ≤ T)
    (hm : MapsTo (fun t => t - τ t) (Icc s T) (Icc (s-b) U))
    (hx : Piece s b τ f φ U x) : ∃ y, Piece s b τ f φ T y := by
  let g := fun r => f r (x (r - τ r))
  have sub : Icc s T ⊆ Ici s := fun _ ht => ht.1
  have cg : ContinuousOn g (Icc s T) :=
    d.field.comp (continuousOn_id.prodMk
      (hx.1.comp (continuousOn_id.sub (d.lag.mono sub)) hm))
        (fun _ ht => ⟨ht.1,mem_univ _⟩)
  let z := fun t => φ s + ∫ r in s..t, g r
  let y := fun t => if t ≤ s then φ t else z t
  have ep : EqOn y φ (Icc (s-b) s) := fun _ ht => ite_eq_left ht.2
  have ez : EqOn y z (Icc s T) := by
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · subst t
      simp [y,z]
    exact ite_eq_right e.not_ge
  have old : EqOn y x (Icc (s-b) U) := by
    intro t ht
    rcases le_total t s with q|q
    · exact (ep ⟨ht.1,q⟩).trans (hx.2.1 ⟨ht.1,q⟩).symm
    exact (ez ⟨q,ht.2.trans hut⟩).trans (hx.2.2 t ⟨q,ht.2⟩).symm
  refine ⟨y, ?_, ep, fun t ht => ?_⟩
  · have cz : ContinuousOn z (Icc s T) := by
      rw [← uIcc_of_le (hu.trans hut)] at cg ⊢
      exact continuousOn_const.add (continuousOn_primitive_interval cg.integrableOn_uIcc)
    refine ((d.past.congr ep).union_of_isClosed (cz.congr ez) isClosed_Icc isClosed_Icc).mono ?_
    intro t ht
    exact (le_total t s).imp (fun q => ⟨ht.1,q⟩) (fun q => ⟨q,ht.2⟩)
  · rw [ez ht]
    unfold z
    congr 1
    apply integral_congr
    rw [uIcc_of_le ht.1]
    exact fun r hr => congrArg (f r) (old (hm ⟨hr.1,hr.2.trans ht.2⟩)).symm


theorem finiteSteps (d : Data s b τ f φ) (ht : s ≤ T) :
    ∃ x, Piece s b τ f φ T x ∧ ∀ y, Piece s b τ f φ T y → EqOn y x (Icc (s-b) T) := by
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    (d.lag.mono (show Icc s T ⊆ Ici s from fun _ h => h.1))
  have hp := (d.bounds a ha.1).1
  obtain ⟨n,hn⟩ := exists_nat_gt ((T-s)/τ a)
  have aux : ∀ k : ℕ, ∀ R : ℝ, s ≤ R → R ≤ T → R ≤ s + k * τ a →
      ∃ x, Piece s b τ f φ R x ∧ ∀ y, Piece s b τ f φ R y → EqOn y x (Icc (s-b) R) := by
    intro k
    induction k with
    | zero =>
      intro R hR _ e
      simp only [Nat.cast_zero, zero_mul, add_zero] at e
      obtain rfl := hR.antisymm e
      refine ⟨φ, ⟨d.past, fun _ _ => rfl, ?_⟩, fun y hy => hy.2.1⟩
      intro t ht'
      obtain rfl := ht'.1.antisymm ht'.2
      simp
    | succ k ih =>
      intro R hR hT e
      let L := max s (R - τ a)
      have hl : L ≤ R := max_le hR (sub_le_self _ hp.le)
      have kl : L ≤ s + k * τ a := by
        refine max_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le)) ?_
        rw [Nat.cast_succ, add_mul, one_mul] at e
        linarith
      obtain ⟨x,hx,uniq⟩ := ih L (le_max_left _ _) (hl.trans hT) kl
      have hm : MapsTo (fun t => t - τ t) (Icc s R) (Icc (s-b) L) := by
        intro t ht'
        exact ⟨sub_le_sub ht'.1 (d.bounds t ht'.1).2,
          (sub_le_sub ht'.2 (hmin (show t ∈ Icc s T from ⟨ht'.1,ht'.2.trans hT⟩))).trans
            (le_max_right _ _)⟩
      obtain ⟨z,hz⟩ := extend d (le_max_left _ _) hl hm hx
      exact ⟨z,hz,fun y hy => pasting hy hz le_rfl fun _ h =>
        ((uniq y (hy.cut hl)).trans (uniq z (hz.cut hl)).symm) (hm h)⟩
  exact aux n T ht le_rfl (by linarith [(div_lt_iff₀ hp).mp hn])
end

private theorem criterion (d : Data s b τ f φ) (hc : ContinuousOn x (Ici (s-b)))
    (ep : EqOn x φ (Icc (s-b) s)) :
    Forward s b τ f φ x ↔ ∀ t ∈ Ici s, x t = φ s + ∫ r in s..t, f r (x (r - τ r)) := by
  let F := fun t (_ : E) => f t (x (t - τ t))
  have hs := sub_le_self s d.pos.le
  have cx := hc.mono (Ici_subset_Ici.mpr hs)
  have cf : ContinuousOn (fun t => F t (x t)) (Ici s) :=
    d.field.comp (continuousOn_id.prodMk
      (hc.comp (continuousOn_id.sub d.lag) (fun t h => sub_le_sub h (d.bounds t h).2)))
        (fun _ h => ⟨h, mem_univ _⟩)
  have hi : SolutionInterval (Ici s) :=
    ⟨ordConnected_Ici, s, (mem_Ici.mpr (le_refl s)), s+1, (by show s ≤ s+1; linarith), by linarith⟩
  have eq := ivp_iff_integral_along (f := F) (U := univ) (ξ := φ s) hi
    (mem_Ici.mpr (le_refl s)) (fun _ _ => mem_univ _) cx cf
  exact ⟨fun h => eq.mp ⟨⟨hi, fun _ _ => mem_univ _, cx, cf, h.2.2⟩, (mem_Ici.mpr (le_refl s)), ep ⟨hs,le_rfl⟩⟩,
    fun h => ⟨hc,ep,(eq.mpr h).1.2.2.2.2⟩⟩


theorem solution : Expected.solution.{u} := by
  intro E _ _ _ s b τ f φ d
  choose z hz uniq using fun T => finiteSteps d (le_max_left s T)
  let x := fun t => z t t
  have agree : ∀ T ≥ s, EqOn x (z T) (Icc (s-b) T) := by
    intro T hT t ht
    exact (uniq t (z T) ((hz T).cut (max_le (le_max_left _ _)
      (ht.2.trans (le_max_right _ _)))) ⟨ht.1,le_max_right _ _⟩).symm
  have pieces : ∀ T ≥ s, Piece s b τ f φ T x := by
    intro T hT
    have e := agree T hT
    have p := (hz T).cut (le_max_right s T)
    refine ⟨p.1.congr e, (e.mono (Icc_subset_Icc_right hT)).trans p.2.1, fun t ht => ?_⟩
    rw [e ⟨(sub_le_self s d.pos.le).trans ht.1,ht.2⟩, p.2.2 t ht]
    congr 1
    apply integral_congr
    rw [uIcc_of_le ht.1]
    intro r hr
    obtain ⟨hp,hb⟩ := d.bounds r hr.1
    exact congrArg (f r) (e ⟨sub_le_sub hr.1 hb,
      (sub_le_self r hp.le).trans (hr.2.trans ht.2)⟩).symm
  have one : ∀ T ≥ s, ∀ y, Piece s b τ f φ T y → EqOn y x (Icc (s-b) T) := by
    intro T hT y hy
    obtain ⟨w,_,hw⟩ := finiteSteps d hT
    exact (hw y hy).trans (hw x (pieces T hT)).symm
  have hc : ContinuousOn x (Ici (s-b)) := by
    intro t ht
    let R := max s (t+1)
    have h : t < R := lt_of_lt_of_le (by linarith : t < t+1) (le_max_right _ _)
    exact ((pieces R (le_max_left _ _)).1 t ⟨ht,h.le⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h)))
  refine ⟨x, (criterion d hc (pieces s le_rfl).2.1).mpr (fun t ht =>
    (pieces t ht).2.2 t ⟨ht,le_rfl⟩), ?_, fun T hT => ⟨pieces T hT,one T hT⟩⟩
  intro y hy t ht
  exact one (max s t) (le_max_left _ _) y
    ⟨hy.1.mono (fun _ h => h.1),hy.2.1,
      fun r hr => (criterion d hy.1 hy.2.1).mp hy r hr.1⟩ ⟨ht,le_max_right _ _⟩


theorem point : Expected.point := by
  intro s b hb
  have data : ∀ φ : ℝ → ℝ, Continuous φ →
      Data s b (fun _ => b) (fun _ u => u) φ := fun _ h =>
    ⟨hb, fun _ _ => ⟨hb,le_rfl⟩, continuousOn_const, continuous_snd.continuousOn,
      h.continuousOn⟩
  obtain ⟨x,hx,_⟩ := solution (data (fun _ => 0) continuous_const)
  obtain ⟨y,hy,_⟩ := solution (data (fun t => t-s) (continuous_id.sub continuous_const))
  have hs := sub_le_self s hb.le
  have dx : HasDerivWithinAt x 0 (Ici s) s := by
    have h := hx.2.2 s (mem_Ici.mpr (le_refl s))
    change HasDerivWithinAt x (x (s-b)) (Ici s) s at h
    rw [hx.2.1 (show s-b ∈ Icc (s-b) s from ⟨le_rfl,hs⟩)] at h
    exact h
  have dy : HasDerivWithinAt y (-b) (Ici s) s := by
    have h := hy.2.2 s (mem_Ici.mpr (le_refl s))
    have e : y (s-b) = (s-b)-s := hy.2.1 ⟨le_rfl,hs⟩
    change HasDerivWithinAt y (y (s-b)) (Ici s) s at h
    rw [e, show s-b-s = -b by ring] at h
    exact h
  refine ⟨x,y,hx,hy,?_,dx,dy,?_⟩
  · rw [hx.2.1 ⟨hs,le_rfl⟩,hy.2.1 ⟨hs,le_rfl⟩]
    exact (sub_self s).symm
  · intro he
    have e := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici s) dx
      (dy.congr he (he (mem_Ici.mpr (le_refl s))))
    linarith

open Clocks in
theorem zeroDelay : Expected.zeroDelay := by
  refine ⟨?_, ?_⟩
  · exact iteration.1
  intro b _
  have aux : ∀ x, solves slow univ x → EqOn x (fun _ => 0) (Icc (0-b) 0) →
      Forward 0 b (fun _ => 0) slow (fun _ => 0) x := by
    intro x h he
    refine ⟨h.1.2.2.1.mono (subset_univ _), he, fun t _ => ?_⟩
    rw [sub_zero]
    exact (h.1.2.2.2.2 t (mem_univ _)).mono (subset_univ _)
  refine ⟨aux _ iteration.2.2.1 (fun _ _ => rfl), fun a ha =>
    ⟨aux _ (waiting.2 a ha).2.2.1 ?_, by simp [delay, (waiting.2 a ha).2.1]⟩⟩
  intro t ht
  simp [delay, waitPath, max_eq_right (sub_nonpos.mpr (ht.2.trans ha))]

end FourVolumes.EQ02.History
