import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSelectedStretch
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMovingDisks
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L213
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L251
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCover
noncomputable section

open Filter Set Function
open scoped ENNReal Function Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.LSelectedStretch Specs.YeChenExp.L213
open Specs.YeChenExp.LLiftData Specs.YeChenExp.LLiftNormalization
open Specs.YeChenExp.L251 Specs.YeChenExp.LCover Specs.YeChenExp.LMovingDisks
open Specs.YeChenExp.LEntries Specs.YeChenExp.Scales Specs.YeChenExp.Limits
open Specs.YeChenExp.CDepthDef Specs.YeChenExp.CAnnulusDef Specs.YeChenExp.CReturnDef
open Specs.YeChenExp.CLogStep

open private annulusPhi_congr_transitions annulusCylinder_rescale
  simultaneous_labeled_choice competition_outer_index_tendsto from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMovingDisks
open private annulusSliceHeight_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private compatible_stretch_of_normalization disk_data_of_annulus from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L213
open private log_cayley_diff from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftNormalization
open private isOpen_depthHalfPlane normalized_formula from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLogStep

private theorem competitionEntry_time_le {M : ℕ} {f : ℂ → ℂ}
    {D : Fin M → Set ℂ} {T : Fin M → ℕ} {x : ℂ} {a b : ℕ × Fin M}
    (ha : IsCompetitionEntry f D T x a) (hb : (f^[b.1]) x ∈ D b.2) :
    a.1 + T a.2 ≤ b.1 + T b.2 := by
  have h := ha.2 b hb
  rcases Prod.Lex.le_iff.mp h with h | h
  · exact h.le
  · exact h.1.le

private theorem firstEntrySource_liftLebesgue {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ}
    (h : FirstEntrySource c Γ μ E) : LiftLebesgueSet μ E := by
  refine ⟨h.1, fun x hx => ⟨(h.2.2.2.2.1 x hx).1, (h.2.2.2.2.1 x hx).2.1⟩, ?_⟩
  intro ε hε
  have he := h.2.2.2.2.2.1.2.eventually_lt_const hε
  have hc := h.2.2.2.2.2.1.1.and he
  obtain ⟨t₀, ht₀, ht⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hc)
  refine ⟨t₀, ht₀, fun t ht' x hx => ?_⟩
  obtain ⟨hbd, hlim⟩ := ht ht'
  have hle := le_csSup hbd (mem_image_of_mem (fun x => Specs.YeChenExp.Field.meanNormError μ x t) hx)
  rw [abs_of_nonneg (by unfold Specs.YeChenExp.Field.meanNormError; positivity)]
  exact hle.trans_lt hlim

/-- A selected label meets its disk at the first entry and ends by the
longest cover return based at the initial entry into the rescaled circle. -/
private theorem selected_entry_controls
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m h n : ℕ}
    {F : CompetitionFamily c U r α E ν h Γ m} {δ : ℝ} {x : ℂ}
    (W : Fin F.M → Set ℂ) (hr : 0 < r n) (hx : x ∈ competitionSource F δ n)
    (hcover : ∀ i, (fun z : ℂ => (r n : ℂ) * z) '' competitionBall F i ⊆
      competitionDisk F i n (W i)) :
    ∃ a, competitionLabel F n W x = some a ∧
      a.1 + F.T a.2 n ≤ orbitFirstEntryTime c r α n x + competitionMaxTime F n ∧
      (Exp.f c)^[a.1] x ∈ competitionDisk F a.2 n (W a.2) ∧
      ∀ j < a.1, (Exp.f c)^[j] x ∉ competitionDisk F a.2 n (W a.2) := by
  let Q := orbitFirstEntryTime c r α n x
  let T i := F.T i n
  let D i := competitionDisk F i n (W i)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1.2
  have hQ : (Exp.f c)^[Q] x ∈ D i := hcover i
    ⟨rescaledFirstEntry c r α n x, hi, by
      unfold rescaledFirstEntry LEntries.rescaledFirstEntry
      change (r n : ℂ) * ((Exp.f c)^[Q] x / (r n : ℂ)) = (Exp.f c)^[Q] x
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]⟩
  have hn : competitionLabel F n W x ≠ none :=
    fun h => (selectCompetitionEntry_eq_none.mp h) ⟨Q, i, hQ⟩
  cases hlabel : competitionLabel F n W x with
  | none => exact (hn hlabel).elim
  | some a =>
    have ha : IsCompetitionEntry (Exp.f c) D T x a := selectCompetitionEntry_eq_some.mp hlabel
    refine ⟨a, rfl, (competitionEntry_time_le (b := (Q, i)) ha hQ).trans ?_, ha.1, ?_⟩
    · exact Nat.add_le_add_left (Finset.le_sup (s := Finset.univ) (Finset.mem_univ i)) Q
    · intro j hj hm
      have := competitionEntry_time_le (b := (j, a.2)) ha hm
      change a.1 + T a.2 ≤ j + T a.2 at this
      omega

/-- A pointwise choice lemma for eventual estimates uniform over all source points. -/
private theorem eventually_forall_sources {ι B : Type*} [Nonempty B] {l : Filter ι}
    (P : ι → B → Prop) :
    (∀ᶠ j in l, ∀ x, P j x) ↔ ∀ x : ι → B, ∀ᶠ j in l, P j (x j) := by
  classical
  refine ⟨fun h x => h.mono fun j hj => hj (x j), fun h => ?_⟩
  let x j : B := if hj : ∃ x, ¬ P j x then hj.choose else Classical.choice ‹Nonempty B›
  filter_upwards [h x] with j hj y
  by_contra hy
  have hbad : ∃ t, ¬ P j t := ⟨y, hy⟩
  exact hbad.choose_spec (by simpa only [x, dite_eq_left hbad] using hj)

private theorem annulusTime_neg_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    annulusTime p q (-1) = q := by
  have hzero : annulusTime p q (0 : ℤ) = 0 := by simp [annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime]
  have hs := annulusTime_succ hp hq (-1)
  rw [show (-1 : ℤ) + 1 = 0 by decide] at hs
  change annulusTime p q 0 = (if annulusTime p q (-1) < q then
    annulusTime p q (-1) + p else annulusTime p q (-1) - q) at hs
  rw [hzero] at hs
  split at hs <;> omega

/-- The top of the slice at time q is the base of slice zero. Thus the
backward transition in the moving annulus solves the actual inverse equation. -/
private theorem backward_return_at_seam {f C : ℂ → ℂ} {W : Set ℂ}
    {p q : ℕ} {a b X : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ j : ℤ, ∀ v ∈ Icc 0 (annulusSliceHeight p q a b j),
      annulusPhi f C univ W p q a b X (↑(annulusBaseHeight p q a b j + v)) =
        annulusIterateChart f C p q j (annulusSliceCoordinate f C univ W p q a b j X v)) :
    (f^[q]) (C (annulusBackwardReturn f C univ W q X)) = C X := by
  have ht := annulusTime_neg_one hp hq
  have hh : annulusSliceHeight p q a b (-1) = b := by
    change (if annulusTime p q (-1) < q then a else b) = b
    rw [ht, ite_eq_right (lt_irrefl _)]
  have hheight : annulusBaseHeight p q a b (-1) = -b := by
    have h := annulusBaseHeight_succ p q a b (-1)
    change annulusBaseHeight p q a b ((-1 : ℤ) + 1) - annulusBaseHeight p q a b (-1) = _ at h
    rw [show (-1 : ℤ) + 1 = 0 by decide, annulusBaseHeight_zero, hh] at h
    linarith
  have hzero : annulusTime p q (0 : ℤ) = 0 := by simp [annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime]
  have h₁ := hs (-1) b (by rw [hh]; exact ⟨hb.le, le_rfl⟩)
  have hzeroHeight : annulusSliceHeight p q a b 0 = a := by
    change (if annulusTime p q 0 < q then a else b) = a
    rw [hzero, ite_eq_left hq]
  have h₂ := hs 0 0 ⟨le_rfl, by rw [hzeroHeight]; exact ha.le⟩
  rw [hheight, neg_add_cancel] at h₁
  rw [annulusBaseHeight_zero, add_zero] at h₂
  have he := h₁.symm.trans h₂
  simpa [annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart, ht, hzero,
    annulusSliceCoordinate, Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate, hh,
    hb.ne', annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusTransition] using he

private theorem moving_slice_reparametrize
    {f C : ℂ → ℂ} {W : Set ℂ} {p q : ℕ} {a b a' b' L R : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hemb : Topology.IsEmbedding (annulusCylinderMap (annulusPhi f C univ W p q a' b') L R))
    (hs : ∀ (j : ℤ) (X : ℝ), X ∈ Icc L R → ∀ v ∈ Icc 0 (annulusSliceHeight p q a' b' j),
      annulusPhi f C univ W p q a' b' X (↑(annulusBaseHeight p q a' b' j + v)) =
        annulusSliceMap f C univ W p q a' b' j X v) :
    Topology.IsEmbedding (annulusCylinderMap (annulusPhi f C univ W p q a b) L R) := by
  apply annulusCylinder_rescale hp hq ha' hb' ha hb _ _ hemb
  · intro j
    let A := Icc L R ×ˢ Icc 0 (annulusSliceHeight p q a' b' j)
    let g (s : A) : Icc L R × AddCircle (returnHeight p q a' b') :=
      (⟨s.1.1, s.2.1⟩, ((annulusBaseHeight p q a' b' j + s.1.2 : ℝ) : AddCircle _))
    have hc : Continuous g := by
      apply Continuous.prodMk
      · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
      · exact (AddCircle.continuous_mk' (returnHeight p q a' b')).comp
          (continuous_const.add (continuous_snd.comp continuous_subtype_val))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hemb.continuous.comp hc).congr fun s => hs j s.1.1 s.2.1 s.1.2 s.2.2
  · intro j X hX
    have h := annulusBaseHeight_succ p q a' b' j
    have he : annulusBaseHeight p q a' b' j + annulusSliceHeight p q a' b' j =
        annulusBaseHeight p q a' b' (j + 1) + 0 := by linarith
    rw [← hs j X hX _ ⟨(annulusSliceHeight_pos ha' hb' _).le, le_rfl⟩,
      ← hs (j + 1) X hX 0 ⟨le_rfl, (annulusSliceHeight_pos ha' hb' _).le⟩, he]

private theorem fixed_backward_neighborhood {ι : Type} {l : Ultrafilter ι}
    {f : ℂ → ℂ} {C : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    {a' b' : ι → ℝ} (W : ι → Set ℂ)
    (hReturn : ReturnData l f univ C p q a b)
    (hab : ∀ᶠ i in l.toFilter, 0 < a' i ∧ 0 < b' i)
    (hb' : Tendsto b' l.toFilter (𝓝 b))
    (hC : ∀ᶠ i in l.toFilter, Base.UnivalentOn univ (C i))
    (hs : ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ (j : ℤ) (X : ℝ), X ∈ Icc (-3) 3 →
      ∀ v ∈ Icc 0 (annulusSliceHeight (p i) (q i) (a' i) (b' i) j),
        let Z := annulusSliceCoordinate f (C i) univ (W i) (p i) (q i) (a' i) (b' i) j X v
        ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
        annulusPhi f (C i) univ (W i) (p i) (q i) (a' i) (b' i) X
          (↑(annulusBaseHeight (p i) (q i) (a' i) (b' i) j + v)) =
          annulusIterateChart f (C i) (p i) (q i) j Z) :
    ∃ K : Set ℂ,
      let I := Complex.ofReal '' Icc (-3 : ℝ) 3
      TendstoUniformlyOn (fun i => returnMap f (C i) univ (p i))
        (fun Z => Z + (a : ℂ) * Complex.I) l.toFilter I ∧
      TendstoUniformlyOn (fun i => annulusBackwardReturn f (C i) univ K (q i))
        (fun Z => Z + (b : ℂ) * Complex.I) l.toFilter I ∧
      ∀ᶠ i in l.toFilter,
        I ⊆ returnMapDomain f (C i) univ (p i) ∧
        I ⊆ returnMap f (C i) univ (q i) '' (K ∩ returnMapDomain f (C i) univ (q i)) ∧
        EqOn (annulusPhi f (C i) univ (W i) (p i) (q i) a b)
          (annulusPhi f (C i) univ K (p i) (q i) a b) (Icc (-3) 3) := by
  let I := Complex.ofReal '' Icc (-3 : ℝ) 3
  have hI : IsCompact I := isCompact_Icc.image Complex.continuous_ofReal
  have hsI : I ⊆ returnStrip (univ : Set ℝ) := fun _ _ => trivial
  obtain ⟨Ω, A, B, _, hIΩ, _, hbranch, hlimits, _⟩ :=
    annulusReturnBranches hReturn I hI hsI
  obtain ⟨hf, _, ho, _, hc, _, _, hpq, hChart, hp, hq, _⟩ := hReturn
  let P i := returnMap f (C i) (A i) (p i)
  let Q i := annulusBackwardReturn f (C i) (A i) (B i) (q i)
  have hP : TendstoUniformlyOn P (fun Z => Z + (a : ℂ) * Complex.I) l.toFilter I := by
    simpa only [P, iteratedDeriv_zero] using ((hlimits 0).1 hI hIΩ).2
  have hQ : TendstoUniformlyOn Q (fun Z => Z + (b : ℂ) * Complex.I) l.toFilter I := by
    simpa only [Q, iteratedDeriv_zero] using ((hlimits 0).2 hI hIΩ).2
  let K := returnRectangle (-6) 6 (b - 3) (b + 3)
  have hmem (X : ℝ) (hX : X ∈ Icc (-3 : ℝ) 3) (z : ℂ)
      (hz : ‖z - ((X : ℂ) + (b : ℂ) * Complex.I)‖ < 3) : z ∈ K := by
    obtain ⟨hXl, hXr⟩ := hX
    have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz)
    have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at hr hi
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨by linarith [hi.1], by linarith [hi.2]⟩⟩
  have hinj := returnIterates_univalent l f univ C p q a b hf ho hc hChart hp hq
    1 zero_lt_one (-6) 6 (b - 3) (b + 3) (fun _ _ => trivial)
  have hPb :
      ∀ᶠ i in l.toFilter, I ⊆ returnMapDomain f (C i) univ (p i) ∧
        EqOn (returnMap f (C i) univ (p i)) (P i) I := by
    filter_upwards [hbranch, hC] with i hb hCi
    have h (z : ℂ) (hz : z ∈ I) := (returnMap_spec (hb.2.2.2.2.1 (hIΩ hz))).2
    exact ⟨fun z hz => ⟨mem_univ _, P i z, mem_univ _, h z hz⟩,
      fun z hz => returnMap_eq_of_eq hCi.2 (mem_univ _) (h z hz)⟩
  have hQb : ∀ᶠ i in l.toFilter,
      I ⊆ returnMap f (C i) univ (q i) '' (K ∩ returnMapDomain f (C i) univ (q i)) ∧
      EqOn (annulusBackwardReturn f (C i) univ K (q i)) (Q i) I ∧
      EqOn (annulusBackwardReturn f (C i) univ (W i) (q i)) (Q i) I := by
    have hQclose := Metric.tendstoUniformlyOn_iff.mp hQ 1 zero_lt_one
    have hbclose := Metric.tendsto_nhds.mp hb' 1 zero_lt_one
    filter_upwards [hbranch, hC, hinj, hpq, hab, hQclose, hbclose, hs 1 zero_lt_one]
      with i hb hCi hi ht habi hQi hbi hsi
    obtain ⟨Ui, hKi, hi⟩ := hi
    have hqinj : InjOn ((f^[q i]) ∘ C i) K :=
      (hi _ (by simp only [one_mul]; exact_mod_cast (show q i ≤ p i + q i by omega))).2.mono hKi
    have hQeq (z : ℂ) (hz : z ∈ I) : (f^[q i]) (C i (Q i z)) = C i z := by
      have hm : z ∈ returnMap f (C i) (A i) (q i) ''
          (B i ∩ returnMapDomain f (C i) (A i) (q i)) := by
        obtain ⟨w, hw, he⟩ := hb.2.2.2.2.2.1 (hIΩ hz)
        exact ⟨w, ⟨hw, hb.2.2.1 hw⟩, he⟩
      exact (annulusBackwardReturn_spec hm).2
    have hQK (z : ℂ) (hz : z ∈ I) : Q i z ∈ K := by
      obtain ⟨X, hX, rfl⟩ := hz
      apply hmem X hX
      have h := hQi (X : ℂ) ⟨X, hX, rfl⟩
      rw [dist_comm, dist_eq_norm] at h
      exact h.trans (by norm_num)
    have hdom (z : ℂ) (hz : z ∈ I) : z ∈ returnMap f (C i) univ (q i) ''
        (K ∩ returnMapDomain f (C i) univ (q i)) :=
      ⟨Q i z, ⟨hQK z hz, mem_univ _, z, mem_univ _, (hQeq z hz).symm⟩,
        returnMap_eq_of_eq hCi.2 (mem_univ _) (hQeq z hz).symm⟩
    refine ⟨hdom, fun z hz => ?_, ?_⟩
    · obtain ⟨hm, he⟩ := annulusBackwardReturn_spec (hdom z hz)
      exact hqinj hm.1 (hQK z hz) (he.trans (hQeq z hz).symm)
    · rintro _ ⟨X, hX, rfl⟩
      let Z := annulusBackwardReturn f (C i) univ (W i) (q i) X
      have htneg := annulusTime_neg_one ht.1 ht.2
      have hh : annulusSliceHeight (p i) (q i) (a' i) (b' i) (-1) = b' i := by
        change (if annulusTime (p i) (q i) (-1) < q i then a' i else b' i) = _
        rw [htneg, ite_eq_right (lt_irrefl _)]
      have he := (hsi (-1) X hX (b' i) (by rw [hh]; exact ⟨habi.2.le, le_rfl⟩)).1
      change ‖annulusSliceCoordinate f (C i) univ (W i) (p i) (q i) (a' i) (b' i) (-1) X (b' i) -
        ((X : ℂ) + (b' i : ℂ) * Complex.I)‖ < 1 at he
      simp [annulusSliceCoordinate, Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate,
        hh, habi.2.ne', Specs.YeChenExp.CAnnulusDef.annulusTransition, htneg] at he
      have hZK : Z ∈ K := by
        apply hmem X hX
        have he' : ‖((b' i : ℂ) - (b : ℂ)) * Complex.I‖ < 1 := by
          simpa [← Complex.ofReal_sub, norm_mul, Real.dist_eq] using hbi
        calc
          _ = ‖(Z - ((X : ℂ) + (b' i : ℂ) * Complex.I)) +
                ((b' i : ℂ) - (b : ℂ)) * Complex.I‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
          _ < 3 := by linarith
      have hZ := backward_return_at_seam ht.1 ht.2 habi.1 habi.2
        (fun j v hv => (hsi j X hX v hv).2)
      exact hqinj hZK (hQK X ⟨X, hX, rfl⟩) (hZ.trans (hQeq X ⟨X, hX, rfl⟩).symm)
  refine ⟨K, hP.congr (hPb.mono fun _ h z hz => (h.2 hz).symm),
    hQ.congr (hQb.mono fun _ h z hz => (h.2.1 hz).symm), ?_⟩
  filter_upwards [hPb, hQb] with i hp hq
  refine ⟨hp.1, hq.1, fun X hX => funext (annulusPhi_congr_transitions fun j => ?_)⟩
  simp only [annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusTransition]
  split
  · rfl
  · exact (hq.2.2 ⟨X, hX, rfl⟩).trans (hq.2.1 ⟨X, hX, rfl⟩).symm

/-- Transport the lift setup to fixed limiting lengths on the same geometric
disk. The two height conventions are related by a ratio tending to one. -/
private theorem moving_affine_lift_setup
    {c : ℂ} {U V : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E Γ : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {μ : ℂ → ℂ} {m : ℕ} {A : ℕ → ℕ}
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (W : (j : ℕ × ℕ) → Fin (F j.1).M → Set ℂ)
    (i : (j : ℕ × ℕ) → Fin (F j.1).M)
    (hA : Tendsto A (freeFilter V) atTop)
    (hstand : Specs.YeChenExp.Standing.Standing_value c μ) (hr : IsScale U r) :
    let l := jointUltrafilter V.1 U.1
    let f := Exp.f c
    let C (j : ℕ × ℕ) := competitionChart (F j.1) (i j) j.2
    let p (j : ℕ × ℕ) := (competitionReturns (F j.1) (i j) j.2).1
    let q (j : ℕ × ℕ) := (competitionReturns (F j.1) (i j) j.2).2
    let a' j := (competitionLengths (F j.1) (i j)).1
    let b' j := (competitionLengths (F j.1) (i j)).2
    let Φ j := competitionAnnulus (F j.1) (i j) j.2 (W j (i j))
    let D j := competitionDisk (F j.1) (i j) j.2 (W j (i j))
    let z j := competitionCenter (F j.1) (i j) j.2 (W j (i j))
    let φ j := competitionCoordinate (F j.1) (i j) j.2 (W j (i j))
    let ψ j := (Geometry.normalizedRiemannPair (D j) (z j)).1
    (∀ᶠ j in l.toFilter, 0 ∉ closure (D j) ∧ IsAnnulusRiemannCoordinate (D j) (z j) (φ j) (ψ j)) →
    (∀ᶠ j in l.toFilter, Topology.IsEmbedding (annulusCylinderMap (Φ j) (-3) 3) ∧
      IsAnnulusInwardSign (-3) 3 (annulusInnerDisk (Φ j)) 1) →
    (∀ᶠ j in l.toFilter, (f^[returnGCD (p j) (q j)]) (z j) = z j ∧
      ∀ w ∈ D j, (f^[p j]) w = w → w = z j) →
    (∀ ε > (0 : ℝ), ∀ᶠ t in l.toFilter, ∀ (j : ℤ) (X : ℝ), X ∈ Icc (-3) 3 →
      ∀ v ∈ Icc 0 (annulusSliceHeight (p t) (q t) (a' t) (b' t) j),
        let Z := annulusSliceCoordinate f (C t) univ (W t (i t)) (p t) (q t) (a' t) (b' t) j X v
        ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
        Φ t X (↑(annulusBaseHeight (p t) (q t) (a' t) (b' t) j + v)) =
          annulusIterateChart f (C t) (p t) (q t) j Z) →
    ∃ (a b : ℝ) (K : Set ℂ),
      AffineLiftSetup l c μ (fun j => r j.2) C p q
        (fun j => (F j.1).w (i j)) (fun j => (F j.1).w (i j) / (α : ℂ))
        (fun _ => 0) (fun j => (F j.1).s (i j)) a b (-3) 3 (-1) 1 univ K z φ ψ ∧
      (∀ᶠ j in l.toFilter, liftDisk f (C j) univ K (p j) (q j) a b (-1) = D j) ∧
      (∀ᶠ j in l.toFilter, returnTime (p j) (q j) = (F j.1).T (i j) j.2) ∧
      (∀ᶠ j in l.toFilter, 0 < returnHeight (p j) (q j) a b ∧ 0 < competitionHeight (F j.1) (i j) j.2) ∧
      Tendsto (fun j => competitionHeight (F j.1) (i j) j.2 /
        returnHeight (p j) (q j) a b) l.toFilter (𝓝 1) := by
  intro l f C p q a' b' Φ D z φ ψ hDisk hAnn hz hs
  obtain ⟨htime, hAffine, a, b, ha', hb', hReturn, _, hRatio⟩ :=
    competitionOrientedReturns V F i hA hstand.1 hstand.2.2.1
  have ⟨_, _, _, _, _, ha, hb, hpq, _, _, _, _⟩ := hReturn
  have hab := (ha'.eventually_const_lt ha).and (hb'.eventually_const_lt hb)
  have hC : ∀ᶠ j in l.toFilter, Base.UnivalentOn univ (C j) := by
    filter_upwards [hAffine.2.2.1] with j hj
    have hu := norm_ne_zero_iff.mp (hj.2.1.trans_ne one_ne_zero)
    have he (w : ℂ) : C j w =
        (r j.2 : ℂ) * ((F j.1).w (i j) + ((F j.1).s (i j) : ℂ) *
          ((F j.1).w (i j) / (α : ℂ)) * w) := hj.2.2 w
    refine ⟨⟨isOpen_univ, fun w _ => ?_⟩, fun u _ v _ huv => ?_⟩
    · rw [funext he]
      fun_prop
    · rw [he, he] at huv
      exact mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hj.1.ne') hu)
        (add_left_cancel (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr.1 j.2).ne') huv))
  obtain ⟨K, hP, hQ, hK⟩ := fixed_backward_neighborhood (fun j => W j (i j)) hReturn hab hb' hC hs
  let Ψ j := annulusPhi f (C j) univ K (p j) (q j) a b
  have hm : ∀ᶠ j in l.toFilter, ∀ X ∈ Icc (-3 : ℝ) 3,
      annulusInnerDisk (Ψ j) X = annulusInnerDisk (Φ j) X := by
    filter_upwards [hpq, hab, hK] with j hp hab hk X hX
    have he : annulusPhi f (C j) univ (W j (i j)) (p j) (q j) a b X = Ψ j X := hk.2.2 hX
    have hd : annulusInnerDisk (Ψ j) X =
        annulusInnerDisk (annulusPhi f (C j) univ (W j (i j)) (p j) (q j) a b) X := by
      unfold annulusInnerDisk Specs.YeChenExp.CAnnulusDef.annulusInnerDisk
      unfold Specs.YeChenExp.CAnnulusDef.annulusCrossSection
      rw [he]
    exact hd.trans (annulusCrossSection_rescale (f := f) (chart := C j)
      (U := univ) (V := W j (i j)) hp.1 hp.2 ha hb hab.1 hab.2 X).2.symm
  have hD : ∀ᶠ j in l.toFilter, liftDisk f (C j) univ K (p j) (q j) a b (-1) = D j :=
    hm.mono fun j hj => hj (-1) (by norm_num)
  have hr₀ : Tendsto (fun j : ℕ × ℕ => r j.2) l.toFilter (𝓝 0) := by
    intro s hs
    change (∀ᶠ h in freeFilter V, ∀ᶠ n in freeFilter U, r n ∈ s)
    exact .of_forall fun _ => hr.2 hs
  refine ⟨a, b, K, ⟨?_, hAffine⟩, hD, htime, ?_, hRatio⟩
  · refine ⟨hstand, .of_forall (fun j => hr.1 j.2), hr₀, hReturn,
      ⟨by norm_num, subset_univ _⟩, by norm_num, by norm_num, ?_,
      subset_univ _, subset_univ _, hP, hQ, ?_⟩
    · intro M
      exact ⟨M + 1, mem_univ _, by linarith⟩
    filter_upwards [hK, hC, hDisk, hAnn, hz, hm, hpq, hab, hs 1 zero_lt_one]
      with j hk hC hd he hz hm hp hab hs
    have hemb := moving_slice_reparametrize hp.1 hp.2 ha hb hab.1 hab.2 he.1
      (fun n X hX v hv => (hs n X hX v hv).2)
    have hemb' : Topology.IsEmbedding (annulusCylinderMap (Ψ j) (-3) 3) := by
      convert hemb using 1
      exact funext fun s => congrFun (hk.2.2 s.1.2).symm s.2
    have hs' : IsAnnulusInwardSign (-3) 3 (annulusInnerDisk (Ψ j)) 1 :=
      ⟨he.2.1, fun x hx y hy hxy => by rw [hm x hx, hm y hy]; exact he.2.2 x hx y hy hxy⟩
    have hDX : annulusInnerDisk (Ψ j) (-1) = D j := hm (-1) (by norm_num)
    refine ⟨hC, hk.1, hk.2.1, hemb', hs', ?_, ?_, hz.1, ?_⟩
    · change 0 ∉ closure (annulusInnerDisk (Ψ j) (-1))
      simpa only [hDX] using hd.1
    · change IsAnnulusRiemannCoordinate (annulusInnerDisk (Ψ j) (-1)) (z j) (φ j) (ψ j)
      simpa only [hDX] using hd.2
    · intro w hw hw'
      apply hz.2 w _ hw'
      rw [← hDX]
      exact hw
  · filter_upwards [hpq, hab] with j hp hab
    exact ⟨period_positive hp.1 hp.2 ha hb, period_positive hp.1 hp.2 hab.1 hab.2⟩

private theorem normalized_stretch_with_ratio
    {ι : Type} {l : Ultrafilter ι} {c : ℂ} {μ : ℂ → ℂ} {D : ι → Set ℂ}
    {φ ψ : ι → ℂ → ℂ} {H : ι → ℝ} {x z : ι → ℂ} {k T : ι → ℕ}
    (hc : c ≠ 0) (hf : Differentiable ℂ (Exp.f c))
    (hD : ∀ᶠ j in l.toFilter, D12Complex.BiholomorphicPair (D j) Base.unitDisk (φ j) (ψ j) ∧ 0 < H j)
    (hz : ∀ᶠ j in l.toFilter, z j ∈ D j)
    (hn : LiftNormalization l c μ φ ψ x z k T)
    {N : ℝ} {R : Set ℂ} (hR : StretchNeighborhood R) (hconvex : Convex ℝ R) (hNR : (N : ℂ) ∈ R) :
    ∃ J : ι → ℂ → ℂ,
      (∀ S, StretchNeighborhood S → ∀ᶠ j in l.toFilter, J j 1 = x j ∧
        Base.UnivalentOn S (J j) ∧
        EqOn ((Exp.f c)^[k j] ∘ J j) (depthLogChart (φ j) (ψ j) (z j)) S ∧
        Base.UnivalentOn S ((Exp.f c)^[k j + T j] ∘ J j)) ∧
      (∀ N : ℝ, 1 < N → Tendsto (fun j => J j (N : ℂ) - x j) l.toFilter (𝓝 0) ∧
        ∃ P : ι → ℂ → ℂ,
          (∀ᶠ j in l.toFilter,
            depth (D j) (φ j) (H j) ((Exp.f c)^[k j] (J j (N : ℂ))) =
              ENNReal.ofReal N * depth (D j) (φ j) (H j) (z j) ∧
            LocalRadialStretch N ((Exp.f c)^[k j] ⁻¹' D j) (φ j ∘ (Exp.f c)^[k j]) (J j) (P j) (x j) ∧
            P j (x j) = J j (N : ℂ) ∧
            Base.Jac (P j) (x j) = N * ‖deriv (J j) (N : ℂ) / deriv (J j) 1‖ ^ 2 ∧
            ReverseRadialRecovery N ((Exp.f c)^[k j] ⁻¹' D j) (φ j ∘ (Exp.f c)^[k j]) (J j) (x j)) ∧
          Tendsto (fun j => Base.Jac (P j) (x j)) l.toFilter (𝓝 N)) ∧
      Tendsto (fun j => deriv (J j) (N : ℂ) / deriv (J j) 1) l.toFilter (𝓝 1) := by
  obtain ⟨_, _, J, hJ, hstretch⟩ := compatible_stretch_of_normalization hf hD hz hn
  refine ⟨J, hJ, hstretch, ?_⟩
  obtain ⟨s, L, Q, _, A, B, hL, _, _, _, _, _, _, _, _, _, _, _, hzero, hA, hAff, hconv⟩ := hn
  let C j := logarithmicCayley (φ j) (z j)
  let J₀ j := L j ∘ C j
  let g j w := (L j w - x j) / deriv (L j) 0
  let O j := Metric.ball (0 : ℂ) (s j)
  have hhalf := subset_closure.trans hR.2.2.2
  obtain ⟨hmaps, _, hder⟩ := hconv hR.2.2.1 hR.2.2.2
  have hdlim (w : ℂ) (hw : w ∈ R) :
      Tendsto (fun j => deriv (g j ∘ C j) w) l.toFilter (𝓝 A) := by
    have hd : deriv (Q ∘ depthCayley) w = A := by
      rw [hAff.deriv isOpen_depthHalfPlane (hhalf hw)]
      simp
    rw [← hd]
    exact hder.tendsto_at (subset_closure hw)
  have hdiff : ∀ᶠ j in l.toFilter, ∀ w ∈ R, DifferentiableAt ℂ (J₀ j) w := by
    filter_upwards [hD, hz, hL, hmaps, hzero] with j hd hz hl hm hzero w hw
    have hrad : depthRadius (φ j) (z j) < 1 :=
      mem_ball_zero_iff.mp (hd.1.2.2.1 hz)
    exact (hl.2.2.2.1.1.2 _ (hm (subset_closure hw))).comp w
      (log_cayley_diff hzero.1 hrad (hhalf hw))
  have heq : ∀ᶠ j in l.toFilter, EqOn (J₀ j) (J j) R := by
    filter_upwards [hD, hz, hL, hmaps, hzero, hdiff, hJ R hR]
      with j hd hz hl hm hzero hdiff hj
    let f := (Exp.f c)^[k j]
    have hloc : IsLocallyInjective f := by
      rw [isLocallyInjective_iff_nhds]
      intro w
      have ha : AnalyticAt ℂ f w := (Complex.analyticOnNhd_univ_iff_differentiable.mpr (hf.iterate (k j))) w (mem_univ w)
      have hi := ha.hasStrictDerivAt.eventually_left_inverse ((iterate_conformal hc (k j)).2 w (mem_univ w))
      exact ⟨_, hi, fun a ha b hb eq => ha.symm.trans ((congrArg _ eq).trans hb)⟩
    have hrad : depthRadius (φ j) (z j) < 1 :=
      mem_ball_zero_iff.mp (hd.1.2.2.1 hz)
    have hecomp : EqOn (f ∘ J₀ j) (f ∘ J j) R := by
      intro w hw
      exact ((hl.2.2.2.2.1 (hm (subset_closure hw))).trans
        (normalized_formula hd.1 hz hzero.1 hrad (hhalf hw)).2).trans (hj.2.2.1 hw).symm
    have hmark : J₀ j 1 = J j 1 := by
      change L j (logarithmicCayley (φ j) (z j) 1) = J j 1
      rw [hzero.2, hl.2.2.1, hj.1]
    exact (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hloc hconvex.isPreconnected
      (fun w hw => (hdiff w hw).continuousAt.continuousWithinAt)
      (fun w hw => (hj.2.1.1.2 w hw).continuousAt.continuousWithinAt) hecomp hR.2.1 hmark
  have hLne : ∀ᶠ j in l.toFilter, deriv (L j) 0 ≠ 0 := by
    filter_upwards [(hdlim 1 hR.2.1).eventually
      (isOpen_ne.mem_nhds (show A ∈ {z : ℂ | z ≠ 0} from hA))] with j hj
    intro h
    apply hj
    simp [g, h, Function.comp_def]
  have hratio := (hdlim (N : ℂ) hNR).div (hdlim 1 hR.2.1) hA
  rw [div_self hA] at hratio
  refine hratio.congr' ?_
  filter_upwards [hLne, heq, hdiff] with j hn he hd
  have h (w : ℂ) (hw : w ∈ R) :
      deriv (g j ∘ C j) w = deriv (J j) w / deriv (L j) 0 := by
    rw [← he.deriv hR.1 hw]
    exact (((hd w hw).hasDerivAt.sub_const _).div_const _).deriv
  change deriv (g j ∘ C j) (N : ℂ) / deriv (g j ∘ C j) 1 = _
  rw [h _ hNR, h _ hR.2.1, div_div_div_cancel_right₀ hn]

private def stretchTolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private theorem stretchTolerance_pos (n : ℕ) : 0 < stretchTolerance n := by
  unfold stretchTolerance
  positivity

private theorem stretchTolerance_antitone : Antitone stretchTolerance := by
  intro i j hij
  apply one_div_le_one_div_of_le
  · positivity
  · gcongr

private theorem stretchTolerance_small {ε : ℝ} (hε : 0 < ε) :
    ∃ n, stretchTolerance n < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n, (one_div_le_one_div_of_le (by positivity) (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2)).trans_lt hn⟩

private def stretchExhaustion (N : ℝ) (n : ℕ) : Set ℂ :=
  {w : ℂ | stretchTolerance n < w.re} ∩ Metric.ball 0 (N + (n : ℝ) + 2)

private theorem stretchExhaustion_mono (N : ℝ) : Monotone (stretchExhaustion N) := by
  intro n m hnm w hw
  exact ⟨(stretchTolerance_antitone hnm).trans_lt hw.1,
    Metric.ball_subset_ball (by gcongr) hw.2⟩

private theorem stretchExhaustion_data {N : ℝ} (hN : 1 < N) (n : ℕ) :
    StretchNeighborhood (stretchExhaustion N n) ∧ Convex ℝ (stretchExhaustion N n) ∧
      (N : ℂ) ∈ stretchExhaustion N n := by
  let d := stretchTolerance n
  let B := N + (n : ℝ) + 2
  have hd : d < 1 := (stretchTolerance_antitone (Nat.zero_le n)).trans_lt (by norm_num [stretchTolerance])
  have hmember (t : ℝ) (ht : t ∈ Icc 1 N) : (t : ℂ) ∈ stretchExhaustion N n := by
    refine ⟨?_, ?_⟩
    · change d < (t : ℂ).re
      simpa only [Complex.ofReal_re] using hd.trans_le ht.1
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht.1)]
      linarith [ht.2, Nat.cast_nonneg (α := ℝ) n]
  have h₁ : (1 : ℂ) ∈ stretchExhaustion N n := by
    simpa only [Complex.ofReal_one] using hmember 1 ⟨le_rfl, hN.le⟩
  have hsub : closure (stretchExhaustion N n) ⊆ {w : ℂ | d ≤ w.re} :=
    closure_minimal (fun w hw => show d ≤ w.re from le_of_lt hw.1) (isClosed_le continuous_const Complex.continuous_re)
  refine ⟨⟨(isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball,
    h₁, (isCompact_closedBall (0 : ℂ) B).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall),
    fun w hw => (stretchTolerance_pos n).trans_le (hsub hw)⟩, ?_,
    hmember N ⟨hN.le, le_rfl⟩⟩
  exact (convex_halfSpace_re_gt d).inter (convex_ball 0 B)

private theorem subset_stretchExhaustion {N : ℝ} {R : Set ℂ}
    (hR : StretchNeighborhood R) : ∃ n, R ⊆ stretchExhaustion N n := by
  let K := closure R
  have hK : IsCompact K := hR.2.2.1
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn ⟨1, subset_closure hR.2.1⟩ Complex.continuous_re.continuousOn
  obtain ⟨n, hn⟩ := stretchTolerance_small (hR.2.2.2 hw)
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt (B - N)
  refine ⟨max n m, fun z hz => ⟨?_, ?_⟩⟩
  · exact ((stretchTolerance_antitone (le_max_left n m)).trans_lt hn).trans_le (hmin (subset_closure hz))
  · rw [Metric.mem_ball, dist_zero_right]
    have ht : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
    linarith [hB z (subset_closure hz)]

set_option maxHeartbeats 1200000 in
theorem competitionSelectedStretch_conditional
    (selectedDepth : competitionSelectedDepth_type) (cover : competitionCover_type) :
    competitionSelectedStretch_type := by
  classical
  intro c Γ E μ U r α ν V A hreg hΓ hr hE hα hν hApos hA m l f
  let ul := jointUltrafilter V.1 U.1
  have hul : ul.toFilter = l := jointUltrafilter_toFilter _ _
  have hstand := hreg.1
  have hc := hstand.1
  have hrep := hstand.2.2.1
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  have hcov (h : ℕ) := cover hreg hΓ hr hE hα hν m (A h) (hApos h)
  choose F δ hF using hcov
  obtain ⟨W, hD, hAnn, hCenter, hSlice, hDepth⟩ := competitionMovingDisks V F hA hc hrep
  let S (j : ℕ × ℕ) := competitionSource (F j.1) (δ j.1) j.2
  let D (j : ℕ × ℕ) i := competitionDisk (F j.1) i j.2 (W j i)
  let H (j : ℕ × ℕ) i := competitionHeight (F j.1) i j.2
  let c₁ (j : ℕ × ℕ) i := competitionCenter (F j.1) i j.2 (W j i)
  let φ (j : ℕ × ℕ) i := competitionCoordinate (F j.1) i j.2 (W j i)
  let ψ (j : ℕ × ℕ) i := (Geometry.normalizedRiemannPair (D j i) (c₁ j i)).1
  let d (j : ℕ × ℕ) i := competitionDepth (F j.1) i j.2 (W j i)
  let label (j : ℕ × ℕ) x := competitionLabel (F j.1) j.2 (W j) x
  let cutoff (j : ℕ × ℕ) x := orbitFirstEntryTime c r α j.2 x + competitionMaxTime (F j.1) j.2
  have hsize : ∀ᶠ j in l, Base.planeArea E / 2 ≤ Base.planeArea (S j) ∧
      ∀ x ∈ S j, ∀ t ≤ cutoff j x,
        α - competitionMinScale (F j.1) / (A j.1 : ℝ) ≤ ‖(f^[t]) x‖ / r j.2 := by
    change ∀ᶠ h in freeFilter V, ∀ᶠ n in freeFilter U, _
    exact .of_forall fun h => ((hF h).2.2.2.2.2).mono fun _ h => ⟨h.1, fun x hx => (h.2 x hx).2⟩
  have hIn : ∀ᶠ j in l, ∀ i, (fun z : ℂ => (r j.2 : ℂ) * z) '' competitionBall (F j.1) i ⊆ D j i :=
    hD.mono fun j hj i => (hj i).1
  have hFirst : ∀ᶠ j in l, ∀ x ∈ S j, ∃ a, label j x = some a ∧
      a.1 + (F j.1).T a.2 j.2 ≤ cutoff j x ∧ (f^[a.1]) x ∈ D j a.2 ∧
        ∀ t < a.1, (f^[t]) x ∉ D j a.2 :=
    hIn.mono fun j hj x hx => selected_entry_controls (W j) (hr.1 j.2) hx hj
  have hlabels : ∀ᶠ j in l, Base.planeArea E / 2 ≤ Base.planeArea (S j) ∧
      ∀ x ∈ S j, ∃ a, label j x = some a := by
    filter_upwards [hsize, hFirst] with j hsz hf
    exact ⟨hsz.1, fun x hx => (hf x hx).imp fun _ h => h.1⟩
  have hDepthFirst := selectedDepth V F δ W hr hE.2.1 hA hc hrep
    (hsize.mono fun _ h => h.2) hIn hAnn hSlice hDepth
  have hsmallMin (h : ℕ) : competitionMinScale (F h) ≤ 1 := by
    let i : Fin (F h).M := ⟨0, (F h).positive⟩
    have hs := ((F h).row i).2.2.2.2.2.2.2.2.1
    have ha : (1 : ℝ) ≤ A h := by exact_mod_cast hApos h
    have hspos : 0 < (F h).s i := ((F h).row i).2.2.2.2.2.1
    have hm : competitionMinScale (F h) ≤ (F h).s i :=
      Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ i)
    exact hm.trans ((le_mul_of_one_le_left hspos.le ha).trans
      (hs.le.trans (div_le_one (zero_lt_one.trans_le ha) |>.mpr ha)))
  have hdeficit : ∀ᶠ j in l, α / 2 ≤ α - competitionMinScale (F j.1) / (A j.1 : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / α)
    change ∀ᶠ h in freeFilter V, ∀ᶠ n in freeFilter U, _
    filter_upwards [hA.eventually_ge_atTop M] with h hM'
    have hp : 0 < (A h : ℝ) := by exact_mod_cast (zero_lt_one.trans_le (hApos h))
    have hM'' : (M : ℝ) ≤ A h := by exact_mod_cast hM'
    have hh : competitionMinScale (F h) / (A h : ℝ) ≤ α / 2 := by
      rw [div_le_iff₀ hp]
      have hm := (div_lt_iff₀ hαpos).mp (hM.trans_le hM'')
      nlinarith [hsmallMin h]
    exact .of_forall fun _ => by linarith
  refine ⟨F, δ, W, fun j => (hF j.1).2.2.2.2.1 j.2,
    fun h i => ((hF h).1 i).1, hD.mono (fun j hj i => (hj i).2.2),
    hAnn, hSlice, hDepth, hlabels, ?_⟩
  intro N hN
  let R := stretchExhaustion N
  let Lift (j : ℕ × ℕ) (x : ℂ) (a : ℕ × Fin (F j.1).M) (J : ℂ → ℂ) (n : ℕ) :=
    J 1 = x ∧ Base.UnivalentOn (R n) J ∧
      EqOn ((f^[a.1]) ∘ J) (depthLogChart (φ j a.2) (ψ j a.2) ((f^[a.1]) x)) (R n) ∧
      Base.UnivalentOn (R n) ((f^[a.1 + (F j.1).T a.2 j.2]) ∘ J)
  let Local (j : ℕ × ℕ) (x : ℂ) (a : ℕ × Fin (F j.1).M) (J P : ℂ → ℂ) :=
    let U₀ := (f^[a.1]) ⁻¹' (D j a.2)
    let G := φ j a.2 ∘ (f^[a.1])
    LocalRadialStretch N U₀ G J P x ∧ P x = J (N : ℂ) ∧
      Base.Jac P x = N * ‖deriv J (N : ℂ) / deriv J 1‖ ^ 2 ∧
      ReverseRadialRecovery N U₀ G J x
  let Stage (j : ℕ × ℕ) (x : ℂ) (n : ℕ) (Z : (ℂ → ℂ) × (ℂ → ℂ)) :=
    x ∈ S j →
    (‖Z.1 (N : ℂ) - x‖ < stretchTolerance n ∧ |Base.Jac Z.2 x - N| < stretchTolerance n ∧
      ‖deriv Z.1 (N : ℂ) / deriv Z.1 1 - 1‖ < stretchTolerance n) ∧
    ∀ a, label j x = some a → Lift j x a Z.1 n ∧ Local j x a Z.1 Z.2 ∧
      ENNReal.ofReal (n : ℝ) < d j a.2 ((f^[a.1]) (Z.1 (N : ℂ)))
  have hstage (n : ℕ) : ∀ᶠ j in l, ∀ x, ∃ Z, Stage j x n Z := by
    apply (eventually_forall_sources (fun j x => ∃ Z, Stage j x n Z)).2
    intro x
    by_cases hx : ∀ᶠ j in ul.toFilter, x j ∈ S j
    swap
    · have hx' : ∀ᶠ j in ul.toFilter, x j ∉ S j := ul.eventually_not.mpr hx
      rw [← hul]
      exact hx'.mono fun j hj => ⟨(0, 0), fun h => (hj h).elim⟩
    let a (j : ℕ × ℕ) : ℕ × Fin (F j.1).M :=
      (label j (x j)).getD (0, ⟨0, (F j.1).positive⟩)
    let i j := (a j).2
    let k j := (a j).1
    let z j := (f^[k j]) (x j)
    have hentry : ∀ᶠ j in ul.toFilter, label j (x j) = some (a j) ∧
        x j ∈ E ∧ IsFirstLiftEntry c (D j (i j)) (r j.2) (α / 2) (x j) (k j) (z j) := by
      rw [hul] at hx ⊢
      filter_upwards [hx, hFirst, hsize, hdeficit] with j hj hfj hsj hde
      obtain ⟨v, hv, htime, hin, hprior⟩ := hfj (x j) hj
      have hEq : a j = v := by simp [a, hv]
      refine ⟨hv.trans (congrArg some hEq.symm), hj.1.1, rfl, ?_, ?_⟩
      · simpa [z, k, i, hEq] using hin
      · intro t ht
        change t < (a j).1 at ht
        rw [hEq] at ht
        refine ⟨by simpa [i, hEq] using hprior t ht, ?_⟩
        have htk : t ≤ cutoff j (x j) := by omega
        exact (le_div_iff₀ (hr.1 j.2)).mp (hde.trans (hsj.2 (x j) hj _ htk))
    let C (j : ℕ × ℕ) := competitionChart (F j.1) (i j) j.2
    let p (j : ℕ × ℕ) := (competitionReturns (F j.1) (i j) j.2).1
    let q (j : ℕ × ℕ) := (competitionReturns (F j.1) (i j) j.2).2
    have hdisk := hD.mono fun j h => (h (i j)).2
    have hann := (hAnn (-3) 3 le_rfl le_rfl).mono fun j h => h (i j)
    have hcenter := (hCenter (-1) le_rfl).mono fun j h => (h (i j)).2.2
    have hslice (ε : ℝ) (hε : 0 < ε) :=
      (hSlice (-3) 3 le_rfl le_rfl ε hε).mono fun j h => h (i j)
    obtain ⟨a₀, b₀, K, hsetup, hDK, hT, hH, hratio⟩ :=
      moving_affine_lift_setup F W i hA hstand hr
        (by rwa [hul]) (by rwa [hul]) (by rwa [hul]) (fun ε he => by
          rw [hul]
          exact hslice ε he)
    let D₀ j := liftDisk f (C j) univ K (p j) (q j) a₀ b₀ (-1)
    let H₀ j := returnHeight (p j) (q j) a₀ b₀
    have hDK' : ∀ᶠ j in ul.toFilter, D₀ j = D j (i j) := hDK
    have hFE : FirstLiftEntryData ul c μ E D₀ (fun j => r j.2) (α / 2) x z k := by
      refine ⟨firstEntrySource_liftLebesgue hE, by positivity, ?_⟩
      filter_upwards [hentry, hDK] with j hj hd
      rw [show D₀ j = D j (i j) from hd]
      exact hj.2
    have hdiv : Tendsto (fun j => d j (i j) (z j)) ul.toFilter (𝓝 ∞) := by
      apply ENNReal.tendsto_nhds_top
      intro n
      have hb : ∀ᶠ j in l, ∀ y ∈ S j, ∀ b, label j y = some b →
          ENNReal.ofReal (n : ℝ) < d j b.2 ((f^[b.1]) y) := hDepthFirst (n : ℝ)
      rw [← hul] at hb
      filter_upwards [hb, hentry, hx] with j hb he hxs
      simpa [z, k, i] using hb (x j) hxs (a j) he.1
    have hdiv₀ : Tendsto (fun j => depth (D₀ j) (φ j (i j)) (H₀ j) (z j)) ul.toFilter (𝓝 ∞) := by
      have heq : Tendsto (fun j => depth (D₀ j) (φ j (i j)) (H j (i j)) (z j)) ul.toFilter (𝓝 ∞) :=
        hdiv.congr' (hDK'.mono fun j hd => by
          change depth (D j (i j)) (φ j (i j)) (H j (i j)) (z j) =
            depth (D₀ j) (φ j (i j)) (H j (i j)) (z j)
          rw [hd])
      exact (depth_rescale_asymptotics (z := z) hH hratio).2.mp heq
    have hDepthData : LiftDepthLimit ul D₀ (fun j => φ j (i j)) H₀ z a₀ b₀ ∞ :=
      ⟨by simp, hdiv₀, fun h => (h rfl).elim⟩
    have hn := affine_lift_normalization hsetup hΓ hFE hDepthData
    obtain ⟨hf, hPair⟩ := disk_data_of_annulus hsetup.1
    obtain ⟨hRn, hRnconv, hNRn⟩ := stretchExhaustion_data hN n
    obtain ⟨J, hJ, hstretch, hRatio⟩ := normalized_stretch_with_ratio hc hf hPair
      (hFE.2.2.mono fun _ hj => hj.2.2.1) hn hRn hRnconv hNRn
    obtain ⟨hdisp, P, hLocal, hJac⟩ := hstretch N hN
    have hNDepth : Tendsto (fun j => depth (D₀ j) (φ j (i j)) (H₀ j)
        ((f^[k j]) (J j (N : ℂ)))) ul.toFilter (𝓝 ∞) := by
      have ht := (ENNReal.continuous_const_mul (a := ENNReal.ofReal N)
        ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hdiv₀
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hN)).ne'] at ht
      exact ht.congr' (hLocal.mono fun j hj => hj.1.symm)
    have hOutput : Tendsto (fun j => d j (i j) ((f^[k j]) (J j (N : ℂ))))
        ul.toFilter (𝓝 ∞) := by
      have h := (depth_rescale_asymptotics (z := fun j => (f^[k j]) (J j (N : ℂ))) hH hratio).2.mpr hNDepth
      refine h.congr' (hDK'.mono fun j hd => ?_)
      change depth (D₀ j) (φ j (i j)) (H j (i j)) ((f^[k j]) (J j (N : ℂ))) =
        depth (D j (i j)) (φ j (i j)) (H j (i j)) ((f^[k j]) (J j (N : ℂ)))
      rw [hd]
    rw [← hul]
    have hε := stretchTolerance_pos n
    have hDisp := Metric.tendsto_nhds.mp hdisp _ hε
    have hJac' := Metric.tendsto_nhds.mp hJac _ hε
    have hRatio' := Metric.tendsto_nhds.mp hRatio _ hε
    have hOut := ENNReal.tendsto_nhds_top_iff_nat.mp hOutput n
    filter_upwards [hentry, hDK', hT, hJ (R n) hRn, hLocal, hDisp, hJac', hRatio', hOut]
      with j he hk ht hj hl hdi hjac hra hou
    refine ⟨(J j, P j), fun _ => ⟨?_, ?_⟩⟩
    · exact ⟨by simpa [dist_eq_norm] using hdi, by simpa [Real.dist_eq] using hjac,
        by simpa [dist_eq_norm] using hra⟩
    · intro b hb
      have hb' : b = a j := Option.some.inj (hb.symm.trans he.1)
      subst b
      refine ⟨⟨hj.1, hj.2.1, hj.2.2.1, ?_⟩, ?_,
        by simpa [i, k] using hou⟩
      · simpa [k, i, ht] using hj.2.2.2
      · have hLocal' : LocalRadialStretch N ((f^[k j]) ⁻¹' D₀ j)
            (φ j (i j) ∘ (f^[k j])) (J j) (P j) (x j) ∧
            P j (x j) = J j (N : ℂ) ∧
            Base.Jac (P j) (x j) = N * ‖deriv (J j) (N : ℂ) / deriv (J j) 1‖ ^ 2 ∧
            ReverseRadialRecovery N ((f^[k j]) ⁻¹' D₀ j)
              (φ j (i j) ∘ (f^[k j])) (J j) (x j) := hl.2
        simpa only [Local, hk] using hLocal'
  have hmono j x n m Z (hnm : n ≤ m) (hm : Stage j x m Z) : Stage j x n Z := by
    intro hx
    obtain ⟨⟨hd, hj, hr⟩, h⟩ := hm hx
    have hε := stretchTolerance_antitone hnm
    refine ⟨⟨hd.trans_le hε, hj.trans_le hε, hr.trans_le hε⟩, fun a ha => ?_⟩
    obtain ⟨⟨h1, hu, heq, hu'⟩, hl, hdp⟩ := h a ha
    have hm := stretchExhaustion_mono N hnm
    exact ⟨⟨h1, ⟨⟨(stretchExhaustion_data hN n).1.1, fun z hz => hu.1.2 z (hm hz)⟩,
      hu.2.mono hm⟩, heq.mono hm, ⟨⟨(stretchExhaustion_data hN n).1.1,
      fun z hz => hu'.1.2 z (hm hz)⟩, hu'.2.mono hm⟩⟩, hl,
      (ENNReal.ofReal_le_ofReal (by exact_mod_cast hnm)).trans_lt hdp⟩
  obtain ⟨Z, hZ⟩ := simultaneous_labeled_choice
    (competition_outer_index_tendsto V U) (I := fun _ => ℂ) Stage hmono hstage
  refine ⟨fun j x => (Z j x).1, fun j x => (Z j x).2, ?_, ?_, ?_, ?_⟩
  · intro Y hY
    obtain ⟨n, hn⟩ := subset_stretchExhaustion (N := N) hY
    filter_upwards [hZ n] with j hj x hx a ha
    obtain ⟨h1, hu, heq, hu'⟩ := ((hj x hx).2 a ha).1
    exact ⟨h1, ⟨⟨hY.1, fun z hz => hu.1.2 z (hn hz)⟩, hu.2.mono hn⟩,
      heq.mono hn, ⟨⟨hY.1, fun z hz => hu'.1.2 z (hn hz)⟩, hu'.2.mono hn⟩⟩
  · exact (hZ 0).mono fun j hj x hx a ha => ((hj x hx).2 a ha).2.1
  · intro ε he
    obtain ⟨n, hn⟩ := stretchTolerance_small he
    exact (hZ n).mono fun j hj x hx =>
      ⟨(hj x hx).1.1.trans hn, (hj x hx).1.2.1.trans hn, (hj x hx).1.2.2.trans hn⟩
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_ge B
    exact (hZ n).mono fun j hj x hx a ha =>
      (ENNReal.ofReal_le_ofReal hn).trans_lt ((hj x hx).2 a ha).2.2

end YeChenExp

theorem _root_.«YeChenExp».«competitionSelectedStretch» : _root_.«Specs».«YeChenExp».«LSelectedStretch».«competitionSelectedStretch_type» :=
  @_root_.«YeChenExp».«competitionSelectedStretch_conditional» (@_root_.«YeChenExp».«competitionSelectedDepth») (@_root_.«YeChenExp».«competitionCover»)
