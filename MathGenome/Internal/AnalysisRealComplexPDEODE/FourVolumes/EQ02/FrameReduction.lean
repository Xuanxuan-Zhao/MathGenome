import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.FrameReduction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open D13Unified Filter Set Matrix Module
open scoped Matrix.Norms.Operator Topology
noncomputable section
namespace FourVolumes.EQ02.FrameReduction
variable {𝕂 : Type} [RCLike 𝕂] {m n : ℕ}
local notation "V" => (Fin n → 𝕂)
local notation "M" => Matrix (Fin n) (Fin n) 𝕂
set_option maxHeartbeats 900000
open Ch07.VariationConstants
private lemma extendAt {v : Fin m → V} (h : LinearIndependent 𝕂 v) :
    ∃ (e : Fin m ⊕ Fin (n-m) ≃ Fin n) (b : Basis (Fin n) 𝕂 V),
      ∀ i, b (e (.inl i)) = v i := by
  classical
  let b := Basis.sumExtend h
  have := Module.Finite.finite_basis b
  have : Finite (Basis.sumExtendIndex h) := Finite.of_injective
    (Sum.inr : Basis.sumExtendIndex h → Fin m ⊕ Basis.sumExtendIndex h) Sum.inr_injective
  let := Fintype.ofFinite (Basis.sumExtendIndex h)
  have hc := finrank_eq_card_basis b
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hc
  have he : n = m + Fintype.card (Basis.sumExtendIndex h) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hc
  let d := Fintype.equivOfCardEq (α := Fin (n-m)) (β := Basis.sumExtendIndex h)
    (by rw [Fintype.card_fin]; omega)
  let f := Fintype.equivOfCardEq (α := Fin m ⊕ Basis.sumExtendIndex h) (β := Fin n)
    (by rw [Fintype.card_fin]; exact hc.symm)
  refine ⟨(Equiv.sumCongr (Equiv.refl _) d).trans f, b.reindex f, fun i => ?_⟩
  change b.reindex f (f (.inl i)) = _
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  simp [b, Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
  rfl

variable {I : TimeInterval} {A H D B : ℝ → Matrix (Fin n) (Fin n) 𝕂} {s : ℝ}

private lemma ud (h : I.carrier.Nontrivial) : UniqueDiffOn ℝ I.carrier := by
  have c := convex_iff_ordConnected.mpr I.ordConnected
  exact uniqueDiffOn_convex c (c.nontrivial_iff_nonempty_interior.mp h)

private lemma localUnit (h : I.carrier.Nontrivial) (hs : s ∈ I.carrier)
    (hc : ContinuousOn H I.carrier) (hu : IsUnit (H s)) :
    ∃ J : TimeInterval, J.carrier ⊆ I.carrier ∧ J.carrier ∈ 𝓝[I.carrier] s ∧
      J.carrier.Nontrivial ∧ s ∈ J.carrier ∧ ∀ t ∈ J.carrier, IsUnit (H t) := by
  have hd : ContinuousOn (fun t => (H t).det) I.carrier :=
    continuous_id.matrix_det.comp_continuousOn hc
  have hn := (isUnit_iff_ne_zero.mp ((H s).isUnit_iff_isUnit_det.mp hu))
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhdsWithin_iff.mp ((hd s hs).eventually (isOpen_ne.mem_nhds hn))
  have hb := Metric.ball_mem_nhds s he
  obtain ⟨t, ht, ne⟩ := accPt_iff_nhds.mp (ud h s hs).accPt _ hb
  have sc : s ∈ Metric.ball s ε ∩ I.carrier := ⟨Metric.mem_ball_self he, hs⟩
  refine ⟨⟨_, ⟨s, sc⟩, (convex_iff_ordConnected.mp (convex_ball s ε)).inter I.ordConnected⟩,
    inter_subset_right, inter_mem (mem_nhdsWithin_of_mem_nhds hb) self_mem_nhdsWithin, ⟨t, ht, s, sc, ne⟩, sc, fun r hr => ?_⟩
  exact (H r).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hε hr))

private lemma mvDiff {S : Set ℝ} (hc : ∀ j, ContDiffOn ℝ 1 (fun t => (H t).col j) S)
    {y : ℝ → V} (hy : ContDiffOn ℝ 1 y S) :
    ContDiffOn ℝ 1 (fun t => H t *ᵥ y t) S := by
  apply contDiffOn_pi.mpr
  intro i
  simp only [mulVec, dotProduct]
  apply ContDiffOn.sum
  intro j _
  exact (contDiffOn_pi.mp (hc j) i).mul (contDiffOn_pi.mp hy j)

private lemma mvDeriv {S : Set ℝ} {t : ℝ} (hd : ∀ j,
    HasDerivWithinAt (fun r => (H r).col j) ((D t).col j) S t)
    {y : ℝ → V} {z : V} (hy : HasDerivWithinAt y z S t) :
    HasDerivWithinAt (fun r => H r *ᵥ y r) (D t *ᵥ y t + H t *ᵥ z) S t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  simp only [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (hasDerivWithinAt_pi.mp (hd j) i).mul (hasDerivWithinAt_pi.mp hy j)

private lemma homogeneous_of_deriv (hI : I.carrier.Nontrivial) (hA : ContinuousOn A I.carrier)
    {x : ℝ → V} (dx : ∀ t ∈ I.carrier, HasDerivWithinAt x (A t *ᵥ x t) I.carrier t) :
    HomogeneousSolution I A x := by
  have hd : DifferentiableOn ℝ x I.carrier := fun t ht => (dx t ht).differentiableWithinAt
  refine ⟨(contDiffOn_one_iff_derivWithin (ud hI)).mpr ⟨hd, ?_⟩, fun t ht => by simpa using dx t ht⟩
  exact (continuousOn_mulVec hA hd.continuousOn).congr
    (fun t ht => (dx t ht).derivWithin (ud hI t ht))

private lemma blocks (e : Fin m ⊕ Fin (n-m) ≃ Fin n)
    (hI : I.carrier.Nontrivial) (hs : s ∈ I.carrier) (hc : ContinuousOn B I.carrier)
    (hz : ∀ t ∈ I.carrier, ∀ i k, B t k (e (.inl i)) = 0) :
    let l := fun i => e (.inl i)
    let r := fun i => e (.inr i)
    ∀ y : ℝ → V, HomogeneousSolution I B y ↔
      HomogeneousSolution I (fun t => (B t).submatrix r r) (fun t => y t ∘ r) ∧
      ∀ t ∈ I.carrier, y t ∘ l = y s ∘ l +
        ∫ u in s..t, (B u).submatrix l r *ᵥ (y u ∘ r) := by
  intro l r y
  let g := fun u => (B u).submatrix l r *ᵥ (y u ∘ r)
  have row (t) (ht : t ∈ I.carrier) (k) :
      (B t *ᵥ y t) k = ∑ j, B t k (r j) * y t (r j) := by
    change (∑ j, B t k j * y t j) = _
    rw [← e.sum_comp (fun j => B t k j * y t j), Fintype.sum_sum_type]
    simp [hz t ht, r]
  have cg (h : ContinuousOn (fun t => y t ∘ r) I.carrier) : ContinuousOn g I.carrier := by
    apply continuousOn_pi.mpr
    intro i
    change ContinuousOn (fun t => ∑ j, B t (l i) (r j) * y t (r j)) _
    apply continuousOn_finsetSum
    intro j _
    exact ((continuous_id.matrix_elem (l i) (r j)).comp_continuousOn hc).mul
      (continuousOn_pi.mp h j)
  constructor
  · intro hy
    have dy (t) (ht : t ∈ I.carrier) (k) :
        HasDerivWithinAt (fun u => y u k) (∑ j, B t k (r j) * y t (r j)) I.carrier t := by
      rw [← row t ht k]
      simpa using hasDerivWithinAt_pi.mp (hy.2 t ht) k
    have cr : ContDiffOn ℝ 1 (fun t => y t ∘ r) I.carrier :=
      contDiffOn_pi.mpr (fun i => contDiffOn_pi.mp hy.1 (r i))
    refine ⟨⟨cr, fun t ht => ?_⟩, fun t ht => ?_⟩
    · rw [Pi.zero_apply, add_zero]
      exact hasDerivWithinAt_pi.mpr (fun i => dy t ht (r i))
    · have cl : ContinuousOn (fun t => y t ∘ l) I.carrier :=
        continuousOn_pi.mpr (fun i => continuousOn_pi.mp hy.1.continuousOn (l i))
      have hi := integral_eq_sub_on_interval I.ordConnected cl (cg cr.continuousOn)
        (fun u hu => hasDerivWithinAt_pi.mpr (fun i => dy u hu (l i))) hs ht
      exact (congrArg (y s ∘ l + ·) hi).trans (add_sub_cancel _ _) |>.symm
  · rintro ⟨hr, hl⟩
    apply homogeneous_of_deriv hI hc
    intro t ht
    have dl : HasDerivWithinAt (fun u => y u ∘ l) (g t) I.carrier t :=
      ((hasDerivWithinAt_integral_on_interval I.ordConnected (cg hr.1.continuousOn) hs ht).const_add
        (y s ∘ l)).congr_of_mem hl ht
    have dr := hr.2 t ht
    rw [Pi.zero_apply, add_zero] at dr
    apply hasDerivWithinAt_pi.mpr
    intro k
    rw [row t ht k]
    obtain ⟨i | i, rfl⟩ := e.surjective k
    · exact hasDerivWithinAt_pi.mp dl i
    · exact hasDerivWithinAt_pi.mp dr i

private lemma transport
    (hI : I.carrier.Nontrivial) (hs : s ∈ I.carrier)
    (hA : ContinuousOn A I.carrier) (hB : ContinuousOn B I.carrier)
    (hu : ∀ t ∈ I.carrier, IsUnit (H t))
    (hd : ∀ t ∈ I.carrier, ∀ j, HasDerivWithinAt (fun r => (H r).col j)
      ((D t).col j) I.carrier t)
    (hb : ∀ t ∈ I.carrier, B t = (H t)⁻¹ * (A t * H t - D t)) :
    (∀ x y, EqOn x (fun t => H t *ᵥ y t) I.carrier →
      (HomogeneousSolution I A x ↔ HomogeneousSolution I B y)) ∧
    (∀ x, HomogeneousSolution I A x →
      ∃ y, HomogeneousSolution I B y ∧ EqOn x (fun t => H t *ᵥ y t) I.carrier ∧
        ∀ z, EqOn x (fun t => H t *ᵥ z t) I.carrier → EqOn z y I.carrier) := by
  have push (y : ℝ → V) (hy : HomogeneousSolution I B y) :
      HomogeneousSolution I A (fun t => H t *ᵥ y t) := by
    apply homogeneous_of_deriv hI hA
    intro t ht
    have dy := hy.2 t ht
    rw [Pi.zero_apply, add_zero] at dy
    have d := mvDeriv (hd t ht) dy
    rw [mulVec_mulVec, hb t ht, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((H t).isUnit_iff_isUnit_det.mp (hu t ht)),
      Matrix.one_mul, Matrix.sub_mulVec, add_sub_cancel, ← mulVec_mulVec] at d
    exact d
  have changeCurve {C : ℝ → M} {x y : ℝ → V} (h : HomogeneousSolution I C x)
      (eq : EqOn y x I.carrier) : HomogeneousSolution I C y := by
    refine ⟨h.1.congr (fun _ ht => eq ht), fun t ht => ?_⟩
    rw [eq ht]
    exact (h.2 t ht).congr_of_mem (fun _ hr => eq hr) ht
  have liftX (x) (hx : HomogeneousSolution I A x) :
      ∃ y, HomogeneousSolution I B y ∧ EqOn x (fun t => H t *ᵥ y t) I.carrier ∧
        ∀ z, EqOn x (fun t => H t *ᵥ z t) I.carrier → EqOn z y I.carrier := by
    obtain ⟨y, hy, _⟩ := C04_01.initialValue I B 0 s ((H s)⁻¹ *ᵥ x s)
      ⟨hI, hB, continuousOn_const⟩ hs
    have start : H s *ᵥ y s = x s := by
      rw [hy.2.2, mulVec_mulVec, mul_nonsing_inv _ ((H s).isUnit_iff_isUnit_det.mp (hu s hs)),
        one_mulVec]
    obtain ⟨w, _, uniq⟩ := C04_01.initialValue I A 0 s (x s) ⟨hI, hA, continuousOn_const⟩ hs
    have eq := (uniq x ⟨hx, hs, rfl⟩).trans
      (uniq _ ⟨push y hy.1, hs, start⟩).symm
    exact ⟨y, hy.1, eq, fun z hz t ht =>
      mulVec_injective_of_isUnit (hu t ht) ((hz ht).symm.trans (eq ht))⟩
  refine ⟨fun x y eq => ⟨fun hx => ?_, fun hy => changeCurve (push y hy) eq⟩, liftX⟩
  obtain ⟨z, hz, _, uniq⟩ := liftX x hx
  exact changeCurve hz (uniq y eq)

private lemma matrixCont {S : Set ℝ}
    (hc : ∀ j, ContinuousOn (fun t => (H t).col j) S) : ContinuousOn H S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_matrix
  intro i j
  exact continuousOn_iff_continuous_domRestrict.mp (continuousOn_pi.mp (hc j) i)

private lemma atPoint (hI : I.carrier.Nontrivial) (hA : ContinuousOn A I.carrier)
    {X : Fin m → ℝ → V} (hx : ∀ i, HomogeneousSolution I A (X i))
    (hli : LinearIndependent 𝕂 (fun i (t : I.carrier) => X i t)) (hs : s ∈ I.carrier) :
    LinearIndependent 𝕂 (fun i => X i s) := by
  let u : Fin m → homogeneousSpace I A :=
    fun i => ⟨fun t => X i t, X i, hx i, fun _ => rfl⟩
  have hu : LinearIndependent 𝕂 u :=
    LinearIndependent.of_comp (homogeneousSpace I A).subtype hli
  obtain ⟨f, hf⟩ := C04_01.evaluationEquiv I A ⟨s, hs⟩ hI hA
  have h := hu.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)
  rw [hf] at h
  exact h

theorem reduction : Specs.FourVolumes.EQ02.FrameReduction.reduction := by
  intro K _ p q _ T C X hT hC hx hli a ha
  obtain ⟨e, b, eb⟩ := extendAt (atPoint hT hC hx hli ha)
  let F : ℝ → Matrix (Fin q) (Fin q) K := fun t => Matrix.of fun k j =>
    Sum.elim (fun i => X i t k) (fun i => b (e (.inr i)) k) (e.symm j)
  let G : ℝ → Matrix (Fin q) (Fin q) K := fun t => Matrix.of fun k j =>
    Sum.elim (fun i => (C t *ᵥ X i t) k) (fun _ => 0) (e.symm j)
  have fl (i t) : (F t).col (e (.inl i)) = X i t := by
    funext k
    simp [Matrix.col, F]
  have fr (i t) : (F t).col (e (.inr i)) = b (e (.inr i)) := by
    funext k
    simp [Matrix.col, F]
  have gl (i t) : (G t).col (e (.inl i)) = C t *ᵥ X i t := by
    funext k
    simp [Matrix.col, G]
  have gr (i t) : (G t).col (e (.inr i)) = 0 := by
    funext k
    simp [Matrix.col, G]
  have fa : (F a).col = b := by
    funext j
    obtain ⟨i | i, rfl⟩ := e.surjective j
    · exact (fl i a).trans (eb i).symm
    · exact fr i a
  have unit : IsUnit (F a) := linearIndependent_col_iff_isUnit.mp (fa.symm ▸ b.linearIndependent)
  have cf (j) : ContDiffOn ℝ 1 (fun t => (F t).col j) T.carrier := by
    obtain ⟨i | i, rfl⟩ := e.surjective j
    · simp only [fl]
      exact (hx i).1
    · simp only [fr]
      exact contDiffOn_const
  have hf : ContinuousOn F T.carrier := matrixCont fun j => (cf j).continuousOn
  have hg : ContinuousOn G T.carrier := by
    apply matrixCont
    intro j
    obtain ⟨i | i, rfl⟩ := e.surjective j
    · simp only [gl]
      exact continuousOn_mulVec hC (hx i).1.continuousOn
    · simp only [gr]
      exact continuousOn_const
  obtain ⟨J, sub, nb, nt, aj, inv⟩ := localUnit hT ha hf unit
  have df (t) (ht : t ∈ J.carrier) (j) :
      HasDerivWithinAt (fun r => (F r).col j) ((G t).col j) J.carrier t := by
    obtain ⟨i | i, rfl⟩ := e.surjective j
    · simp only [fl, gl]
      simpa using ((hx i).2 t (sub ht)).mono sub
    · simp only [fr, gr]
      exact hasDerivWithinAt_const _ _ _
  let R := fun t => (F t)⁻¹ * (C t * F t - G t)
  have ci : ContinuousOn (fun t => (F t)⁻¹) J.carrier := by
    intro t ht
    have u := ((F t).isUnit_iff_isUnit_det.mp (inv t ht)).ne_zero
    have d : ContinuousAt Ring.inverse (F t).det := by
      simp_rw [show (Ring.inverse : K → K) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ u
    exact (continuousAt_matrix_inv _ d).comp_continuousWithinAt ((hf.mono sub) t ht)
  have cr : ContinuousOn R J.carrier := ci.mul (((hC.mul hf).sub hg).mono sub)
  have zr (t) (_ : t ∈ J.carrier) (i k) : R t k (e (.inl i)) = 0 := by
    have zz (j) : (C t * F t - G t) j (e (.inl i)) = 0 := by
      change (C t *ᵥ (F t).col (e (.inl i))) j - (G t).col (e (.inl i)) j = 0
      rw [fl, gl, sub_self]
    simp [R, Matrix.mul_apply, zz]
  have tr := transport nt aj (hC.mono sub) cr inv df (fun _ _ => rfl)
  refine ⟨J, e, F, G, R, sub, nb, nt, fl, fun i t => (fr i t).trans (fr i a).symm,
    inv, fun v => ⟨(mvDiff cf contDiffOn_const).mono sub, ?_⟩, cr, fun _ _ => rfl,
    zr, tr.1, tr.2, blocks e nt aj cr zr⟩
  intro t ht
  simpa using mvDeriv (df t ht) (hasDerivWithinAt_const t J.carrier v)

end FourVolumes.EQ02.FrameReduction
