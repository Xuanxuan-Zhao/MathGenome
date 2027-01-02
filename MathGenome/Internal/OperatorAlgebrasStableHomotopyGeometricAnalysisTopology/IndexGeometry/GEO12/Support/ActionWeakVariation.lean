import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionWeakVariation
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace IndexGeometry.GEO12.ActionVariation
open scoped ENNReal
variable {l r : ℝ} {K : Set ℝ} {p b c : ℝ≥0∞} {f g : ℝ → ℝ → ℝ}
local notation "J" => Icc l r
local notation "μ" => volume.restrict (Icc l r)

private def Ctrl (l r : ℝ) (K : Set ℝ) (p : ℝ≥0∞) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ K, AEStronglyMeasurable (f t) (volume.restrict (Icc l r))) ∧
  ∃ a : ℝ → ℝ, MemLp a p (volume.restrict (Icc l r)) ∧
    ∀ s ∈ Icc l r, ∀ t ∈ K, ‖f t s‖ ≤ a s

private lemma Ctrl.atTime (hf : Ctrl l r K p f) {t} (ht : t ∈ K) : MemLp (f t) p μ := by
  obtain ⟨h,a,ha,H⟩ := hf
  exact ha.mono (h t ht) ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
    (H s hs t ht).trans (le_abs_self _))

private lemma Ctrl.add (hf : Ctrl l r K p f) (hg : Ctrl l r K p g) :
    Ctrl l r K p (fun t s => f t s + g t s) := by
  obtain ⟨h,a,ha,H⟩ := hf
  obtain ⟨k,d,hd,D⟩ := hg
  exact ⟨fun t ht => (h t ht).add (k t ht), _, ha.add hd, fun s hs t ht =>
    (norm_add_le _ _).trans (add_le_add (H s hs t ht) (D s hs t ht))⟩

private lemma Ctrl.mul [p.HolderTriple b c] (hf : Ctrl l r K p f) (hg : Ctrl l r K b g) :
    Ctrl l r K c (fun t s => f t s * g t s) := by
  obtain ⟨h,a,ha,H⟩ := hf
  obtain ⟨k,d,hd,D⟩ := hg
  refine ⟨fun t ht => (h t ht).mul (k t ht), _, ha.fun_mul hd, fun s hs t ht => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (H s hs t ht) (D s hs t ht) (norm_nonneg _) ((norm_nonneg _).trans (H s hs t ht))

private lemma ctrlSum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ → ℝ}
    (h : ∀ i, Ctrl l r K p (F i)) : Ctrl l r K p (fun t s => ∑ i, F i t s) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ => aestronglyMeasurable_const, _, memLp_const 0, by simp⟩
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma ctrlCont (hk : IsCompact K)
    (hf : ContinuousOn (fun x : ℝ × ℝ => f x.1 x.2) (K ×ˢ J)) :
    Ctrl l r K p f := by
  obtain ⟨C,hC⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn hf
  refine ⟨fun t ht => ?_, _, memLp_const C, fun s hs t ht => hC (t,s) ⟨ht,hs⟩⟩
  exact (hf.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨ht,hs⟩)).aestronglyMeasurable measurableSet_Icc

private lemma ctrlFixed {a : ℝ → ℝ} (ha : MemLp a p μ) : Ctrl l r K p (fun _ => a) :=
  ⟨fun _ _ => ha.aestronglyMeasurable, _, ha.norm, fun _ _ _ _ => le_rfl⟩

variable {n : ℕ}
local notation "E" => Fin n → ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
variable {O : Set (Fin n → ℝ)} {G : ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : ℝ × (Fin n → ℝ) → ℝ}
local notation "S" => (Set.prod (Icc l r) O)
private def partialQ (A : Set (ℝ × (E))) (i : Fin n) (u : ℝ × (E) → ℝ) (x : ℝ × (E)) :=
  fderivWithin ℝ u A x (0, Pi.single i 1)

private lemma partial_cont (hl : l < r) (ho : IsOpen O) (hu : ContDiffOn ℝ ∞ U S) (i : Fin n) :
    ContinuousOn (partialQ S i U) S :=
  (hu.continuousOn_fderivWithin ((uniqueDiffOn_Icc hl).prod ho.uniqueDiffOn) (by simp)).clm_apply continuousOn_const

private def dq (A : Set (ℝ × (E))) (u : ℝ × (E) → ℝ) (x : ℝ × (E)) :=
  (fderivWithin ℝ u A x).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))

private lemma dq_spec (ho : IsOpen O) (hu : ContDiffOn ℝ ∞ U S)
    {s : ℝ} {y : E} (hs : s ∈ J) (hy : y ∈ O) :
    HasFDerivAt (fun a => U (s,a)) (dq S U (s,y)) y := by
  have H : HasFDerivAt (fun a : E => (s,a)) (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id _)
  exact (hu.differentiableOn (by simp) _ ⟨hs,hy⟩).hasFDerivWithinAt.comp_hasFDerivAt y H
    (by filter_upwards [ho.mem_nhds hy] with a ha using ⟨hs,ha⟩)

private def dg (A : Set (ℝ × (E))) (i : Fin n) (G : ℝ × (E) → Mat) (x : ℝ × (E)) : Mat :=
  Matrix.of fun j k => partialQ A i (fun a => G a j k) x

variable (ho : IsOpen O) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (Icc l r ×ˢ O))
  (hu : ContDiffOn ℝ ∞ U (Icc l r ×ˢ O))
include ho hg hu in
private lemma force_eq {s : ℝ} {y : E} (hs : s ∈ J) (hy : y ∈ O) (v : E) (i : Fin n) :
    force G U s y v i = lagrangian (dg S i G) (partialQ S i U) s y v := by
  have H := ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      ((dq_spec ho (hg j k) hs hy).mul_const (v j)).mul_const (v k)).mul_const
        (2:ℝ)⁻¹).fun_add (dq_spec ho hu hs hy)
  unfold force lagrangian
  simp only [div_eq_mul_inv]
  rw [H.fderiv]
  simp [dg, partialQ, dq, mul_comm, mul_left_comm]

private lemma ctrlLag {Q V : ℝ → ℝ → (E)}
    (hG : ∀ j k, Ctrl l r K ⊤ (fun t s => G (s,Q t s) j k))
    (hU : Ctrl l r K 1 (fun t s => U (s,Q t s)))
    (hV : ∀ j, Ctrl l r K 2 (fun t s => V t s j)) :
    Ctrl l r K 1 (fun t s => lagrangian G U s (Q t s) (V t s)) := by
  simp only [lagrangian, div_eq_mul_inv]
  have A : ∀ j k, Ctrl l r K 2 (fun t s => G (s,Q t s) j k * V t s j) :=
    fun j k => (hG j k).mul (hV j)
  exact ((ctrlSum fun j => ctrlSum fun k => (A j k).mul (c := 1) (hV k)).mul
    (ctrlFixed (memLp_const (p := ⊤) (2:ℝ)⁻¹))).add hU


private def shift (y : E) (a : ℝ) (i : Fin n) (t : ℝ) := y + (t*a) • Pi.single i (1:ℝ)

include ho in
private lemma shift_deriv (h : ContDiffOn ℝ ∞ U S) {s : ℝ} (hs : s ∈ J)
    (y : E) (a : ℝ) (i : Fin n) (t : ℝ) (hy : shift y a i t ∈ O) :
    HasDerivAt (fun u => U (s,shift y a i u)) (partialQ S i U (s,shift y a i t) * a) t := by
  have H : HasDerivAt (shift y a i) (a • Pi.single i (1:ℝ)) t := by
    unfold shift; simpa only [one_mul] using (((hasDerivAt_id' t).mul_const a).smul_const
      (Pi.single i (1:ℝ))).const_add y
  simpa [Function.comp_def, dq, partialQ, mul_comm] using
    (dq_spec ho h hs hy).comp_hasDerivAt t H

private lemma algebra (A B : Mat) (v : E) (i : Fin n) (a w : ℝ)
    (h : ∀ j k, A j k = A k j) :
    (∑ j, ∑ k, ((B j k * a * v j + A j k * (w * (Pi.single i (1:ℝ) : E) j)) * v k +
      A j k * v j * (w * (Pi.single i (1:ℝ) : E) k))) / 2 =
    (∑ k, A i k * v k) * w + (∑ j, ∑ k, B j k * v j * v k) / 2 * a := by
  simp only [add_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite, ite_mul,
    mul_zero, zero_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum (j : Fin n) : (∑ k, if j = i then A j k * w * v k else 0) =
      if j = i then ∑ k, A j k * w * v k else 0 := by by_cases hj : j = i <;> simp [hj]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [show ∀ j, A j i = A i j from fun j => h j i]
  simp only [mul_right_comm (A i _) w, ← Finset.sum_mul,
    mul_right_comm (B _ _) a, mul_right_comm (_ * _) a]
  ring

include ho hg hu in
private lemma lag_deriv {s : ℝ} (hs : s ∈ J) (y v : E) (a w : ℝ) (i : Fin n)
    (t : ℝ) (hy : shift y a i t ∈ O)
    (h : ∀ j k, G (s,shift y a i t) j k = G (s,shift y a i t) k j) :
    HasDerivAt (fun u => lagrangian G U s (shift y a i u) (shift v w i u))
      (momentum G s (shift y a i t) (shift v w i t) i * w +
       lagrangian (dg S i G) (partialQ S i U) s (shift y a i t) (shift v w i t) * a) t := by
  have V (j : Fin n) : HasDerivAt (fun u => shift v w i u j) (w * (Pi.single i (1:ℝ) : E) j) t := by
    simpa [shift] using (((hasDerivAt_id' t).mul_const w).mul_const
      ((Pi.single i (1:ℝ) : E) j)).const_add (v j)
  have H := ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      ((shift_deriv ho (hg j k) hs y a i t hy).fun_mul (V j)).fun_mul (V k)).div_const 2).fun_add
        (shift_deriv ho hu hs y a i t hy)
  unfold lagrangian momentum
  rw [add_mul, ← add_assoc, ← algebra _ _ _ _ _ _ h]
  exact H

variable {q : ℝ → Fin n → ℝ} {z : ℝ → ℝ}
include ho in
private lemma tube (hq : ContinuousOn q J) (hz : ContinuousOn z J) (hm : MapsTo q J O)
    (i : Fin n) : ∃ K : Set ℝ, IsCompact K ∧ K ∈ 𝓝 0 ∧
    ∀ t ∈ K, ∀ s ∈ J, shift (q s) (z s) i t ∈ O := by
  let F := fun x : ℝ × ((Fin n → ℝ) × ℝ) => shift x.2.1 x.2.2 i x.1
  have hf : Continuous F := by unfold F shift; fun_prop
  obtain ⟨u,v,hu,_,h0,hv,H⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    (isCompact_Icc.image_of_continuousOn (hq.prodMk hz)) (ho.preimage hf) (by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      change t = 0 at ht
      obtain ⟨s,hs,rfl⟩ := hy
      simpa [F,shift,ht] using hm hs)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h0 (mem_singleton _)))
  obtain ⟨ε,he,hed⟩ := exists_between hδ
  exact ⟨_, isCompact_closedBall (0:ℝ) ε, Metric.closedBall_mem_nhds _ he, fun t ht s hs =>
    H (show (t,(q s,z s)) ∈ u ×ˢ v from
      ⟨hd (Metric.closedBall_subset_ball hed ht),hv ⟨s,hs,rfl⟩⟩)⟩

private lemma shifted_velocity (hl : l < r)
    (hq : AbsolutelyContinuousOnInterval q l r) (hz : AbsolutelyContinuousOnInterval z l r)
    (i : Fin n) (t : ℝ) :
    AbsolutelyContinuousOnInterval (fun s => shift (q s) (z s) i t) l r ∧
    deriv (fun s => shift (q s) (z s) i t) =ᵐ[μ]
      fun s => shift (deriv q s) (deriv z s) i t := by
  constructor
  · exact hq.add ((hz.const_mul t).smul
      (contDiffOn_const.absolutelyContinuousOnInterval))
  · have h1 := hq.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have h2 := hz.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le hl.le]
    filter_upwards [h1,h2] with s hs ht h
    exact ((hs h).hasDerivAt.add (((ht h).hasDerivAt.const_mul t).smul_const
      (Pi.single i (1:ℝ)))).deriv

private lemma ctrlVel (hk : IsCompact K) (hv : MemLp (deriv q) 2 μ)
    (hw : MemLp (deriv z) 2 μ) (i j : Fin n) :
    Ctrl l r K 2 (fun t s => shift (deriv q s) (deriv z s) i t j) := by
  have ht : Ctrl l r K ⊤ (fun t _ => t) := ctrlCont hk continuousOn_fst
  exact (ctrlFixed (memLp_pi_iff.mp hv j)).add
    ((ht.mul (c := 2) (ctrlFixed hw)).mul
      (ctrlFixed (memLp_const (p := ⊤) ((Pi.single i (1:ℝ) : E) j))))

private lemma ctrlCoeff (hk : IsCompact K) (hq : ContinuousOn q J) (hz : ContinuousOn z J)
    (i : Fin n) (hm : ∀ t ∈ K, ∀ s ∈ J, shift (q s) (z s) i t ∈ O)
    (h : ContinuousOn U S) :
    Ctrl l r K p (fun t s => U (s,shift (q s) (z s) i t)) := by
  apply ctrlCont hk
  have H : MapsTo Prod.snd (K ×ˢ J) J := fun _ hx => hx.2
  exact h.comp (continuousOn_snd.prodMk ((hq.comp continuousOn_snd H).add
    ((continuousOn_fst.mul (hz.comp continuousOn_snd H)).smul continuousOn_const)))
    (fun x hx => ⟨hx.2, hm _ hx.1 _ hx.2⟩)

private lemma diffInt {F D : ℝ → ℝ → ℝ} (hk : K ∈ 𝓝 0)
    (hf : Ctrl l r K 1 F) (hd : Ctrl l r K 1 D)
    (h : ∀ s ∈ J, ∀ t ∈ K, HasDerivAt (fun u => F u s) (D t s) t) :
    HasDerivAt (fun u => ∫ s, F u s ∂μ) (∫ s, D 0 s ∂μ) 0 := by
  have h0 := mem_of_mem_nhds hk
  obtain ⟨a,ha,ha'⟩ := hd.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hk
    (eventually_of_mem hk hf.1) (memLp_one_iff_integrable.mp (hf.atTime h0))
    (hd.1 0 h0) ((ae_restrict_mem measurableSet_Icc).mono ha')
    (memLp_one_iff_integrable.mp ha) ((ae_restrict_mem measurableSet_Icc).mono h)).2

@[simp] private lemma shift_zero (y : E) (a : ℝ) (i : Fin n) : shift y a i 0 = y := by
  simp [shift]

set_option maxHeartbeats 1000000 in
theorem weakVariation : WeakVariation := by
  intro n l r O G U q hl ho sym hg hu hq hm hv hmin i
  let P := fun s => momentum G s (q s) (deriv q s) i
  let B := fun s => force G U s (q s) (deriv q s) i
  let m := volume.restrict (Icc l r)
  suffices H : ∀ z : ℝ → ℝ, AbsolutelyContinuousOnInterval z l r → z l = 0 → z r = 0 →
      MemLp (deriv z) 2 m →
      MemLp P 2 m ∧ IntervalIntegrable B volume l r ∧
      (∫ s in l..r, P s * deriv z s) + (∫ s in l..r, B s * z s) = 0 by
    have h := H (fun _ => 0) contDiffOn_const.absolutelyContinuousOnInterval rfl rfl
      (by simp)
    exact ⟨h.1,h.2.1,fun z hz zl zr hw => (H z hz zl zr hw).2.2⟩
  intro z hz zl zr hw
  have cq := hq.continuousOn
  have cz := hz.continuousOn
  rw [uIcc_of_le hl.le] at cq cz
  obtain ⟨K,hk,hn,hs⟩ := tube ho cq cz hm i
  have h0 := mem_of_mem_nhds hn
  let Q := fun t s => shift (q s) (z s) i t
  let V := fun t s => shift (deriv q s) (deriv z s) i t
  let L := fun t s => lagrangian G U s (Q t s) (V t s)
  let A := fun t s => momentum G s (Q t s) (V t s) i
  let C := fun t s => lagrangian (dg (Icc l r ×ˢ O) i G)
    (partialQ (Icc l r ×ˢ O) i U) s (Q t s) (V t s)
  have vc : ∀ j, Ctrl l r K 2 (fun t s => V t s j) := ctrlVel hk hv hw i
  have gc : ∀ j k, Ctrl l r K ⊤ (fun t s => G (s,Q t s) j k) :=
    fun j k => ctrlCoeff hk cq cz i hs (hg j k).continuousOn
  have lc : Ctrl l r K 1 L := ctrlLag gc (ctrlCoeff hk cq cz i hs hu.continuousOn) vc
  have ac : Ctrl l r K 2 A := ctrlSum fun k => (gc i k).mul (vc k)
  have cc : Ctrl l r K 1 C := ctrlLag
    (fun j k => ctrlCoeff hk cq cz i hs (partial_cont hl ho (hg j k) i))
    (ctrlCoeff hk cq cz i hs (partial_cont hl ho hu i)) vc
  have aeC : C 0 =ᵐ[m] B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
    simp only [B,C,Q,V,shift_zero,force_eq ho hg hu h (hm h)]
    rfl
  have eqA : A 0 = P := by funext s; simp [A,P,Q,V]
  refine ⟨eqA ▸ ac.atTime h0, (intervalIntegrable_iff_integrableOn_Icc_of_le hl.le).mpr
    ((memLp_one_iff_integrable.mp (cc.atTime h0)).congr aeC), ?_⟩
  have zc : Ctrl l r K ⊤ (fun _ s => z s) :=
    ctrlCont hk (cz.comp continuousOn_snd (fun _ h => h.2))
  have c1 := ac.mul (c := 1) (ctrlFixed hw)
  have c2 := cc.mul (c := 1) zc
  have hd := diffInt hn lc (c1.add c2) (fun s h t ht =>
    lag_deriv ho hg hu h _ _ _ _ i t (hs t ht s h) (sym _ ⟨h,hs t ht s h⟩))
  have minimum : IsLocalMin (fun t => ∫ s, L t s ∂m) 0 := by
    filter_upwards [hn] with t ht
    obtain ⟨hac,he⟩ := shifted_velocity hl hq hz i t
    have vd : MemLp (deriv (Q t)) 2 m :=
      (memLp_congr_ae he).mpr ((memLp_pi_iff (f := V t)).mpr (fun j => (vc j).atTime ht))
    have H := hmin (Q t) hac (hs t ht) (by simp [Q,shift,zl]) (by simp [Q,shift,zr]) vd
    change (∫ s, L 0 s ∂m) ≤ ∫ s, L t s ∂m
    have L0 : L 0 = fun s => lagrangian G U s (q s) (deriv q s) := by
      funext s; simp [L,Q,V]
    rw [L0]
    refine H.trans_eq (integral_congr_ae ?_)
    filter_upwards [he] with s h
    exact congrArg (lagrangian G U s (Q t s)) h
  have zero := minimum.hasDerivAt_eq_zero hd
  rw [integral_add (memLp_one_iff_integrable.mp (c1.atTime h0))
    (memLp_one_iff_integrable.mp (c2.atTime h0)), eqA] at zero
  rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  refine Eq.trans (congrArg (_ + ·) (integral_congr_ae ?_)) zero
  filter_upwards [aeC] with s h
  exact congrArg (· * z s) h.symm

end IndexGeometry.GEO12.ActionVariation
