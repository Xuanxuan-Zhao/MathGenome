import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Normed.Operator.Extend
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDFamilyBootstrap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSectionSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSemilinearInterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDWeakPatch

noncomputable section
open scoped Manifold ContDiff Matrix Topology
namespace IndexGeometry.GEO12.ASD.Obstruction.Bootstrap
open Geometry Gauge
set_option maxHeartbeats 1000000
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
  {dim : M.dim = 4} {A : Loc M r 1}

theorem canonicalOperators (hc : Closed M) (asd : AntiSelfDual B g o dim A) :
    Operators B g o dim A (grad asd.1) (dPlus g o dim asd.1)
      (codiff g asd.1) (plusAdjoint g o dim asd.1) := by
  have h := combined_splitting hc asd
  exact ⟨sections_forms B 0, sections_forms B 1, sections_plus B g o dim,
    grad_formula asd.1, dPlus_formula g o dim asd.1,
    fun R => ⟨grad_adjoint hc g asd.1 R, dPlus_adjoint g hc o dim asd.1 R⟩,
    dPlus_grad asd, (descent_middle hc asd h).2.2.2.2.1,
    (descent_last hc asd h).2.2.2.2.1⟩

open IndexGeometry.GEO12.ASD.Obstruction.Localization P102.Sobolev
open scoped NNReal ENNReal

/-- The excess over dimension/2 doubles. Even when the input exponent
is exactly four we use only finite targets. -/
def gain (p : ℝ) := 2*p - 2

lemma gain_gt {p : ℝ} (hp : 2 < p) : p < gain p := by unfold gain; linarith

lemma gain_subcritical {p q : ℝ≥0} (hp : 2 < (p : ℝ))
    (hq : (q : ℝ) ≤ 2 * gain p) (h : p < 4) : q < criticalExponent 4 p := by
  norm_num [criticalExponent]
  rw [lt_div_iff₀ (tsub_pos_iff_lt.mpr h)]
  have h' : (p : ℝ) < 4 := by exact_mod_cast h
  apply NNReal.coe_lt_coe.mp
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub h.le, NNReal.coe_ofNat]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h'.le))
  unfold gain
  nlinarith [sq_pos_of_pos (sub_pos.mpr hp)]

theorem crossFour (R : ℝ → Prop) (step : ∀ p, 2 < p → p ≤ 4 → R p → R (gain p))
    {p : ℝ} (hp : 2 < p) (base : R p) : ∃ q, 4 < q ∧ R q := by
  by_contra! h
  have reach (n : ℕ) : ∃ q, p + n * (p-2) ≤ q ∧ R q := by
    induction n with
    | zero => exact ⟨p, by simp, base⟩
    | succ n ih =>
      obtain ⟨q,hq,rq⟩ := ih
      have hn : 0 ≤ (n:ℝ) * (p-2) := by have := sub_pos.mpr hp; positivity
      refine ⟨gain q, ?_, step q (by linarith) (le_of_not_gt fun e => h q e rq) rq⟩
      rw [Nat.cast_succ]
      unfold gain
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (4 / (p-2))
  obtain ⟨q,hq,rq⟩ := reach n
  exact h q (by linarith [(div_lt_iff₀ (sub_pos.mpr hp)).mp hn]) rq

variable {V : Submodule ℝ (Loc M r 1)} {P : ChartPartition M} {p q : ℝ}

theorem improvedLp (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (hv : Sections B V) (P : ChartPartition M) (hp : 2 < p)
    (hq : 1 ≤ q) (hle : q ≤ 2 * gain p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : V, lp g P q G b.val ≤ C * wOne g A P p G b.val := by
  by_cases he : q = 2*p ∧ p < 4
  · rw [he.1]
    exact sectionEmbedding hc B g o dim A asd P p hp he.2 V hv
  have e : V = forms B 1 :=
    SetLike.ext fun u => (hv u).trans (sections_forms B 1 u).symm
  subst V
  let t : ℝ≥0 := ⟨p, by linarith⟩
  let u : ℝ≥0 := ⟨q, by linarith⟩
  have ht : 2 < t := by exact_mod_cast (show (2 : ℝ) < t.val from hp)
  have h1 : 1 ≤ t := le_trans (by norm_num) ht.le
  have hu : 1 ≤ u := by exact_mod_cast (show (1 : ℝ) ≤ u.val from hq)
  let : Fact (1 ≤ (t : ℝ≥0∞)) := ⟨by exact_mod_cast h1⟩
  let : Fact (1 ≤ (u : ℝ≥0∞)) := ⟨by exact_mod_cast hu⟩
  obtain ⟨c⟩ := coordinates hc asd P t ht
  choose J _ hj _ using fun i => ballCompact (c.D i) h1 hu (gain_subcritical hp hle)
  obtain ⟨L,hL,h⟩ := c.lower u
  refine ⟨L * ‖J‖ * c.C, mul_nonneg (mul_nonneg hL.le (norm_nonneg _)) c.pos.le, fun b => ?_⟩
  refine (h b (fun i => J i (c.u i b)) (fun i => hj i _)).trans ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL.le
  have hn := LocalTensor.wOne_nonneg g P p asd.1 b
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg J) (mul_nonneg c.pos.le hn))).mpr
  intro i
  exact ((J i).le_opNorm _).trans (mul_le_mul (norm_le_pi_norm J i)
    (c.upper i b) (norm_nonneg _) (norm_nonneg _))

theorem embedCompletion (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (hv : Sections B V) (hp : 2 < p) (hq : 1 ≤ q) (hle : q ≤ 2 * gain p)
    (X : Completion g P G V (wOne g A P p G)) (E : Completion g P G V (lp g P q G)) :
    ∃ j : X.space.E →L[ℝ] E.space.E, (∀ v, j (X.inc v) = E.inc v) ∧
      ∀ b v, E.test v (j b) = X.test v b := by
  obtain ⟨C,_,h⟩ := improvedLp hc asd hv P hp hq hle
  let j := E.inc.extendOfNorm X.inc
  have hj (v) : j (X.inc v) = E.inc v :=
    LinearMap.extendOfNorm_eq X.dense ⟨C,fun a => by rw [E.norm,X.norm]; exact h a⟩ v
  refine ⟨j,hj,fun b v => ?_⟩
  refine X.dense.induction_on b ?_ ?_
  · exact isClosed_eq ((E.test v).continuous.comp j.continuous) (X.test v).continuous
  · intro a
    rw [hj,E.eval,X.eval]

lemma pair_comm {k : ℕ} {a b : Loc M r k} (ha : AdjointForm B a) (hb : AdjointForm B b)
    (g : RiemannianMetric M) (P : ChartPartition M) : pair g G P a b = pair g G P b a := by
  unfold pair
  apply congrArg (Gauge.integral g P)
  funext x
  have ht : (gram g x (basis x))⁻¹ᵀ = (gram g x (basis x))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact g.symm x _ _
  unfold formPair
  dsimp only
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun l _ =>
    congrArg (fun H : Matrix (Fin M.dim) (Fin M.dim) ℝ => H (i l) (j l)) ht)
    (G.symm _ ((ha.1 x).2 x (B.covers x) _) _ ((hb.1 x).2 x (B.covers x) _))

variable {U : Submodule ℝ (Loc M r 0)} {W : Submodule ℝ (Loc M r 2)}
  {D : U →ₗ[ℝ] V} {T : V →ₗ[ℝ] W} {S : V →ₗ[ℝ] U} {Q : W →ₗ[ℝ] V}
  {X : Completion g P G V (wOne g A P p G)}
  {F : Completion g P G U (lp g P p G)} {Y : Completion g P G W (lp g P p G)}
  {s : X.space.E →L[ℝ] F.space.E} {t : X.space.E →L[ℝ] Y.space.E}

theorem weakTests (op : Operators B g o dim A D T S Q)
    (he : ∀ b, s (X.inc b) = F.inc (S b) ∧ t (X.inc b) = Y.inc (T b))
    (b : X.space.E) :
    (∀ u, X.test (D u) b = F.test u (s b)) ∧ (∀ z, X.test (Q z) b = Y.test z (t b)) := by
  obtain ⟨hu,hv,_,_,_,adj,_⟩ := op
  constructor
  · intro u
    refine X.dense.induction_on b ?_ ?_
    · exact isClosed_eq (X.test _).continuous ((F.test u).continuous.comp s.continuous)
    · intro a
      rw [(he a).1,X.eval,F.eval]
      exact (pair_comm ((hv _).mp a.property).1 ((hv _).mp (D u).property).1 g P).trans
        (((adj P).1 u a).trans (pair_comm ((hu _).mp u.property).1
          ((hu _).mp (S a).property).1 g P))
  · intro z
    refine X.dense.induction_on b ?_ ?_
    · exact isClosed_eq (X.test _).continuous ((Y.test z).continuous.comp t.continuous)
    · intro a
      rw [(he a).2,X.eval,Y.eval]
      exact ((adj P).2 a z).symm

/-- A single gain of integrability, with the harmonic term retained.
The remaining nonlinear input is a representative for the projected square
in the higher Lebesgue space, tested against smooth self-dual forms. -/
theorem regularStep (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (op : Operators B g o dim A D T S Q)
    (he : ∀ b, s (X.inc b) = F.inc (S b) ∧ t (X.inc b) = Y.inc (T b))
    (hp : 2 < p) (reg : Regular g A P (gain p) (G := G) D Q)
    (N : X.space.E →L[ℝ] X.space.E →L[ℝ] Y.space.E)
    (sq : ∀ Z : Completion g P G W (lp g P (gain p) G),
      ∃ R : X.space.E →L[ℝ] X.space.E →L[ℝ] Z.space.E,
        ∀ v : V, ∀ w, Z.test w (R (X.inc v) (X.inc v)) =
          Y.test w (N (X.inc v) (X.inc v))) :
    ∃ (X' : Completion g P G V (wOne g A P (gain p) G))
      (Z : Completion g P G W (lp g P (gain p) G))
      (R : X.space.E →L[ℝ] X.space.E →L[ℝ] Z.space.E) (C : ℝ), 0 < C ∧
      ∀ (b : X.space.E) (k : LinearMap.ker Q), s b = 0 →
        t b + N b b = Y.inc k.val →
        ∃ a : X'.space.E, (∀ v, X'.test v a = X.test v b) ∧
          ‖a‖ ≤ C * (‖b‖ + ‖Z.inc k.val - R b b‖) := by
  obtain ⟨E,F',Z,X',C,hC,hreg⟩ := reg
  have hg := hp.trans (gain_gt hp)
  obtain ⟨j,_,hj⟩ := embedCompletion hc asd op.2.1 hp (by linarith : 1 ≤ gain p)
    (by linarith) X E
  obtain ⟨R,hR⟩ := sq Z
  refine ⟨X',Z,R,C * (‖j‖ + 1),by positivity,?_⟩
  intro b k hs ht
  obtain ⟨hD,hQ⟩ := weakTests op he b
  have hr (w : W) : Z.test w (R b b) = Y.test w (N b b) := by
    refine X.dense.induction_on b ?_ (fun v => hR v w)
    exact isClosed_eq ((Z.test w).continuous.comp (R.continuous.clm_apply continuous_id))
      ((Y.test w).continuous.comp (N.continuous.clm_apply continuous_id))
  obtain ⟨a,ha,hn⟩ := hreg (j b) 0 (Z.inc k.val - R b b)
    (fun u => by rw [hj,hD,hs,map_zero,map_zero])
    (fun w => by rw [hj,hQ,eq_sub_of_add_eq ht,map_sub,map_sub,hr,Z.eval,Y.eval])
  refine ⟨a,fun v => (ha v).trans (hj b v),hn.trans ?_⟩
  rw [norm_zero,add_zero,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  nlinarith [j.le_opNorm b, norm_nonneg b,
    mul_nonneg (norm_nonneg j) (norm_nonneg (Z.inc k.val - R b b))]

section Forcing
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] {O : Set J}

/-- A smooth harmonic family in one completion gives smooth forcing
in every other completion, with exactly the same representatives. -/
theorem harmonicTransfer (K : Submodule ℝ W) [FiniteDimensional ℝ K]
    (Y : Completion g P G W (lp g P p G))
    (k : J → K.map Y.inc) (hk : ContDiffOn ℝ ∞ k O) :
    ∃ z : J → K, (∀ h, Y.inc (z h).val = (k h).val) ∧
      ∀ (q : ℝ) (Z : Completion g P G W (lp g P q G)),
        ContDiffOn ℝ ∞ (fun h => Z.inc (z h).val) O := by
  let e := Submodule.equivMapOfInjective Y.inc Y.inj K
  letI : FiniteDimensional ℝ (K.map Y.inc) := inferInstance
  refine ⟨fun h => e.symm (k h), fun h =>
    Submodule.map_equivMapOfInjective_symm_apply Y.inc Y.inj K (k h), ?_⟩
  intro q Z
  let L := (Z.inc.comp (K.subtype.comp e.symm.toLinearMap)).toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn hk

theorem harmonicSmooth (hw : PlusSections B g o dim W)
    (K : Submodule ℝ W) [FiniteDimensional ℝ K]
    (Y : Completion g P G W (lp g P p G))
    (k : J → K.map Y.inc) (hk : ContDiffOn ℝ ∞ k O)
    (z : J → K) (hz : ∀ h, Y.inc (z h).val = (k h).val)
    (i c : M) (j : Fin 2 → Fin M.dim) (l m : Fin r) :
    let e := extChartAt M.model c
    ContDiffOn ℝ ∞ (fun y : J × Model M =>
      (z y.1).val.val i (e.symm y.2) (fun t => chartFrame c (e.symm y.2) (j t)) l m)
      (O ×ˢ (e.target ∩ e.symm ⁻¹' B.patch i)) := by
  intro e
  let L : K ≃ₗ[ℝ] K.map Y.inc := Submodule.equivMapOfInjective Y.inc Y.inj K
  letI : FiniteDimensional ℝ (K.map Y.inc) := inferInstance
  let b := Module.finBasis ℝ (K.map Y.inc)
  let f (x : Model M) : K.map Y.inc →ₗ[ℝ] ℂ :=
    { toFun := fun w => (L.symm w).val.val i (e.symm x)
        (fun t => chartFrame c (e.symm x) (j t)) l m
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have hf (w : K.map Y.inc) :
      ContDiffOn ℝ ∞ (fun x => f x w) (e.target ∩ e.symm ⁻¹' B.patch i) := by
    have he : ContMDiffOn 𝓘(ℝ, Model M) M.model ∞ e.symm e.target :=
      contMDiffOn_extChartAt_symm c
    have hs := (((hw _).mp (L.symm w).val.property).1.1 i).1
      (B.patch i ∩ e.source) ((B.opened i).inter (isOpen_extChartAt_source c))
      Set.inter_subset_left (fun t => extend c (basis c (j t)))
      (fun _ => (Transport.Native.extend_smooth c _).mono Set.inter_subset_right) l m
    exact (hs.comp (he.mono Set.inter_subset_left)
      (fun x hx => ⟨hx.2,e.map_target hx.1⟩)).contDiffOn
  have hsum : ContDiffOn ℝ ∞ (fun y : J × Model M =>
      ∑ a, b.coord a (k y.1) • f y.2 (b a)) (O ×ˢ (e.target ∩ e.symm ⁻¹' B.patch i)) := by
    apply ContDiffOn.sum
    intro a _
    exact (((b.coord a).toContinuousLinearMap.contDiff.comp_contDiffOn hk).comp
      contDiffOn_fst (fun _ h => h.1)).smul
        ((hf _).comp contDiffOn_snd (fun _ h => h.2))
  apply hsum.congr
  intro y _
  have eq : L.symm (k y.1) = z y.1 := by
    apply Subtype.ext
    apply Y.inj
    exact (Submodule.map_equivMapOfInjective_symm_apply Y.inc Y.inj K _).trans (hz _).symm
  rw [← eq]
  change f y.2 (k y.1) = _
  simpa only [map_sum,map_smul,Module.Basis.coord_apply] using
    congrArg (f y.2) (b.sum_repr (k y.1)).symm

end Forcing

/-- Smooth dependence for the first-order estimate on the Coulomb slice.
Only uniqueness in the output completion is used beyond the estimate. -/
theorem liftSlice {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {O : Set J} (ho : IsOpen O)
    (D : U →ₗ[ℝ] V) (Q : W →ₗ[ℝ] V)
    (E : Completion g P G V (lp g P q G))
    (Z : Completion g P G W (lp g P q G))
    (X' : Completion g P G V (wOne g A P q G))
    (sep : ∀ a b, (∀ v, X'.test v a = X'.test v b) → a = b)
    (C : ℝ) (hC : 0 < C)
    (estimate : ∀ a z, (∀ u, E.test (D u) a = 0) →
      (∀ w, E.test (Q w) a = Z.test w z) →
      ∃ b, (∀ v, X'.test v b = E.test v a) ∧ ‖b‖ ≤ C * (‖a‖ + ‖z‖))
    {a : J → E.space.E} {z : J → Z.space.E}
    (ha : ContDiffOn ℝ ∞ a O) (hz : ContDiffOn ℝ ∞ z O)
    (hD : ∀ x ∈ O, ∀ u, E.test (D u) (a x) = 0)
    (hQ : ∀ x ∈ O, ∀ w, E.test (Q w) (a x) = Z.test w (z x)) :
    ∃ b : J → X'.space.E, ContDiffOn ℝ ∞ b O ∧ ∀ x ∈ O, ∀ v, X'.test v (b x) = E.test v (a x) := by
  let l := ContinuousLinearMap.fst ℝ E.space.E Z.space.E
  let r := ContinuousLinearMap.snd ℝ E.space.E Z.space.E
  let c : U ⊕ W → (E.space.E × Z.space.E) →L[ℝ] ℝ :=
    Sum.elim (fun u => (E.test (D u)).comp l)
      (fun w => (E.test (Q w)).comp l - (Z.test w).comp r)
  have ex (p : E.space.E × Z.space.E) (h : ∀ k, c k p = 0) :=
    estimate p.1 p.2 (fun u => h (.inl u)) (fun w => sub_eq_zero.mp (h (.inr w)))
  have t : TestLift c (fun v => (E.test v).comp l) X'.test (2*C) := by
    refine ⟨by positivity,fun p hp => (ex p hp).imp fun _ h => h.1,?_⟩
    intro p y hp hy
    obtain ⟨b,hb,hn⟩ := ex p hp
    rw [sep y b (fun v => (hy v).trans (hb v).symm)]
    exact hn.trans (by nlinarith [norm_fst_le p,norm_snd_le p])
  choose! b hb using fun x hx => estimate (a x) (z x) (hD x hx) (hQ x hx)
  refine ⟨b,t.smooth ho (ha.prodMk hz) ?_ (fun x hx => (hb x hx).1),fun x hx => (hb x hx).1⟩
  rintro x hx (u|w)
  · exact hD x hx u
  · exact sub_eq_zero.mpr (hQ x hx w)

/-- Parameter version of regularStep. The two additional inputs are
separation in the improved Sobolev completion and the quadratic estimate. -/
theorem smoothStep {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {O : Set J} (ho : IsOpen O) (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (op : Operators B g o dim A D T S Q)
    (he : ∀ b, s (X.inc b) = F.inc (S b) ∧ t (X.inc b) = Y.inc (T b))
    (hp : 2 < p) (reg : Regular g A P (gain p) (G := G) D Q)
    (sep : ∀ X' : Completion g P G V (wOne g A P (gain p) G),
      ∀ a b, (∀ v, X'.test v a = X'.test v b) → a = b)
    (N : X.space.E →L[ℝ] X.space.E →L[ℝ] Y.space.E)
    (sq : ∀ Z : Completion g P G W (lp g P (gain p) G),
      ∃ R : X.space.E →L[ℝ] X.space.E →L[ℝ] Z.space.E,
        ∀ v : V, ∀ w, Z.test w (R (X.inc v) (X.inc v)) =
          Y.test w (N (X.inc v) (X.inc v)))
    {b : J → X.space.E} {k : J → (LinearMap.ker Q).map Y.inc}
    (hb : ContDiffOn ℝ ∞ b O) (hk : ContDiffOn ℝ ∞ k O)
    (eq : ∀ h ∈ O, s (b h) = 0 ∧ t (b h) + N (b h) (b h) = (k h).val) :
    ∃ (X' : Completion g P G V (wOne g A P (gain p) G)) (a : J → X'.space.E),
      ContDiffOn ℝ ∞ a O ∧ ∀ h ∈ O, ∀ v, X'.test v (a h) = X.test v (b h) := by
  obtain ⟨E,F',Z,X',C,hC,hreg⟩ := reg
  have hg := hp.trans (gain_gt hp)
  obtain ⟨j,_,hj⟩ := embedCompletion hc asd op.2.1 hp (by linarith : 1 ≤ gain p)
    (by linarith) X E
  obtain ⟨R,hR⟩ := sq Z
  letI : FiniteDimensional ℝ (LinearMap.ker Q) := op.2.2.2.2.2.2.2.2
  obtain ⟨z,ez,hz⟩ := harmonicTransfer _ Y k hk
  have hr (w : W) (x : X.space.E) : Z.test w (R x x) = Y.test w (N x x) := by
    refine X.dense.induction_on x ?_ (fun v => hR v w)
    exact isClosed_eq ((Z.test w).continuous.comp (R.continuous.clm_apply continuous_id))
      ((Y.test w).continuous.comp (N.continuous.clm_apply continuous_id))
  have est (x : E.space.E) (y : Z.space.E) (hd : ∀ u, E.test (D u) x = 0)
      (hq : ∀ w, E.test (Q w) x = Z.test w y) :=
    hreg x 0 y (fun u => by rw [hd,map_zero]) hq
  have hs : ContDiffOn ℝ ∞ (fun h => Z.inc (z h).val - R (b h) (b h)) O :=
    (hz _ Z).sub ((R.contDiff.comp_contDiffOn hb).clm_apply hb)
  have hD (h) (hh : h ∈ O) (u) : E.test (D u) (j (b h)) = 0 := by
    rw [hj,(weakTests op he (b h)).1,(eq h hh).1,map_zero]
  have hQ (h) (hh : h ∈ O) (w) :
      E.test (Q w) (j (b h)) = Z.test w (Z.inc (z h).val - R (b h) (b h)) := by
    rw [hj,(weakTests op he (b h)).2,eq_sub_of_add_eq (eq h hh).2,
      ← ez h,map_sub,map_sub,hr,Z.eval,Y.eval]
  obtain ⟨a,ha,ea⟩ := liftSlice ho D Q E Z X' (sep X') C hC
    (fun x y hd hq => by simpa only [norm_zero,add_zero] using est x y hd hq)
    (j.contDiff.comp_contDiffOn hb) hs hD hQ
  exact ⟨X',a,ha,fun h hh v => (ea h hh v).trans (hj _ v)⟩

namespace ProductEstimate
open MeasureTheory Filter
-- Local adaptations of the split draft's polarization and Lie algebra bounds.
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open C601 Support.HodgeSquare
section
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {A : Loc M r 1} {x a : M} {o : Orientation M} {dim : M.dim = 4} {g : RiemannianMetric M}

lemma addPotential (h : PrincipalConnection B A) (b : forms B 1) :
    PrincipalConnection B (A + b.val) := by
  refine ⟨fun a => ⟨smooth_plus (h.1 a).1 (b.property.1.1 a).1,fun x hx v =>
    G.lie.add_mem ((h.1 a).2 x hx v) ((b.property.1.1 a).2 x hx _)⟩,?_⟩
  intro a c x hx v
  change part (A c) x v + b.val c x (fun _ => v) =
    (B.t a c x)ᴴ * (part (A a) x v + b.val a x (fun _ => v)) * B.t a c x +
      (B.t a c x)ᴴ * diff (B.t a c) x v
  rw [h.2 a c x hx,b.property.1.2 a c x hx,transform,mul_add,add_mul]
  abel

/-- Polarization via the dependence of the exterior covariant derivative
on its background connection preserves the Lie algebra automatically. -/
def mixed (h : PrincipalConnection B A) (b : forms B 1) :
    forms B 1 →ₗ[ℝ] forms B 2 := (2:ℝ)⁻¹ • (curl (addPotential h b) - curl h)

lemma mixed_symm (h : PrincipalConnection B A) (b c : forms B 1) :
    mixed h b c = mixed h c b := by
  apply sections_ext
  intro a x hx v
  change (2:ℝ)⁻¹ • ((curl (addPotential h b) c).val a x v - (curl h c).val a x v) =
    (2:ℝ)⁻¹ • ((curl (addPotential h c) b).val a x v - (curl h b).val a x v)
  congr 1
  have e (u : forms B 1) (X : TangentField M) :
      ev (A a + u.val a) X = ev (A a) X + ev (u.val a) X := rfl
  simp only [curl_eq _ _ _ _ hx,second_formula,e,Pi.add_apply]
  noncomm_ring

def mixedBilinear (h : PrincipalConnection B A) :
    forms B 1 →ₗ[ℝ] forms B 1 →ₗ[ℝ] forms B 2 where
  toFun := mixed h
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    rw [LinearMap.add_apply,mixed_symm h (a+b),map_add,mixed_symm h c a,mixed_symm h c b]
  map_smul' := by
    intro t a
    apply LinearMap.ext
    intro b
    rw [LinearMap.smul_apply,mixed_symm h (t • a),map_smul,mixed_symm h b a,RingHom.id_apply]

lemma mixed_diag (h : PrincipalConnection B A) (b : forms B 1) (hx : x ∈ B.patch a)
    (v : Fin 2 → Tangent M x) :
    (mixed h b b).val a x v = wedge (b.val a) (b.val a) x v := by
  change (2:ℝ)⁻¹ • ((curl (addPotential h b) b).val a x v - (curl h b).val a x v) = _
  rw [curl_eq _ _ _ _ hx,curl_eq _ _ _ _ hx,second_formula,second_formula]
  apply (inv_smul_eq_iff₀ (by norm_num : (2:ℝ) ≠ 0)).mpr
  have e (X : TangentField M) :
      ev (A a + b.val a) X = ev (A a) X + ev (b.val a) X := rfl
  rw [two_smul,wedge,perms2]
  simp only [e,Pi.add_apply,alt1]
  simp [ev]
  noncomm_ring

def quadraticPlus (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (h : PrincipalConnection B A) :
    forms B 1 →ₗ[ℝ] forms B 1 →ₗ[ℝ] plusForms B g o dim :=
  let p := plusMap B g o dim (star_smooth_of_frames g o dim (Support.HodgeAdjoint.localFrameON g)
    (Support.HodgeAdjoint.signSmooth o))
  { toFun b := p.comp (mixed h b)
    map_add' := by
      intro b c
      have e : mixed h (b+c) = mixed h b + mixed h c := map_add (mixedBilinear h) b c
      rw [e,LinearMap.comp_add]
    map_smul' := by
      intro t b
      have e : mixed h (t • b) = t • mixed h b := map_smul (mixedBilinear h) t b
      rw [e,LinearMap.comp_smul,RingHom.id_apply] }

lemma quadraticPlus_formula (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (h : PrincipalConnection B A) (b : forms B 1) (hx : x ∈ B.patch a) :
    ∃ f m, Split g o dim x f ((quadraticPlus g o dim h b b).val a x) m ∧
      ∀ v, f v = wedge (b.val a) (b.val a) x v :=
  ⟨(mixed h b b).val a x,_,⟨_,star_spec g o dim _,rfl,rfl⟩,mixed_diag h b hx⟩

lemma projected_unique (a b : plusForms B g o dim)
    (h : ∀ i x, x ∈ B.patch i → ∃ f f' m m', Split g o dim x f (a.val i x) m ∧
      Split g o dim x f' (b.val i x) m' ∧ ∀ v, f v = f' v) : a = b := by
  let a' : forms B 2 := ⟨a.val,a.property.1⟩
  let b' : forms B 2 := ⟨b.val,b.property.1⟩
  suffices a' = b' from Subtype.ext (congrArg (fun u : forms B 2 => u.val) this)
  apply sections_ext
  intro i x hx v
  obtain ⟨f,f',_,_,⟨s,hs,ea,_⟩,⟨t,ht,eb,_⟩,e⟩ := h i x hx
  have ef : f = f' := AlternatingMap.ext e
  subst f'
  rw [uniqueStar o _ f hs ht] at ea
  exact congrArg (fun d : FormAt x (Mat r) 2 => d v) (ea.trans eb.symm)

lemma mixed_eval (h : PrincipalConnection B A) (b c : forms B 1)
    (x : M) (u v : Tangent M x) :
    (mixed h b c).val x x ![u,v] =
    (2:ℝ)⁻¹ • ((L (b.val x) x u * L (c.val x) x v - L (c.val x) x v * L (b.val x) x u) -
        (L (b.val x) x v * L (c.val x) x u - L (c.val x) x u * L (b.val x) x v)) := by
  change (2:ℝ)⁻¹ • ((curl (addPotential h b) c).val x x ![u,v] -
    (curl h c).val x x ![u,v]) = _
  rw [curl_eq _ _ _ _ (B.covers x),curl_eq _ _ _ _ (B.covers x),second_formula,second_formula]
  congr 1
  have e (X : TangentField M) :
      ev (A x + b.val x) X = ev (A x) X + ev (b.val x) X := rfl
  simp only [e,Pi.add_apply]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,lev,ext_self]
  noncomm_ring

lemma project_contracts (h : PrincipalConnection B A) (b c : forms B 1) (x : M) :
    diagPair g G x (quadraticPlus g o dim h b c) (quadraticPlus g o dim h b c) ≤
      twoPair g G ((mixed h b c).val x x) ((mixed h b c).val x x) := by
  let u := mixed h b c
  let z := quadraticPlus g o dim h b c
  let w : forms B 2 := ⟨z.val,z.property.1⟩
  have he : twoPair g G (w.val x x) (w.val x x) = twoPair g G (u.val x x) (w.val x x) :=
    project_pair G (star_pair (dim := dim) G (star_spec g o dim (u.val x x))
      (show SD g o dim (w.val x x) from z.property.2 x x (B.covers x)))
  have hn := (two_square g (u-w) x).1
  rw [diagPair,pair2_eq]
  change twoPair g G (w.val x x) (w.val x x) ≤ twoPair g G (u.val x x) (u.val x x)
  obtain ⟨e,hE⟩ := existsON g x
  have sym (i j) : G.inner (w.val x x ![e i,e j]) (u.val x x ![e i,e j]) =
      G.inner (u.val x x ![e i,e j]) (w.val x x ![e i,e j]) :=
    G.symm _ ((w.property.1.1 x).2 x (B.covers x) _) _ ((u.property.1.1 x).2 x (B.covers x) _)
  simp only [twoPair_on G hE,Submodule.coe_sub,Pi.sub_apply,sub_apply,map_sub,
    LinearMap.sub_apply,sym,Finset.sum_sub_distrib] at hn he ⊢
  linarith
end
section
variable {V X Y : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y]

theorem extendProduct (e : V →ₗ[ℝ] X) (he : DenseRange e)
    (f : V →ₗ[ℝ] V →ₗ[ℝ] Y) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ a b, ‖f a b‖ ≤ C * ‖e a‖ * ‖e b‖) :
    ∃ N : X →L[ℝ] X →L[ℝ] Y, ∀ a b, N (e a) (e b) = f a b := by
  let g (a : V) := (f a).extendOfNorm e
  have eq (a b : V) : g a (e b) = f a b :=
    LinearMap.extendOfNorm_eq he ⟨_,h a⟩ b
  let G : V →ₗ[ℝ] X →L[ℝ] Y := {
    toFun := g
    map_add' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro x
      refine he.induction ?_ (isClosed_eq (g (a+b)).continuous (g a + g b).continuous) x
      rintro _ ⟨z,rfl⟩
      simp only [add_apply,eq,map_add,LinearMap.add_apply]
    map_smul' := by
      intro c a
      apply ContinuousLinearMap.ext
      intro x
      refine he.induction ?_ (isClosed_eq (g (c • a)).continuous (c • g a).continuous) x
      rintro _ ⟨z,rfl⟩
      simp only [smul_apply,RingHom.id_apply,eq,map_smul,LinearMap.smul_apply] }
  have bd (a : V) : ‖G a‖ ≤ C * ‖e a‖ :=
    LinearMap.opNorm_extendOfNorm_le (f := f a) he (by positivity) (h a)
  refine ⟨G.extendOfNorm e, fun a b => ?_⟩
  rw [LinearMap.extendOfNorm_eq he ⟨C,bd⟩ a]
  exact eq a b
end

section
variable {r : ℕ} (G : StructureGroup r)

@[instance_reducible] def lieCore : InnerProductSpace.Core ℝ G.lie where
  inner a b := G.inner a.val b.val
  conj_inner_symm a b := G.symm _ b.property _ a.property
  re_inner_nonneg a := by
    change 0 ≤ G.inner a.val a.val
    by_cases e : a.val = 0
    · simp [e]
    exact (G.positive _ a.property e).le
  add_left a b c := by simp [map_add]
  smul_left a b t := by simp
  definite a h := by
    apply Subtype.ext
    by_contra hn
    exact (G.positive _ a.property hn).ne' h

omit G in
lemma finiteProductBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, ‖f a b‖ ≤ C * ‖a‖ * ‖b‖ := by
  let F : E →L[ℝ] E →L[ℝ] E :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp f).toContinuousLinearMap
  exact ⟨‖F‖,F.opNorm_nonneg,F.le_opNorm₂⟩

lemma bracketBound (closed : ∀ {a b : Mat r}, a ∈ G.lie → b ∈ G.lie → a*b-b*a ∈ G.lie) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ G.lie, ∀ b ∈ G.lie,
      Real.sqrt (G.inner (a*b-b*a) (a*b-b*a)) ≤
        C * Real.sqrt (G.inner a a) * Real.sqrt (G.inner b b) := by
  let f : G.lie →ₗ[ℝ] G.lie →ₗ[ℝ] G.lie :=
    LinearMap.mk₂ ℝ (fun a b => ⟨a.val*b.val-b.val*a.val,closed a.property b.property⟩)
      (by intros; apply Subtype.ext; simp [add_mul,mul_add]; abel)
      (by intros; apply Subtype.ext; simp [smul_sub])
      (by intros; apply Subtype.ext; simp [add_mul,mul_add]; abel)
      (by intros; apply Subtype.ext; simp [smul_sub])
  let := lieCore G
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := G.lie)
  let := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ) (F := G.lie)
  obtain ⟨C,hC,h⟩ := finiteProductBound f
  exact ⟨C,hC,fun a ha b hb => h ⟨a,ha⟩ ⟨b,hb⟩⟩

lemma lie_sub_bound {a b : Mat r} (ha : a ∈ G.lie) (hb : b ∈ G.lie) :
    G.inner (a-b) (a-b) ≤ 2 * (G.inner a a + G.inner b b) := by
  have h := (lieCore G).re_inner_nonneg ⟨a+b,G.lie.add_mem ha hb⟩
  change 0 ≤ G.inner (a+b) (a+b) at h
  simp only [map_add,LinearMap.add_apply] at h
  simp only [map_sub,LinearMap.sub_apply]
  linarith
end

lemma lp_product_bound {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {p K : ℝ} (hp : 0 < p) (hk : 0 ≤ K) {f g h : Z → ℝ}
    (hf : MemLp f (ENNReal.ofReal (2*p)) μ) (hg : MemLp g (ENNReal.ofReal (2*p)) μ)
    (bound : ∀ x, ‖h x‖ ≤ K * f x * g x) :
    lpNorm h (ENNReal.ofReal p) μ ≤
      K * lpNorm f (ENNReal.ofReal (2*p)) μ * lpNorm g (ENNReal.ofReal (2*p)) μ := by
  let q := ENNReal.ofReal (2*p)
  let t := ENNReal.ofReal p
  have : ENNReal.HolderTriple q q t := by
    constructor
    unfold q t
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    norm_num
  have hfg : MemLp (f*g) t μ := hf.mul hg
  have e : eLpNorm (f*g) t μ ≤ eLpNorm f q μ * eLpNorm g q μ := by
    have eq := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := q) (q := q) (r := t)
      (fun a b : ℝ => a*b) 1 (by unfold Function.uncurry; fun_prop)
      hf.aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp [norm_mul])
    simpa [Pi.mul_def] using eq
  have e' : lpNorm (f*g) t μ ≤ lpNorm f q μ * lpNorm g q μ := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) e
  refine (lpNorm_mono_real (hfg.const_smul K) (fun x => ?_)).trans ?_
  · simpa only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc] using bound x
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hk,mul_assoc K]
    exact mul_le_mul_of_nonneg_left e' hk

section
variable {r : ℕ} {G : StructureGroup r} {ι : Type} [Fintype ι]
  (nonneg : ∀ {a : Mat r}, a ∈ G.lie → 0 ≤ G.inner a a)
include nonneg

omit nonneg in
lemma alternating_bound (a : ι → ι → Mat r) (ha : ∀ i j, a i j ∈ G.lie) :
    (2 : ℝ)⁻¹ * ∑ i, ∑ j, G.inner (a i j - a j i) (a i j - a j i) ≤
      2 * ∑ i, ∑ j, G.inner (a i j) (a i j) := by
  have aux := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => lie_sub_bound G (ha i j) (ha j i)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at aux
  have e : (∑ i, ∑ j, G.inner (a j i) (a j i)) =
      ∑ i, ∑ j, G.inner (a i j) (a i j) := Finset.sum_comm
  rw [e] at aux
  linarith

lemma commutator_tensor_bound (a b : ι → Mat r) (ha : ∀ i, a i ∈ G.lie)
    (hb : ∀ i, b i ∈ G.lie)
    (closed : ∀ {u v : Mat r}, u ∈ G.lie → v ∈ G.lie → u*v-v*u ∈ G.lie)
    (C : ℝ) (bd : ∀ u ∈ G.lie, ∀ v ∈ G.lie, Real.sqrt (G.inner (u*v-v*u) (u*v-v*u)) ≤
      C * Real.sqrt (G.inner u u) * Real.sqrt (G.inner v v)) :
    let d := fun i j => a i * b j - b j * a i
    let m := fun i j => (2:ℝ)⁻¹ • (d i j - d j i)
    (2:ℝ)⁻¹ * ∑ i, ∑ j, G.inner (m i j) (m i j) ≤
      C ^ 2 * (∑ i, G.inner (a i) (a i)) * (∑ j, G.inner (b j) (b j)) := by
  intro d m
  have hd (i j : ι) : d i j ∈ G.lie := closed (ha i) (hb j)
  have e (i j : ι) : G.inner (d i j) (d i j) ≤
      C ^ 2 * G.inner (a i) (a i) * G.inner (b j) (b j) := by
    have h : Real.sqrt (G.inner (d i j) (d i j)) ≤
        C * Real.sqrt (G.inner (a i) (a i)) * Real.sqrt (G.inner (b j) (b j)) :=
      bd _ (ha i) _ (hb j)
    have h' := (Real.sqrt_le_iff.mp h).2
    rwa [mul_pow,mul_pow,Real.sq_sqrt (nonneg (ha i)),Real.sq_sqrt (nonneg (hb j))] at h'
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => e i j
  simp only [← Finset.mul_sum,← Finset.sum_mul] at h
  have p := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) fun j _ => nonneg (hd i j)
  simp only [m,map_smul,LinearMap.smul_apply,smul_eq_mul,← Finset.mul_sum]
  linarith [alternating_bound d hd]
end

local instance manifoldMeas (M : Manifold) : MeasurableSpace M := borel M
local instance manifoldBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

def plusLength (g : RiemannianMetric M) (z : plusForms B g o dim) (x : M) :=
  Real.sqrt (diagPair g G x z z)

lemma pointwiseBound (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (h : PrincipalConnection B A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : forms B 1) (x : M),
      ‖plusLength g (quadraticPlus g o dim h a b) x‖ ≤
        C * Obstruction.Localization.length g a x * Obstruction.Localization.length g b x := by
  obtain ⟨C,hC,hb⟩ := bracketBound G (fun hu hv => bracket_mem hu hv)
  refine ⟨C,hC,?_⟩
  intro a b x
  unfold plusLength Obstruction.Localization.length
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (show 0 ≤ diagPair g G x a a from (one_square g a x).1),
    Real.sq_sqrt (show 0 ≤ diagPair g G x b b from (one_square g b x).1)]
  refine (project_contracts h a b x).trans ?_
  obtain ⟨e,he⟩ := existsON g x
  rw [twoPair_on G he,diagPair,diagPair,LocalTensor.value_local a (B.covers x) he,
    LocalTensor.value_local b (B.covers x) he]
  simp only [mixed_eval]
  exact commutator_tensor_bound (G := G) (fun ha => inner_nonneg ha)
    (fun i => L (a.val x) x (e i)) (fun i => L (b.val x) x (e i))
    (fun i => (a.property.1.1 x).2 x (B.covers x) _)
    (fun i => (b.property.1.1 x).2 x (B.covers x) _)
    (fun hu hv => bracket_mem hu hv) C hb

lemma normForm {k : ℕ} {R : Submodule ℝ (Loc M r k)} (v : Volume g)
    (P : ChartPartition M) (hq : 0 < q) (u : R)
    (ct : Continuous (fun x => diagPair g G x u u)) (nn : ∀ x, 0 ≤ diagPair g G x u u) :
    lp g P q G u.val =
      lpNorm (fun x => Real.sqrt (diagPair g G x u u)) (ENNReal.ofReal q) v.μ := by
  let t : ℝ≥0 := ⟨q,hq.le⟩
  have ht : 0 < t := hq
  rw [show ENNReal.ofReal q = (t : ℝ≥0∞) from by
    change ENNReal.ofReal (t:ℝ) = _
    rw [ENNReal.ofReal_coe_nnreal]]
  exact v.square P ht _ ct nn

theorem productBound (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (P : ChartPartition M) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : forms B 1,
      lp g P q G (quadraticPlus g o dim asd.1 a b).val ≤
        C * lp g P (2*q) G a.val * lp g P (2*q) G b.val := by
  letI := hc.1
  obtain ⟨v⟩ := volumeExists hc g
  obtain ⟨m⟩ := bundleModels hc B g o dim _ _ _ (sections_forms B 0)
    (sections_forms B 1) (sections_plus B g o dim)
  obtain ⟨C,hC,hb⟩ := pointwiseBound g o dim asd.1
  refine ⟨C,hC,fun a b => ?_⟩
  let z := quadraticPlus g o dim asd.1 a b
  have nn (x) : 0 ≤ diagPair g G x z z := by
    rw [diagPair,pair2_eq]
    exact (two_square g (P := B) ⟨z.val,z.property.1⟩ x).1
  have hq' : 0 < 2*q := by positivity
  rw [normForm v P hq z (m.continuousW z z) nn,
    normForm v P hq' a (m.continuousV a a) (fun x => (one_square g a x).1),
    normForm v P hq' b (m.continuousV b b) (fun x => (one_square g b x).1)]
  exact lp_product_bound hq hC
    ((lengthContinuous hc o dim a).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((lengthContinuous hc o dim b).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hb a b)

/-- Bounded polarization for any target up through the improved exponent. -/
theorem liftProduct (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (hp : 2 < p) (hq : 2 < q) (hle : q ≤ gain p)
    (X : Completion g P G (forms B 1) (wOne g A P p G))
    (Z : Completion g P G (plusForms B g o dim) (lp g P q G)) :
    ∃ R : X.space.E →L[ℝ] X.space.E →L[ℝ] Z.space.E,
      ∀ a b, R (X.inc a) (X.inc b) = Z.inc (quadraticPlus g o dim asd.1 a b) := by
  obtain ⟨K,hK,h⟩ := productBound hc asd P (by linarith : 0 < q)
  obtain ⟨C,hC,e⟩ := improvedLp hc asd (sections_forms B 1) P hp
    (by linarith : 1 ≤ 2*q) (by linarith)
  let F := quadraticPlus g o dim asd.1
  let f : forms B 1 →ₗ[ℝ] forms B 1 →ₗ[ℝ] Z.space.E := {
    toFun a := Z.inc.comp (F a)
    map_add' := by intros; rw [map_add,LinearMap.comp_add]
    map_smul' := by intros; rw [map_smul,LinearMap.comp_smul,RingHom.id_apply] }
  apply extendProduct X.inc X.dense f (K*C*C) (by positivity)
  intro a b
  change ‖Z.inc (F a b)‖ ≤ _
  rw [Z.norm]
  have ev (a : forms B 1) : lp g P (2*q) G a.val ≤ C * ‖X.inc a‖ := by
    rw [X.norm]; exact e a
  have nn (a : forms B 1) : 0 ≤ lp g P (2*q) G a.val := by
    obtain ⟨v⟩ := volumeExists hc g
    obtain ⟨m⟩ := bundleModels hc B g o dim _ _ _ (sections_forms B 0)
      (sections_forms B 1) (sections_plus B g o dim)
    rw [normForm v P (by linarith : 0 < 2*q) a (m.continuousV a a) (fun x => (one_square g a x).1)]
    exact lpNorm_nonneg
  refine (h a b).trans ?_
  calc
    _ ≤ K * (C * ‖X.inc a‖) * (C * ‖X.inc b‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ev a) hK) (ev b) (nn b) (by positivity)
    _ = _ := by ring

lemma finiteCompare {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {p q : ℝ≥0} (hp : 0 < p) (h : p ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Z → ℝ, MemLp f q μ → lpNorm f p μ ≤ C * lpNorm f q μ := by
  let r := 1 / (p : ℝ≥0∞).toReal - 1 / (q : ℝ≥0∞).toReal
  have hr : 0 ≤ r := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by simpa using hp : 0 < (p : ℝ≥0∞).toReal)
    (ENNReal.toReal_mono ENNReal.coe_ne_top (by exact_mod_cast h)))
  refine ⟨(μ Set.univ ^ r).toReal, ENNReal.toReal_nonneg,fun f hf => ?_⟩
  rw [mul_comm,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne_top
    (ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top _ _)))
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by exact_mod_cast h) hf.aestronglyMeasurable)

theorem weaken (hc : Closed M) (asd : AntiSelfDual B g o dim A) (hv : Sections B V)
    (hp : 2 < p) (h : p ≤ q)
    (X : Completion g P G V (wOne g A P p G)) (R : Completion g P G V (wOne g A P q G)) :
    ∃ j : R.space.E →L[ℝ] X.space.E, (∀ b, j (R.inc b) = X.inc b) ∧
      ∀ b v, X.test v (j b) = R.test v b := by
  have e : V = forms B 1 :=
    SetLike.ext fun u => (hv u).trans (sections_forms B 1 u).symm
  subst V
  letI := hc.1
  obtain ⟨v⟩ := volumeExists hc g
  let s : ℝ≥0 := ⟨p,by linarith⟩
  let t : ℝ≥0 := ⟨q,by linarith⟩
  have hs : 0 < s := show (0:ℝ) < p from by linarith
  have ht : 0 < t := show (0:ℝ) < q from by linarith
  obtain ⟨C,_,bound⟩ := finiteCompare v.μ hs (show s ≤ t from h)
  have est (b : forms B 1) : ‖X.inc b‖ ≤ C * ‖R.inc b‖ := by
    rw [X.norm,R.norm]
    change wOne g A P s G b.val ≤ C * wOne g A P t G b.val
    rw [v.wOne_eq hc asd P hs,v.wOne_eq hc asd P ht,mul_add]
    exact add_le_add (bound _ ((lengthContinuous hc o dim b).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))) (bound _ ((LocalTensor.derivativePair_cont g
        asd.1 b b).sqrt.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
  let j := X.inc.extendOfNorm R.inc
  have hj (b) : j (R.inc b) = X.inc b := LinearMap.extendOfNorm_eq R.dense ⟨C,est⟩ b
  refine ⟨j,hj,fun b u => R.dense.induction_on b ?_ ?_⟩
  · exact isClosed_eq ((X.test u).continuous.comp j.continuous) (R.test u).continuous
  · intro a
    rw [hj,X.eval,R.eval]

end ProductEstimate

/-- The diagonal smooth-section identity suffices even when the given
bilinear extension has an arbitrary antisymmetric part. -/
theorem quadraticLift {p₀ : ℝ} (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (hv : Sections B V) (hw : PlusSections B g o dim W)
    (hp : 2 < p) (hq : 2 < q) (hle : q ≤ gain p)
    (X : Completion g P G V (wOne g A P p G))
    (Y : Completion g P G W (lp g P p₀ G))
    (N : X.space.E →L[ℝ] X.space.E →L[ℝ] Y.space.E)
    (diag : ∀ b, ∃ z, N (X.inc b) (X.inc b) = Y.inc z ∧
      ∀ i x, x ∈ B.patch i → ∃ f m, Split g o dim x f (z.val i x) m ∧
        ∀ v, f v = wedge (b.val i) (b.val i) x v)
    (Z : Completion g P G W (lp g P q G)) :
    ∃ R : X.space.E →L[ℝ] X.space.E →L[ℝ] Z.space.E,
      ∀ b, ∃ z, R (X.inc b) (X.inc b) = Z.inc z ∧ N (X.inc b) (X.inc b) = Y.inc z := by
  have ev : V = forms B 1 :=
    SetLike.ext fun u => (hv u).trans (sections_forms B 1 u).symm
  have ew : W = plusForms B g o dim :=
    SetLike.ext fun u => (hw u).trans (sections_plus B g o dim u).symm
  subst V W
  obtain ⟨R,eR⟩ := ProductEstimate.liftProduct hc asd hp hq hle X Z
  refine ⟨R,fun b => ⟨_,eR b b,?_⟩⟩
  obtain ⟨z,ez,hz⟩ := diag b
  rw [ez]
  apply congrArg Y.inc
  apply ProductEstimate.projected_unique
  intro i x hx
  obtain ⟨f,m,s,e⟩ := hz i x hx
  obtain ⟨f',m',s',e'⟩ := ProductEstimate.quadraticPlus_formula g o dim asd.1 b hx
  exact ⟨f,f',m,m',s,s',fun v => (e v).trans (e' v).symm⟩

namespace Separation
open MeasureTheory Filter

/-- An element annihilating all tests has zero L² image. Compare each
approximant with every smooth section before passing to the limit. -/
lemma valueEstimate (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (hv : Sections B V) (hp : 2 < p) (X : Completion g P G V (wOne g A P p G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : X.space.E, (∀ b, X.test b a = 0) →
      ∀ u : V, lp g P 2 G u.val ≤ C * ‖X.inc u - a‖ := by
  obtain ⟨C,hC,h⟩ := improvedLp hc asd hv P hp (by norm_num : (1:ℝ) ≤ 2)
    (by unfold gain; linarith)
  have e : V = forms B 1 :=
    SetLike.ext fun u => (hv u).trans (sections_forms B 1 u).symm
  subst V
  have norm (u : forms B 1) : lp g P 2 G u.val = Real.sqrt (pair g G P u.val u.val) := by
    simp [lp,pair,Real.sqrt_eq_rpow]
  have nn (u : forms B 1) : 0 ≤ pair g G P u.val u.val :=
    LocalTensor.positiveIntegral g P _ fun x => (one_square g u x).1
  have sym (u v : forms B 1) : X.test v (X.inc u) = X.test u (X.inc v) := by
    rw [X.eval,X.eval]
    exact pair_comm u.property.1 v.property.1 g P
  refine ⟨C,hC,fun a ha u => ?_⟩
  have upper (y : X.space.E) :
      X.test u (X.inc u) - 2 * X.test u y ≤ (C * ‖X.inc u - y‖)^2 := by
    refine X.dense.induction_on y (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro v
    have hd := (Real.sqrt_le_iff.mp ((norm (u-v)).ge.trans (h (u-v)))).2
    rw [← X.eval, map_sub,map_sub,sym u (u-v),sym v (u-v),map_sub,
      map_sub,map_sub,sym u v] at hd
    have nv : 0 ≤ X.test v (X.inc v) := by rw [X.eval]; exact nn v
    rw [← map_sub,X.norm]
    linarith
  rw [norm]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  simpa only [ha,mul_zero,sub_zero,X.eval] using upper a

open P102.U4 GaugeSpaces LocalTensor
open scoped Matrix.Norms.Elementwise
local instance manifoldMeas (M : Manifold) : MeasurableSpace M := borel M
local instance manifoldBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma coefficientL2 (hc : Closed M) (o : Orientation M) (dim : M.dim = 4)
    (P : ChartPartition M) {a : M} (d : Patch B g a) (j : Entry M r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : forms B 1, lpNorm (d.component j b) 2 d.ν ≤
      C * lp g P 2 G b.val := by
  letI := hc.1
  letI : IsFiniteMeasure d.ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨v⟩ := volumeExists hc g
  obtain ⟨c,hc',h⟩ := lieComparison G
  have dom : Dominated (d.ν.map d.param) v.μ :=
    (d.volumeBounds v).1.trans ⟨1, by rw [one_smul]; exact Measure.restrict_le_self⟩
  obtain ⟨k,hk,hk'⟩ := dom.lp 2
  refine ⟨c*k,by positivity,fun b => ?_⟩
  let w := Obstruction.Localization.length g b
  have hw : Continuous w := lengthContinuous hc o dim b
  have mw : MemLp w 2 v.μ := hw.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mp : MemLp w 2 (d.ν.map d.param) :=
    hw.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mf : AEStronglyMeasurable (d.component j b) d.ν :=
    (d.coeffSmooth _ _ _ b).continuousOn.aestronglyMeasurable d.ball.domain.isOpen.measurableSet
  have bd : ∀ᵐ z ∂d.ν, ‖d.component j b z‖ ≤ (c • (w ∘ d.param)) z := by
    filter_upwards [ae_restrict_mem d.ball.domain.isOpen.measurableSet] with z hz
    exact (Matrix.norm_entry_le_entrywise_sup_norm (i := j.2.1) (j := j.2.2)
      (C601.L (b.val a) (d.param z) (d.frame (d.param z) j.1))).trans
        (d.valueEstimate hc' (fun u hu => (h u hu).1) b (d.inU hz) j.1)
  have le : lpNorm (d.component j b) 2 d.ν ≤ lpNorm (c • (w ∘ d.param)) 2 d.ν :=
    ENNReal.toReal_mono ((mp.comp_of_map d.paramMeasurable).const_smul c).ne
      (eLpNorm_mono_ae_real mf bd)
  have eq : lpNorm (w ∘ d.param) 2 d.ν = lpNorm w 2 (d.ν.map d.param) :=
    congrArg ENNReal.toReal (eLpNorm_map_measure mp.aestronglyMeasurable d.paramMeasurable).symm
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc'.le,eq] at le
  have ev := v.lp_eq hc o dim P (by norm_num : (0:ℝ≥0) < 2) b
  norm_num at ev hk'
  rw [ev,mul_assoc]
  exact le.trans (mul_le_mul_of_nonneg_left (hk' w mw) hc'.le)

/-- Localization to the closed weak derivative graph. A test-null element
vanishes in every local graph by injectivity of the underlying L² map. -/
theorem localJet (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (t : ℝ≥0) [Fact (1 ≤ (t : ℝ≥0∞))] (ht : 2 < t)
    (E : Completion g P G (forms B 1) (wOne g A P t G))
    {a : M} (d : Patch B g a) (j : Entry M r) :
    ∃ L : E.space.E →L[ℝ] P102.U4.Sobolev ℂ d.ball.domain 1 t,
      (∀ b, (sobolevUnderlying (L (E.inc b)) : GaugeSpaces.X → ℂ) =ᵐ[d.ν] d.component j b) ∧
      (∀ b : forms B 1, ‖L (E.inc b)‖ =
        ∑ α : SobolevIndex 4 1, (eLpNorm (multiPartial (d.component j b) α.val) t d.ν).toReal) ∧
      ∀ y, (∀ b, E.test b y = 0) → L y = 0 := by
  obtain ⟨v⟩ := volumeExists hc g
  have h1 : 1 ≤ t := le_trans (by norm_num) ht.le
  choose C _ h using d.jetLp v hc asd P t h1 j
  obtain ⟨u,hu⟩ := linearLift (p := t) (d.component j) (d.coeffSmooth _ _ _)
    (fun b α => (h α b).1)
  have bound (b) : ‖u b‖ ≤ (∑ α, C α) * ‖E.inc b‖ := by
    rw [(hu b).2,Finset.sum_mul,E.norm]
    exact Finset.sum_le_sum fun α _ => (h α b).2
  let L := u.extendOfNorm E.inc
  have e (b) : L (E.inc b) = u b := LinearMap.extendOfNorm_eq E.dense ⟨_,bound⟩ b
  refine ⟨L,fun b => by rw [e]; exact (hu b).1,fun b => by rw [e]; exact (hu b).2,?_⟩
  intro y hy
  let : Fact (1 ≤ ((2:ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨I,inj,rep,_⟩ := ballCompact d.ball h1 (by norm_num : (1:ℝ≥0) ≤ 2)
    (fun h4 => lt_trans (by rw [two_mul]; exact ht.trans_le le_self_add) (twiceRange ht h4))
  obtain ⟨K,hK,hk⟩ := coefficientL2 hc o dim P d j
  obtain ⟨B',_,hb⟩ := valueEstimate hc asd (sections_forms B 1)
    (by exact_mod_cast ht : 2 < (t:ℝ)) E
  have le (x : E.space.E) : ‖I (L x)‖ ≤ K * (B' * ‖x-y‖) := by
    refine E.dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro b
    rw [e,Lp.norm_def,eLpNorm_congr_ae ((rep (u b)).trans (hu b).1)]
    exact (hk b).trans (mul_le_mul_of_nonneg_left (hb y hy b) hK)
  apply inj
  rw [map_zero]
  exact norm_le_zero_iff.mp (by simpa only [sub_self,norm_zero,mul_zero] using le y)


open C601 Set
variable {a : M} (d : Patch B g a)

def input (i : Fin M.dim) (x : M) : GaugeSpaces.X :=
  d.L.symm (components a x (d.field i x))

set_option backward.isDefEq.respectTransparency false
lemma inputContinuous (i : Fin M.dim) : ContinuousOn (input d i) d.work := by
  apply d.L.symm.continuous.comp_continuousOn
  have h' : ContMDiffOn M.model 𝓘(ℝ, Model M) ∞
      (fun x => components a x (d.field i x)) d.work := by
    intro y hy
    have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model a) y :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hy.2)
    have hu : ContMDiffAt M.model M.model.tangent ∞ (fun t => (⟨t, d.field i t⟩ : TangentBundle M.model M)) y := (d.fieldSmooth i).contMDiffAt (d.workOpen.mem_nhds hy)
    have ht := he.contMDiffAt_tangentMap (X := (⟨y, d.field i y⟩ : TangentBundle M.model M))
      (m := ∞) (by simp)
    exact ((contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M) (n := ∞)).contMDiffAt.comp y
      (ht.comp y hu)).contMDiffWithinAt
  exact h'.continuousOn

lemma direction_input (i : Fin M.dim) (x : M) (hx : x ∈ d.work) :
    d.direction (input d i x) x = d.field i x := by
  unfold Patch.direction input
  rw [d.L.apply_symm_apply]
  apply (isInvertible_mfderiv_extChartAt hx.2).inverse_apply_eq.mpr
  unfold components
  erw [mfderiv_extChartAt_self]
  rfl

def jet (b : forms B 1) (z : GaugeSpaces.X) (k : Entry M r × SobolevIndex 4 1) :=
  multiPartial (d.component k.1 b) k.2.val z

def jetSize (b : forms B 1) (z : GaugeSpaces.X) := ∑ k, ‖jet d b z k‖

lemma jet_nn (b : forms B 1) (z : GaugeSpaces.X) : 0 ≤ jetSize d b z :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma jet_value (b : forms B 1) (z : GaugeSpaces.X) (i : Fin M.dim) :
    ‖ev (b.val a) (d.field i) (d.param z)‖ ≤ jetSize d b z := by
  apply (Matrix.norm_le_iff (jet_nn d b z)).mpr
  intro l m
  have h := Finset.single_le_sum (f := fun k => ‖jet d b z k‖)
    (fun k _ => norm_nonneg _) (Finset.mem_univ ((i,l,m),zeroSobolevIndex 4 1))
  simp only [jet,zeroSobolevIndex,multiPartial,Multiset.sort_zero,partialWord] at h
  exact h

lemma jet_partial (b : forms B 1) (z : GaugeSpaces.X) (j : Entry M r) (i : Fin 4) :
    ‖fderiv ℝ (d.component j b) z (coordinateVector 4 i)‖ ≤ jetSize d b z := by
  let α : SobolevIndex 4 1 := ⟨{i},by simp⟩
  have h := Finset.single_le_sum (f := fun k => ‖jet d b z k‖)
    (fun k _ => norm_nonneg _) (Finset.mem_univ (j,α))
  simp only [jet,α,multiPartial,Multiset.sort_singleton,partialWord] at h
  exact h

lemma dirBound (i : Fin M.dim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : forms B 1, ∀ z ∈ d.ball.domain, ∀ j,
      ‖dir (d.field i) (ev (b.val a) (d.field j)) (d.param z)‖ ≤ C * jetSize d b z := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let f (x : M) := ∑ l, ‖e.coord l (input d i x)‖
  have cf : ContinuousOn f d.work := continuousOn_finsetSum _ fun l _ =>
    ((e.coord l).toContinuousLinearMap.continuous.comp_continuousOn (inputContinuous d i)).norm
  obtain ⟨C,hC⟩ := d.baseCompact.exists_bound_of_continuousOn (cf.mono d.baseSub)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro b z hz j
  let x := d.param z
  have hx : x ∈ d.base := mem_image_of_mem d.param (Metric.ball_subset_closedBall hz)
  have hu := direction_input d i x (d.baseSub hx)
  apply (Matrix.norm_le_iff (mul_nonneg (le_max_right _ _) (jet_nn d b z))).mpr
  intro l m
  let k : Entry M r := (j,l,m)
  let T := fderiv ℝ (d.component k b) z
  have eq : dir (d.field i) (ev (b.val a) (d.field j)) x l m = T (input d i x) := by
    unfold T
    rw [d.coeffDerivative k b hz]
    change mfderiv M.model 𝓘(ℝ, ℂ) (fun y => ev (b.val a) (d.field j) y l m) x (d.field i x) =
      mfderiv M.model 𝓘(ℝ, ℂ) (fun y => ev (b.val a) (d.field j) y l m) x
        (d.direction (input d i x) x)
    rw [hu]
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Real.le_norm_self _).trans
    ((hC x hx).trans (le_max_left _ _))) (jet_nn d b z))
  have ev := congrArg T (e.sum_repr (input d i x))
  simp only [map_sum,map_smul] at ev
  rw [← ev]
  unfold f
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (jet_partial d b z k s) (norm_nonneg _)

lemma covBound (hA : PrincipalConnection B A) (i j : Fin M.dim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : forms B 1, ∀ z ∈ d.ball.domain,
      ‖covOne g (A a) (b.val a) (d.param z) (d.field j) (d.field i)‖ ≤ C * jetSize d b z := by
  obtain ⟨c,hc,dc⟩ := dirBound d i
  obtain ⟨l,hl,br⟩ := d.bracketEstimate hA (d.fieldSmooth i)
  obtain ⟨t,ht,fd⟩ := d.fieldBound
    (TensorCalculus.nabla_smooth g d.workOpen (d.fieldSmooth i) (d.fieldSmooth j))
  refine ⟨c+l+t,by positivity,?_⟩
  intro b z hz
  let x := d.param z
  have hx : x ∈ d.base := mem_image_of_mem d.param (Metric.ball_subset_closedBall hz)
  let u := ev (b.val a) (d.field j) x
  let w := ev (A a) (d.field i) x
  let v := L (b.val a) x (nabla g (d.field i) (d.field j) x)
  have eq : covOne g (A a) (b.val a) x (d.field j) (d.field i) =
      dir (d.field i) (ev (b.val a) (d.field j)) x + (w*u-u*w) - v := by
    rw [frameDerivative (g := g)]
    unfold w u v
    abel
  rw [eq,add_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (dc b z hz j) ((br x hx u).trans
      (mul_le_mul_of_nonneg_left (jet_value d b z j) hl))))
    (fd x hx (L (b.val a) x) _ (jet_nn d b z) (jet_value d b z)))

lemma speedBound (hA : PrincipalConnection B A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : forms B 1, ∀ z ∈ d.ball.domain,
      speed g A b (d.param z) ≤ C * jetSize d b z := by
  obtain ⟨c,hc,comp⟩ := lieComparison G
  choose R hR h using covBound d hA
  let K := ∑ i, ∑ j, R i j
  have hn : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hR _ _
  have he (i j) : R i j ≤ K :=
    (Finset.single_le_sum (fun j _ => hR i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hR i j) (Finset.mem_univ i))
  refine ⟨M.dim * (c*K),by positivity,?_⟩
  intro b z hz
  let x := d.param z
  have hx := d.baseSub (mem_image_of_mem d.param (Metric.ball_subset_closedBall hz))
  have vf (k) := vf_near d.workOpen hx (d.fieldSmooth k)
  let u (i j) := covOne g (A a) (b.val a) x (d.field j) (d.field i)
  have bound (i j) : G.inner (u i j) (u i j) ≤ (c*K*jetSize d b z)^2 := by
    have hm : u i j ∈ G.lie := cov_mem g hA b (d.sub hx.1) (d.field i) (vf j)
    refine (Real.sqrt_le_iff.mp ?_).2
    rw [mul_assoc]
    exact (comp _ hm).2.trans (mul_le_mul_of_nonneg_left
      ((h i j b z hz).trans (mul_le_mul_of_nonneg_right (he i j) (jet_nn d b z))) hc.le)
  unfold speed
  rw [derivative_local hA b (d.sub hx.1) d.field vf (d.onb x hx.1) (fun _ => rfl), mul_assoc]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg hc.le hn) (jet_nn d b z)),?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i j).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma lengthBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : forms B 1, ∀ z ∈ d.ball.domain,
    Obstruction.Localization.length g b (d.param z) ≤ C * jetSize d b z := by
  obtain ⟨c,hc,h⟩ := lieComparison G
  refine ⟨Real.sqrt M.dim * c,by positivity,?_⟩
  intro b z hz
  have hx := d.inU hz
  let x := d.param z
  let u (i) := L (b.val a) x (d.frame x i)
  have bound (i) : G.inner (u i) (u i) ≤ (c * jetSize d b z)^2 :=
    (Real.sqrt_le_iff.mp ((h (u i) ((b.property.1.1 a).2 x (d.sub hx) _)).2.trans
      (mul_le_mul_of_nonneg_left (jet_value d b z i) hc.le))).2
  unfold Obstruction.Localization.length
  rw [diagPair,value_local b (d.sub hx) (d.onb x hx),mul_assoc]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hc.le (jet_nn d b z)),?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i)

lemma localNorm (hc : Closed M) (asd : AntiSelfDual B g o dim A) (v : Volume g)
    (t : ℝ≥0) (ht : 1 ≤ t) (P : ChartPartition M)
    (f : forms B 1 → M → ℝ) (ct : ∀ b, Continuous (f b)) (nn : ∀ b x, 0 ≤ f b x)
    (bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ b, ∀ z ∈ d.ball.domain, f b (d.param z) ≤ C * jetSize d b z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b, lpNorm (f b) t (v.μ.restrict d.region) ≤
      K * ∑ j, ∑ α : SobolevIndex 4 1, (eLpNorm (multiPartial (d.component j b) α.val) t d.ν).toReal := by
  letI := hc.1
  letI : IsFiniteMeasure d.ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C,hC,h⟩ := bd
  obtain ⟨k,hk,le⟩ := (d.volumeBounds v).2.lp t
  refine ⟨k*C,by positivity,fun b => ?_⟩
  let F (j : Entry M r × SobolevIndex 4 1) := multiPartial (d.component j.1 b) j.2.val
  have mf (j) : MemLp (F j) t d.ν := by
    obtain ⟨_,_,H⟩ := d.jetLp v hc asd P t ht j.1 j.2
    exact (H b).1
  have mem : MemLp (f b) t (d.ν.map d.param) :=
    (ct b).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let G' := fun j => fun z => ‖F j z‖
  have ms : MemLp (∑ j, G' j) t d.ν := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := G') (fun j _ => (mf j).norm)
  have cmp : lpNorm (f b ∘ d.param) t d.ν ≤ lpNorm (C • ∑ j, G' j) t d.ν := by
    apply ENNReal.toReal_mono (ms.const_smul C).ne
    apply eLpNorm_mono_ae_real (mem.comp_of_map d.paramMeasurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem d.ball.domain.isOpen.measurableSet] with z hz
    rw [Function.comp_apply,Real.norm_of_nonneg (nn _ _),Pi.smul_apply,Finset.sum_apply]
    exact h b z hz
  have eq : lpNorm (f b) t (d.ν.map d.param) = lpNorm (f b ∘ d.param) t d.ν :=
    congrArg ENNReal.toReal (eLpNorm_map_measure mem.aestronglyMeasurable d.paramMeasurable)
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hC] at cmp
  refine (le _ mem).trans ?_
  rw [eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk
  refine cmp.trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine (lpNorm_sum_le (f := G') (fun j _ => (mf j).norm) (by exact_mod_cast ht)).trans ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (lpNorm_norm (mf (i,j)).aestronglyMeasurable _).le

def Vanishes (t : ℝ≥0) [Fact (1 ≤ (t : ℝ≥0∞))]
    (E : Completion g P G (forms B 1) (wOne g A P t G)) (y : E.space.E) : Prop :=
  (∀ b, E.test b y = 0) ∨ ∀ {a : M} (d : Patch B g a) (j : Entry M r)
    (L : E.space.E →L[ℝ] P102.U4.Sobolev ℂ d.ball.domain 1 t),
    (∀ b, (sobolevUnderlying (L (E.inc b)) : GaugeSpaces.X → ℂ) =ᵐ[d.ν] d.component j b) →
    L y = 0

lemma control (hc : Closed M) (asd : AntiSelfDual B g o dim A) (v : Volume g)
    (t : ℝ≥0) [Fact (1 ≤ (t : ℝ≥0∞))] (ht : 2 < t)
    (E : Completion g P G (forms B 1) (wOne g A P t G)) :
    ∃ f : E.space.E → ℝ, Continuous f ∧ (∀ y, Vanishes t E y → f y = 0) ∧
      ∀ b : forms B 1, lpNorm (Obstruction.Localization.length g b) t (v.μ.restrict d.region) +
        lpNorm (speed g A b) t (v.μ.restrict d.region) ≤ f (E.inc b) := by
  have h1 : 1 ≤ t := le_trans (by norm_num) ht.le
  obtain ⟨C,_,h⟩ := localNorm d hc asd v t h1 P (Obstruction.Localization.length g)
    (lengthContinuous hc o dim) (fun _ _ => Real.sqrt_nonneg _) (lengthBound d)
  obtain ⟨K,_,k⟩ := localNorm d hc asd v t h1 P (speed g A)
    (fun b => (derivativePair_cont g asd.1 b b).sqrt)
    (fun _ _ => Real.sqrt_nonneg _) (speedBound d asd.1)
  choose L rep hl hz using localJet hc asd t ht E d
  refine ⟨fun y => (C+K) * ∑ j, ‖L j y‖,?_,?_,?_⟩
  · exact continuous_const.mul (continuous_finsetSum _ fun j _ => (L j).continuous.norm)
  · intro y hy
    have hn (j) : L j y = 0 := hy.elim (hz j y) (fun h => h d j _ (rep j))
    simp [hn]
  · intro b
    simp_rw [fun j => hl j b,add_mul]
    exact add_le_add (h b) (k b)

lemma zero (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (t : ℝ≥0) [Fact (1 ≤ (t : ℝ≥0∞))] (ht : 2 < t)
    (E : Completion g P G (forms B 1) (wOne g A P t G))
    (y : E.space.E) (hy : Vanishes t E y) : y = 0 := by
  classical
  letI := hc.1
  obtain ⟨v⟩ := volumeExists hc g
  obtain ⟨d,s,cover⟩ := finiteCover hc dim B g
  let R (i : s) := (d i.val).region
  have meas (i) : MeasurableSet (R i) := (d i.val).regionOpen.measurableSet
  have cv (x : M) : ∃ i, x ∈ R i := by
    obtain ⟨i,hi,hx⟩ := cover x
    exact ⟨⟨i,hi⟩,hx⟩
  choose f hf hz hb using fun i : s => control (d i.val) hc asd v t ht E
  have bd (x : E.space.E) : ‖x‖ ≤ ∑ i, f i x := by
    refine E.dense.induction_on x
      (isClosed_le continuous_norm (continuous_finsetSum _ fun i _ => hf i)) ?_
    intro b
    rw [E.norm,v.wOne_eq hc asd P (by positivity : 0 < t)]
    have m : MemLp (Obstruction.Localization.length g b) t v.μ :=
      (lengthContinuous hc o dim b).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have n : MemLp (speed g A b) t v.μ :=
      (derivativePair_cont g asd.1 b b).sqrt.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine (add_le_add (coverLp Fact.out R meas cv m (fun _ => Real.sqrt_nonneg _))
      (coverLp Fact.out R meas cv n (fun _ => Real.sqrt_nonneg _))).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hb i b
  exact norm_le_zero_iff.mp (by simpa [fun i => hz i y hy] using bd y)

end Separation

theorem testsSeparate (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (hv : Sections B V) (p : ℝ) (hp : 2 < p)
    (E : Completion g P G V (wOne g A P p G))
    (u v : E.space.E) (h : ∀ b, E.test b u = E.test b v) : u = v := by
  have e : V = forms B 1 :=
    SetLike.ext fun b => (hv b).trans (sections_forms B 1 b).symm
  subst V
  let t : ℝ≥0 := ⟨p,by linarith⟩
  have ht : 2 < t := by exact_mod_cast (show (2:ℝ) < t.val from hp)
  have h1 : 1 ≤ t := le_trans (by norm_num) ht.le
  let : Fact (1 ≤ (t : ℝ≥0∞)) := ⟨by exact_mod_cast h1⟩
  exact sub_eq_zero.mp (Separation.zero hc asd t ht E (u-v) (.inl fun b => by rw [map_sub,h,sub_self]))

/-- Iterate in a fixed weak equation. Comparison to the original completion
identifies the nonlinear right hand side at each step. -/
theorem improveFamily {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {O : Set J} (ho : IsOpen O) (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (op : Operators B g o dim A D T S Q)
    (he : ∀ b, s (X.inc b) = F.inc (S b) ∧ t (X.inc b) = Y.inc (T b))
    (hp : 2 < p) (reg : ∀ q, 2 < q → Regular g A P q (G := G) D Q)
    (N : X.space.E →L[ℝ] X.space.E →L[ℝ] Y.space.E)
    (diag : ∀ b, ∃ z, N (X.inc b) (X.inc b) = Y.inc z ∧
      ∀ i x, x ∈ B.patch i → ∃ f m, Split g o dim x f (z.val i x) m ∧
        ∀ v, f v = wedge (b.val i) (b.val i) x v)
    {b : J → X.space.E} {k : J → (LinearMap.ker Q).map Y.inc}
    (hb : ContDiffOn ℝ ∞ b O) (hk : ContDiffOn ℝ ∞ k O)
    (eq : ∀ h ∈ O, s (b h) = 0 ∧ t (b h) + N (b h) (b h) = (k h).val) :
    ∃ q, 4 < q ∧ p ≤ q ∧ ∃ (R : Completion g P G V (wOne g A P q G)) (a : J → R.space.E),
      ContDiffOn ℝ ∞ a O ∧ ∀ h ∈ O, ∀ v, R.test v (a h) = X.test v (b h) := by
  have sep := testsSeparate (P := P) hc asd op.2.1
  letI : FiniteDimensional ℝ (LinearMap.ker Q) := op.2.2.2.2.2.2.2.2
  obtain ⟨z,ez,hz⟩ := harmonicTransfer _ Y k hk
  refine crossFour (fun q => p ≤ q ∧ ∃ (R : Completion g P G V (wOne g A P q G))
    (a : J → R.space.E), ContDiffOn ℝ ∞ a O ∧
    ∀ h ∈ O, ∀ v, R.test v (a h) = X.test v (b h)) ?_ hp ⟨le_rfl,X,b,hb,by intros; rfl⟩
  rintro q hq _ ⟨hpq,R,a,ha,ea⟩
  have hg := hq.trans (gain_gt hq)
  obtain ⟨E,F',Z,X',C,hC,hreg⟩ := reg _ hg
  obtain ⟨j,_,hj⟩ := embedCompletion hc asd op.2.1 hq (by linarith : 1 ≤ gain q)
    (by linarith) R E
  obtain ⟨i,ei,hi⟩ := ProductEstimate.weaken hc asd op.2.1 hp hpq X R
  have same (x) (hx : x ∈ O) : i (a x) = b x :=
    sep _ hp X _ _ fun v => (hi _ v).trans (ea x hx v)
  let M' := (N.comp i).flip.comp i
  have dia (v : V) : ∃ w, M' (R.inc v) (R.inc v) = Y.inc w ∧
      ∀ l x, x ∈ B.patch l → ∃ f m, Split g o dim x f (w.val l x) m ∧
        ∀ u, f u = wedge (v.val l) (v.val l) x u := by
    simpa only [M',ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ei] using diag v
  obtain ⟨L,hL⟩ := quadraticLift hc asd op.2.1 op.2.2.1 hq hg le_rfl R Y M' dia Z
  have hr (w : W) (y : R.space.E) : Z.test w (L y y) = Y.test w (N (i y) (i y)) := by
    refine R.dense.induction_on y ?_ ?_
    · exact isClosed_eq ((Z.test w).continuous.comp (L.continuous.clm_apply continuous_id))
        ((Y.test w).continuous.comp ((N.continuous.comp i.continuous).clm_apply i.continuous))
    · intro v
      obtain ⟨u,eu,ev⟩ := hL v
      change Z.test w (L (R.inc v) (R.inc v)) = Y.test w (M' (R.inc v) (R.inc v))
      rw [eu,ev,Z.eval,Y.eval]
  have hs : ContDiffOn ℝ ∞ (fun h => Z.inc (z h).val - L (a h) (a h)) O :=
    (hz _ Z).sub ((L.contDiff.comp_contDiffOn ha).clm_apply ha)
  have hD (h) (hh : h ∈ O) (u) : E.test (D u) (j (a h)) = 0 := by
    rw [hj,ea h hh,(weakTests op he (b h)).1,(eq h hh).1,map_zero]
  have hQ (h) (hh : h ∈ O) (w) :
      E.test (Q w) (j (a h)) = Z.test w (Z.inc (z h).val - L (a h) (a h)) := by
    rw [hj,ea h hh,(weakTests op he (b h)).2,eq_sub_of_add_eq (eq h hh).2,
      ← ez h,map_sub,map_sub,hr,same h hh,Z.eval,Y.eval]
  obtain ⟨u,hu,eu⟩ := liftSlice ho D Q E Z X' (sep _ hg X') C hC
    (fun x y hd hq' => by
      simpa only [norm_zero,add_zero] using hreg x 0 y (fun v => by rw [hd,map_zero]) hq')
    (j.contDiff.comp_contDiffOn ha) hs hD hQ
  exact ⟨hpq.trans (gain_gt hq).le,X',u,hu,fun h hh v =>
    (eu h hh v).trans ((hj _ v).trans (ea h hh v))⟩



/-- The remaining interior regularity assertion, isolated at q > dim M.
The two equations are tested on smooth sections. The exponent of the
original target completion Y is independent of q. -/
def Supercritical : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∀ (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
      (W : Submodule ℝ (Loc M r 2)) (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
      (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V), Operators B g o dim A D T S Q →
    ∀ (P : ChartPartition M), (∀ q : ℝ, 2 < q → Regular g A P q (G := G) D Q) →
    ∀ p q : ℝ, 2 < p → p < 4 → 4 < q →
    ∀ (R : Completion g P G V (wOne g A P q G)) (Y : Completion g P G W (lp g P p G))
      (N : R.space.E →L[ℝ] R.space.E →L[ℝ] Y.space.E),
    (∀ b, ∃ z, N (R.inc b) (R.inc b) = Y.inc z ∧
      ∀ i x, x ∈ B.patch i → ∃ f m, Split g o dim x f (z.val i x) m ∧
        ∀ v, f v = wedge (b.val i) (b.val i) x v) →
    ∀ (J : Type) [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
      (O : Set J) (b : J → R.space.E) (k : J → (LinearMap.ker Q).map Y.inc), IsOpen O →
      ContDiffOn ℝ ∞ b O → ContDiffOn ℝ ∞ k O →
      (∀ h ∈ O, (∀ u, R.test (D u) (b h) = 0) ∧
        ∀ w, R.test (Q w) (b h) + Y.test w (N (b h) (b h)) = Y.test w (k h).val) →
      ∃ a : J → V, (∀ h ∈ O, R.inc (a h) = b h) ∧
        ∀ i (c : M) (j : Fin M.dim) (l m : Fin r),
          let e := extChartAt M.model c
          ContDiffOn ℝ ∞ (fun y : J × Model M =>
            part ((a y.1).val i) (e.symm y.2) (chartFrame c (e.symm y.2) j) l m)
            (O ×ˢ (e.target ∩ e.symm ⁻¹' B.patch i))

theorem ofSupercritical (high : Supercritical) : Spec.familyBootstrap := by
  intro M hc r G B g o dim A asd U V W D T S Q op P reg p hp hp4 X Y F s t N he diag
  intro H K J I O b k ho hb hk eq
  obtain ⟨q,hq,hpq,R,a,ha,ea⟩ := improveFamily ho hc asd op he hp reg N diag hb hk eq
  obtain ⟨i,ei,hi⟩ := ProductEstimate.weaken hc asd op.2.1 hp hpq X R
  have same (x) (hx : x ∈ O) : i (a x) = b x :=
    testsSeparate hc asd op.2.1 _ hp X _ _ fun v => (hi _ v).trans (ea x hx v)
  let L := (N.comp i).flip.comp i
  have dia (v : V) : ∃ w, L (R.inc v) (R.inc v) = Y.inc w ∧
      ∀ l x, x ∈ B.patch l → ∃ f m, Split g o dim x f (w.val l x) m ∧
        ∀ u, f u = wedge (v.val l) (v.val l) x u := by
    simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ei] using diag v
  have tests (x) (hx : x ∈ O) : (∀ u, R.test (D u) (a x) = 0) ∧
      ∀ w, R.test (Q w) (a x) + Y.test w (L (a x) (a x)) = Y.test w (k x).val := by
    constructor
    · intro u
      rw [ea x hx,(weakTests op he (b x)).1,(eq x hx).1,map_zero]
    · intro w
      change R.test (Q w) (a x) + Y.test w (N (i (a x)) (i (a x))) = _
      rw [same x hx,ea x hx,(weakTests op he (b x)).2,← map_add,(eq x hx).2]
  letI : FiniteDimensional ℝ H := op.2.2.2.2.2.2.2.1
  letI : FiniteDimensional ℝ J := inferInstanceAs (FiniteDimensional ℝ (H.map X.inc))
  obtain ⟨u,hu,smooth⟩ :=
    high hc B g o dim A asd U V W D T S Q op P reg p q hp hp4 hq R Y L dia J O a k ho ha hk tests
  refine ⟨u,fun x hx => ?_,smooth⟩
  rw [← ei,hu x hx,same x hx]

namespace Morrey
open MeasureTheory Filter Set GaugeSpaces P102.U4
set_option backward.isDefEq.respectTransparency false

/-- Point evaluation as a real continuous linear functional on a local
Sobolev space, with Hölder variation in the operator norm. -/
theorem evaluations (D : Ball) (t : ℝ≥0) [Fact (1 ≤ (t : ℝ≥0∞))] (ht : 4 < t) :
    ∃ (e : GaugeSpaces.X → P102.U4.Sobolev ℂ D.domain 1 t →L[ℝ] ℂ) (C : ℝ),
      0 ≤ C ∧ (∀ x ∈ D.domain, ‖e x‖ ≤ C) ∧
      (∀ x ∈ D.domain, ∀ y ∈ D.domain,
        ‖e x - e y‖ ≤ C * ‖x-y‖ ^ (1 - 4/(t:ℝ))) ∧
      (∀ u, (sobolevUnderlying u : GaugeSpaces.X → ℂ) =ᵐ[volume.restrict (D.domain : Set _)]
        fun x => e x u) ∧
      (∀ u, ContinuousOn (fun x => e x u) D.domain) := by
  classical
  obtain ⟨iso,hiso⟩ := GaugeBallGeometry.ballGeometry D.center D.radius D.pos
  obtain ⟨C,hC,hrep⟩ := IntegerEmbeddings.finite 3 iso D.domain hiso ℂ t
    (by norm_num; exact_mod_cast ht) ENNReal.coe_ne_top
  let S := P102.U4.Sobolev ℂ D.domain 1 t
  choose f cf hrepF bd _ using hrep
  have rep (u : S) : (sobolevUnderlying u : GaugeSpaces.X → ℂ) =ᵐ[volume.restrict (D.domain : Set _)] f u := hrepF u
  have ct (u : S) : ContinuousOn (f u) D.domain := (cf u).mono subset_closure
  have sup (u : S) (x : GaugeSpaces.X) (hx : x ∈ D.domain) : ‖f u x‖ ≤ C * ‖u‖ := by
    obtain ⟨A,B,_,hB,h,H,_⟩ := bd u
    exact (H x (subset_closure hx)).trans ((le_add_of_nonneg_right hB).trans h)
  have ev (x : GaugeSpaces.X) (hx : x ∈ D.domain) :
      ∃ l : S →L[ℝ] ℂ, ∀ u, l u = f u x := by
    let l : S →ₗ[ℝ] ℂ := {
      toFun u := f u x
      map_add' := by
        intro u v
        apply Measure.eqOn_open_of_ae_eq (μ := volume) (f := f (u+v)) (g := f u + f v)
          _ D.domain.isOpen (ct _) ((ct u).add (ct v)) hx
        exact (rep (u+v)).symm.trans ((Lp.coeFn_add (sobolevUnderlying u)
          (sobolevUnderlying v)).trans ((rep u).add (rep v)))
      map_smul' := by
        intro r u
        apply Measure.eqOn_open_of_ae_eq (μ := volume) (f := f (r • u)) (g := r • f u)
          _ D.domain.isOpen (ct _) (continuousOn_const.smul (ct u)) hx
        refine (rep (r • u)).symm.trans ((Lp.coeFn_smul r (sobolevUnderlying u)).trans ?_)
        filter_upwards [rep u] with z hz
        exact congrArg (r • ·) hz }
    exact ⟨l.mkContinuous C (fun u => sup u x hx),fun _ => rfl⟩
  choose! e he using ev
  refine ⟨e,C,hC,fun x hx => (e x).opNorm_le_bound hC (fun u => by
    rw [he x hx]; exact sup u x hx),?_,?_,?_⟩
  · intro x hx y hy
    apply (e x - e y).opNorm_le_bound (by positivity)
    intro u
    rw [ContinuousLinearMap.sub_apply,he x hx,he y hy,mul_right_comm]
    obtain ⟨A,B,hA,_,h,_,H⟩ := bd u
    have hxy := H x (subset_closure hx) y (subset_closure hy)
    norm_num only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,ENNReal.coe_toReal] at hxy
    refine hxy.trans ?_
    convert mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hA).trans h)
      (Real.rpow_nonneg (norm_nonneg (x-y)) (1 - 4/(t:ℝ))) using 1
  · intro u
    refine (rep u).trans ?_
    filter_upwards [ae_restrict_mem D.domain.isOpen.measurableSet] with x hx
    exact (he x hx u).symm
  · intro u
    exact (ct u).congr (fun x hx => he x hx u)


theorem chartFamily (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (t : ℝ≥0) [Fact (1 ≤ (t : ℝ≥0∞))] (ht : 4 < t)
    (R : Completion g P G (forms B 1) (wOne g A P t G))
    {a : M} (d : Patch B g a) (j : Entry M r) :
    ∃ (L : R.space.E →L[ℝ] P102.U4.Sobolev ℂ d.ball.domain 1 t)
      (u : GaugeSpaces.X → R.space.E →L[ℝ] ℂ),
      (∀ b, ∀ z ∈ d.ball.domain, u z (R.inc b) = d.component j b z) ∧
      (∀ b, (sobolevUnderlying (L b) : GaugeSpaces.X → ℂ) =ᵐ[d.ν] fun z => u z b) ∧
      ContinuousOn u d.ball.domain ∧
      ∀ {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] {O : Set J}
        (b : J → R.space.E), ContDiffOn ℝ ∞ b O →
        ContDiffOn ℝ ∞ (fun x => L (b x)) O ∧
        (∀ z, ContDiffOn ℝ ∞ (fun x => u z (b x)) O) ∧
        ContinuousOn (fun y : J × GaugeSpaces.X => u y.2 (b y.1)) (O ×ˢ d.ball.domain) := by
  obtain ⟨L,rep,_,_⟩ := Separation.localJet hc asd t (lt_trans (by norm_num) ht) R d j
  obtain ⟨e,C,_,_,hold,he,ce⟩ := evaluations d.ball t ht
  have ct : ContinuousOn e d.ball.domain := by
    intro x hx
    have hp : 0 < 1 - 4/(t:ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast ht))
    have ch : Continuous (fun y : GaugeSpaces.X => C * ‖y-x‖ ^ (1 - 4/(t:ℝ))) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr hp.le)
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun y => C * ‖y-x‖ ^ (1 - 4/(t:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [dist_eq_norm]; exact hold y hy x hx
    · simpa only [ContinuousWithinAt,sub_self,norm_zero,Real.zero_rpow hp.ne',mul_zero] using
        (ch.continuousWithinAt (x := x) (s := (d.ball.domain : Set _)))
  let u := fun z => (e z).comp L
  have cu : ContinuousOn u d.ball.domain := ct.clm_comp continuousOn_const
  refine ⟨L,u,?_,fun b => he (L b),cu,?_⟩
  · intro b z hz
    exact Measure.eqOn_open_of_ae_eq ((he (L (R.inc b))).symm.trans (rep b))
      d.ball.domain.isOpen (ce _) (d.coeffSmooth _ _ _ b).continuousOn hz
  · intro J _ _ O b hb
    refine ⟨L.contDiff.comp_contDiffOn hb,fun z => (u z).contDiff.comp_contDiffOn hb,?_⟩
    exact (cu.comp continuousOn_snd (fun _ h => h.2)).clm_apply
      (hb.continuousOn.comp continuousOn_fst (fun _ h => h.1))

end Morrey

/-- The harmonic term cancels upon testing with T v. Weighting the
self-dual summand by two gives the Laplace-type combination. -/
theorem weakSquare (op : Operators B g o dim A D T S Q)
    (R : Completion g P G V (wOne g A P q G))
    (Y : Completion g P G W (lp g P p G))
    (a : R.space.E) (n : Y.space.E) (k : (LinearMap.ker Q).map Y.inc)
    (hD : ∀ u, R.test (D u) a = 0)
    (hQ : ∀ w, R.test (Q w) a + Y.test w n = Y.test w k.val)
    (v : V) : R.test (D (S v) + (2:ℝ) • Q (T v)) a + 2 * Y.test (T v) n = 0 := by
  have flip (x y : V) : R.test x (R.inc y) = R.test y (R.inc x) := by
    rw [R.eval,R.eval]
    exact pair_comm ((op.2.1 _).mp y.property).1 ((op.2.1 _).mp x.property).1 g P
  have add (x y : V) (b : R.space.E) :
      R.test (x + (2:ℝ) • y) b = R.test x b + 2 * R.test y b := by
    refine R.dense.induction_on b (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro w
    rw [flip, map_add, map_smul, map_add, map_smul,smul_eq_mul,flip w x,flip w y]
  have harm : Y.test (T v) k.val = 0 := by
    obtain ⟨z,hz,ez⟩ := k.property
    have hw := op.2.2.1
    have adj := (op.2.2.2.2.2.1 P).2
    rw [← ez,Y.eval,pair_comm ((hw _).mp z.property).1 ((hw _).mp (T v).property).1 g P,
      adj,← R.eval,flip,LinearMap.mem_ker.mp hz,map_zero,map_zero]
  rw [add,hD]
  linarith [hQ (T v)]

/-- The remaining local problem can use concrete operators and only
scalar continuous extensions of the smooth nonlinear pairings. -/
def InteriorFamily : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1) (asd : AntiSelfDual B g o dim A)
    (P : ChartPartition M) (q : ℝ), 4 < q →
    ∀ (R : Completion g P G (forms B 1) (wOne g A P q G))
      (n : forms B 1 → R.space.E → ℝ), (∀ v, Continuous (n v)) →
    (∀ u v, n v (R.inc u) = pair g G P
      (ProductEstimate.quadraticPlus g o dim asd.1 u u).val (dPlus g o dim asd.1 v).val) →
    ∀ (J : Type) [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
      (O : Set J) (b : J → R.space.E), IsOpen O → ContDiffOn ℝ ∞ b O →
    (∀ h ∈ O, ∀ v, R.test (grad asd.1 (codiff g asd.1 v) +
      (2:ℝ) • plusAdjoint g o dim asd.1 (dPlus g o dim asd.1 v)) (b h) +
        2 * n v (b h) = 0) →
    ∃ a : J → forms B 1, (∀ h ∈ O, R.inc (a h) = b h) ∧
      ∀ i (c : M) (j : Fin M.dim) (l m : Fin r),
        let e := extChartAt M.model c
        ContDiffOn ℝ ∞ (fun y : J × Model M =>
          part ((a y.1).val i) (e.symm y.2) (chartFrame c (e.symm y.2) j) l m)
          (O ×ˢ (e.target ∩ e.symm ⁻¹' B.patch i))

theorem ofInteriorFamily (interior : InteriorFamily) : Spec.familyBootstrap := by
  apply ofSupercritical
  intro M hc r G B g o dim A asd U V W D T S Q op P reg p q hp hp4 hq R Y N diag
  intro J _ _ _ O b k ho hb hk eq
  have eu : U = forms B 0 :=
    SetLike.ext fun u => (op.1 u).trans (sections_forms B 0 u).symm
  have ev : V = forms B 1 :=
    SetLike.ext fun u => (op.2.1 u).trans (sections_forms B 1 u).symm
  have ew : W = plusForms B g o dim :=
    SetLike.ext fun u => (op.2.2.1 u).trans (sections_plus B g o dim u).symm
  subst U V W
  have ed : D = grad asd.1 := by
    apply LinearMap.ext
    intro u
    exact sections_ext fun i x hx v =>
      (op.2.2.2.1 u i x hx v).trans (grad_formula asd.1 u i x hx v).symm
  have et : T = dPlus g o dim asd.1 := by
    apply LinearMap.ext
    intro u
    apply ProductEstimate.projected_unique
    intro i x hx
    obtain ⟨f,m,hs,e⟩ := op.2.2.2.2.1 u i x hx
    obtain ⟨f',m',hs',e'⟩ := dPlus_formula g o dim asd.1 u i x hx
    exact ⟨f,f',m,m',hs,hs',fun v => (e v).trans (e' v).symm⟩
  subst D T
  have adj (w) (y : R.space.E) :
      R.test (plusAdjoint g o dim asd.1 w) y = R.test (Q w) y := by
    refine R.dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro u
    rw [R.eval,R.eval,← dPlus_adjoint g hc o dim asd.1 P,(op.2.2.2.2.2.1 P).2]
  let n := fun v y => Y.test (dPlus g o dim asd.1 v) (N y y)
  refine interior hc B g o dim A asd P q hq R n (fun v =>
    (Y.test _).continuous.comp (N.continuous.clm_apply continuous_id)) ?_ J O b ho hb ?_
  · intro u v
    obtain ⟨z,ez,hz⟩ := diag u
    have e : z = ProductEstimate.quadraticPlus g o dim asd.1 u u := by
      apply ProductEstimate.projected_unique
      intro i x hx
      obtain ⟨f,m,hs,e⟩ := hz i x hx
      obtain ⟨f',m',hs',e'⟩ := ProductEstimate.quadraticPlus_formula g o dim asd.1 u hx
      exact ⟨f,f',m,m',hs,hs',fun w => (e w).trans (e' w).symm⟩
    unfold n
    rw [ez,e,Y.eval]
  · intro h hh v
    have canon := canonicalOperators hc asd
    have harm (w : plusForms B g o dim) (hw : Q w = 0) :
        plusAdjoint g o dim asd.1 w = 0 := by
      apply R.inj
      apply testsSeparate hc asd (sections_forms B 1) q (by linarith) R
      intro u
      have e := adj w (R.inc u)
      rw [R.eval,R.eval] at e
      rw [R.eval,R.eval,pair_comm (plusAdjoint g o dim asd.1 w).property.1 u.property.1 g P,
        e,hw,pair_comm u.property.1 (0 : forms B 1).property.1 g P]
    have mem : (k h).val ∈ (LinearMap.ker (plusAdjoint g o dim asd.1)).map Y.inc := by
      obtain ⟨z,hz,ez⟩ := (k h).property
      exact ⟨z,LinearMap.mem_ker.mpr (harm z (LinearMap.mem_ker.mp hz)),ez⟩
    exact weakSquare canon R Y (b h) (N (b h) (b h)) ⟨_,mem⟩ (eq h hh).1
      (fun w => by rw [adj]; exact (eq h hh).2 w) v

namespace Reconstruction
open MeasureTheory Filter Set GaugeSpaces P102.U4 C601
open scoped Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

variable {t : ℝ≥0} [Fact (1 ≤ (t : ℝ≥0∞))]
  (R : Completion g P G (forms B 1) (wOne g A P t G))

structure Evaluation where
  val : ∀ i x : M, Tangent M x → R.space.E → Mat r
  ct : ∀ i x v, Continuous (val i x v)
  inc : ∀ i x v (b : forms B 1), val i x v (R.inc b) = part (b.val i) x v

theorem existsEval (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (ht : 4 < t) : Nonempty (Evaluation R) := by
  classical
  have aux (i x : M) (v : Tangent M x) : ∃ f : R.space.E → Mat r, Continuous f ∧
      ∀ b, f (R.inc b) = part (b.val i) x v := by
    by_cases h : x ∈ B.patch i
    · obtain ⟨d⟩ := patchExists hc dim B g x
      let e := extChartAt M.model x
      let z := d.L.symm (e x)
      have hz : z ∈ d.ball.domain := Metric.mem_ball_self d.pos
      have ep : d.param z = x := by
        unfold Patch.param z
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact e.left_inv (mem_extChartAt_source x)
      choose L u hu _ using Morrey.chartFamily hc asd t ht R d
      let F (j : Fin M.dim) (b : R.space.E) : Mat r :=
        Matrix.of fun l m => u (j,l,m) z b
      have cf (j) : Continuous (F j) := continuous_matrix fun l m => (u (j,l,m) z).continuous
      have ef (j) (b : forms B 1) : F j (R.inc b) = part (b.val x) x (d.frame x j) := by
        ext l m
        change u (j,l,m) z (R.inc b) = _
        rw [hu _ b z hz]
        change part (b.val x) (d.param z) (d.frame (d.param z) j) l m = _
        rw [ep]
      refine ⟨fun b => (B.t x i x)ᴴ * (∑ j, (d.frame x).repr v j • F j b) * B.t x i x,
        ?_,?_⟩
      · apply Continuous.mul _ continuous_const
        apply Continuous.mul continuous_const
        exact continuous_finsetSum _ fun j _ => (cf j).const_smul ((d.frame x).repr v j)
      intro b
      simp_rw [fun j => ef j b]
      have ev := congrArg (C601.L (b.val x) x) ((d.frame x).sum_repr v)
      simp only [map_sum,map_smul] at ev
      change (∑ j, (d.frame x).repr v j • part (b.val x) x (d.frame x j)) =
        part (b.val x) x v at ev
      rw [ev]
      exact (b.property.1.2 x i x ⟨B.covers x,h⟩ (fun _ => v)).symm
    · refine ⟨fun _ => 0,continuous_const,fun b => ?_⟩
      rw [part,b.property.2 i x h]
      rfl
  choose f cf ef using aux
  exact ⟨⟨f,cf,ef⟩⟩

variable {R} (E : Evaluation R)

lemma component_eq {a : M} (d : Patch B g a) (j : Entry M r)
    (z : GaugeSpaces.X) (u : R.space.E →L[ℝ] ℂ)
    (hu : ∀ b, u (R.inc b) = d.component j b z) (y : R.space.E) :
    u y = E.val a (d.param z) (d.frame (d.param z) j.1) y j.2.1 j.2.2 := by
  refine R.dense.induction_on y (isClosed_eq u.continuous
    ((E.ct _ _ _).matrix_elem _ _)) ?_
  intro b
  rw [hu,E.inc]
  rfl

lemma injective (hc : Closed M) (asd : AntiSelfDual B g o dim A) (ht : 4 < t)
    {x y : R.space.E} (he : ∀ i a v, E.val i a v x = E.val i a v y) : x = y := by
  apply sub_eq_zero.mp
  apply Separation.zero hc asd t (lt_trans (by norm_num) ht) R
  right
  intro a d j L rep
  obtain ⟨e,C,_,_,_,h,ce⟩ := Morrey.evaluations d.ball t ht
  rw [map_sub,sub_eq_zero]
  apply sobolevUnderlying_injective d.ball.domain 1 t
  apply Lp.ext
  refine (h _).trans (EventuallyEq.trans ?_ (h _).symm)
  filter_upwards [ae_restrict_mem d.ball.domain.isOpen.measurableSet] with z hz
  have hu (b) : (e z).comp L (R.inc b) = d.component j b z :=
    Measure.eqOn_open_of_ae_eq ((h (L (R.inc b))).symm.trans (rep b))
      d.ball.domain.isOpen (ce _) (d.coeffSmooth _ _ _ b).continuousOn hz
  exact (component_eq E d j z _ hu x).trans
    ((congrArg (fun w : Mat r => w j.2.1 j.2.2) (he _ _ _)).trans
      (component_eq E d j z _ hu y).symm)

def linear (i x : M) (y : R.space.E) : Tangent M x →ₗ[ℝ] Mat r where
  toFun v := E.val i x v y
  map_add' v w := by
    refine R.dense.induction_on y (isClosed_eq (E.ct _ _ _)
      ((E.ct _ _ _).add (E.ct _ _ _))) ?_
    intro b
    rw [E.inc,E.inc,E.inc]
    exact map_add (C601.L (b.val i) x) v w
  map_smul' s v := by
    refine R.dense.induction_on y (isClosed_eq (E.ct _ _ _)
      ((E.ct i x v).const_smul s)) ?_
    intro b
    rw [E.inc,E.inc]
    exact map_smul (C601.L (b.val i) x) s v

def asForm (y : R.space.E) : Loc M r 1 :=
  fun i x => AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1) (linear E i x y)

lemma changeFrame (a i x : M) (hx : x ∈ B.patch a ∩ B.patch i)
    (v : Tangent M x) (y : R.space.E) :
    E.val i x v y = (B.t a i x)ᴴ * E.val a x v y * B.t a i x := by
  refine R.dense.induction_on y (isClosed_eq (E.ct _ _ _)
    ((continuous_const (y := (B.t a i x)ᴴ) |>.mul (E.ct a x v)).mul (continuous_const (y := B.t a i x)))) ?_
  intro b
  rw [E.inc,E.inc]
  exact b.property.1.2 a i x hx (fun _ => v)

lemma sectionOfSmooth (y : R.space.E)
    (sm : ∀ i, SmoothOnForm (B.patch i) (asForm E y i)) :
    asForm E y ∈ forms B 1 := by
  refine ⟨⟨fun i => ⟨sm i,?_⟩,fun a i x hx v => changeFrame E a i x hx (v 0) y⟩,?_⟩
  · intro x hx v
    change E.val i x (v 0) y ∈ G.lie
    refine R.dense.induction_on y
      (G.lie.closed_of_finiteDimensional.preimage (E.ct i x (v 0))) ?_
    intro b
    rw [E.inc]
    exact (b.property.1.1 i).2 x hx _
  · intro i x hx
    apply AlternatingMap.ext
    intro v
    change E.val i x (v 0) y = 0
    refine R.dense.induction_on y (isClosed_eq (E.ct _ _ _) continuous_const) ?_
    intro b
    rw [E.inc,part,b.property.2 i x hx]
    rfl

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] {O : Set J} {b : J → R.space.E}

def LocalSmooth (O : Set J) (b : J → R.space.E) : Prop :=
  ∀ {a : M} (d : Patch B g a) (j : Entry M r),
    ContDiffOn ℝ ∞ (fun w : J × GaugeSpaces.X =>
      E.val a (d.param w.2) (d.frame (d.param w.2) j.1) (b w.1) j.2.1 j.2.2)
      (O ×ˢ d.ball.domain)

lemma joint (hc : Closed M) (hd : M.dim = 4) (h : LocalSmooth E O b)
    (i : M) (V : Set M) (ho : IsOpen V) (hs : V ⊆ B.patch i)
    (Z : TangentField M) (hz : VectorFieldOn M V Z) (l m : Fin r) :
    ContMDiffOn ((𝓘(ℝ,J)).prod M.model) 𝓘(ℝ,ℂ) ∞
      (fun w : J × M => E.val i w.2 (Z w.2) (b w.1) l m) (O ×ˢ V) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro w hw
  let a := w.2
  obtain ⟨d⟩ := patchExists hc hd B g a
  let e := extChartAt M.model a
  let z (x : M) := d.L.symm (e x)
  have inv (x) (hx : x ∈ d.region) : d.param (z x) = x := by
    unfold Patch.param z
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact e.left_inv hx.1
  have sub : d.region ⊆ d.U := fun x hx => inv x hx ▸ d.inU (z := z x) hx.2
  refine ⟨Prod.snd ⁻¹' d.region,d.regionOpen.preimage continuous_snd,
    ⟨mem_extChartAt_source a,Metric.mem_ball_self d.pos⟩,?_⟩
  let S := (O ×ˢ V) ∩ (Prod.snd ⁻¹' d.region)
  let I := (𝓘(ℝ,J)).prod M.model
  have p : ContMDiffOn I M.model ∞ Prod.snd S := contMDiffOn_snd
  have q : ContMDiffOn I 𝓘(ℝ,J) ∞ Prod.fst S := contMDiffOn_fst
  have coord : ContMDiffOn I 𝓘(ℝ,GaugeSpaces.X) ∞ (fun y : J × M => z y.2) S :=
    d.L.symm.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (I := M.model) (x := a) (n := ∞)).comp p (fun y hy => by simpa only [extChartAt_source,Set.mem_preimage] using (show y.2 ∈ (extChartAt M.model a).source from hy.2.1)))
  have sm (j : Fin M.dim) (u v : Fin r) :
      ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (fun y : J × M =>
        E.val a y.2 (d.frame y.2 j) (b y.1) u v) S := by
    refine ((h d (j,u,v)).contMDiffOn.comp (q.prodMk_space coord)
      (fun y hy => ⟨hy.1.1,hy.2.2⟩)).congr ?_
    intro y hy
    simp only [Function.comp_apply]
    rw [inv y.2 hy.2]
  have main (u v : Fin r) :
      ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (fun y : J × M =>
        E.val a y.2 (Z y.2) (b y.1) u v) S := by
    have c (j : Fin M.dim) : ContMDiffOn I 𝓘(ℝ,ℝ) ∞
        (fun y : J × M => g.g y.2 (d.frame y.2 j) (Z y.2)) S :=
      (g.smooth (V ∩ d.U) (ho.inter d.op) _ _
        ((d.smooth j).mono inter_subset_right) (hz.mono inter_subset_left)).comp p
        (fun y hy => ⟨hy.1.2,sub hy.2⟩)
    refine (contMDiffOn_finsetSum (t := Finset.univ) fun j _ =>
      (c j).smul (sm j u v)).congr ?_
    intro y hy
    have ev := congrArg (linear E a y.2 (b y.1)) ((d.frame y.2).sum_repr (Z y.2))
    simp only [map_sum,map_smul,Support.HodgeSquare.coord (d.onb _ (sub hy.2))] at ev
    have ex := congrArg (fun T : Mat r => T u v) ev.symm
    simp only [Matrix.sum_apply,Matrix.smul_apply] at ex
    exact ex
  have tr (u v) : ContMDiffOn I 𝓘(ℝ,ℂ) ∞
      (fun y : J × M => B.t a i y.2 u v) S :=
    (B.smooth a i u v).comp p (fun y hy => ⟨d.sub (sub hy.2),hs hy.1.2⟩)
  have mul {f g : J × M → ℂ} (hf : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ f S)
      (hg : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ g S) :
      ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (fun x => f x * g x) S :=
    ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn hf).clm_apply hg
  refine (contMDiffOn_finsetSum (t := Finset.univ) fun v _ =>
    mul (contMDiffOn_finsetSum (t := Finset.univ) fun u _ =>
      mul (Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn (tr u l)) (main u v))
        (tr v m)).congr ?_
  intro y hy
  rw [changeFrame E a i y.2 ⟨d.sub (sub hy.2),hs hy.1.2⟩]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Function.comp_apply] <;> rfl

lemma reconstruct (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (ht : 4 < t) (h : LocalSmooth E O b) :
    ∃ a : J → forms B 1, (∀ s ∈ O, R.inc (a s) = b s) ∧
      ∀ i (c : M) (j : Fin M.dim) (l m : Fin r),
        let e := extChartAt M.model c
        ContDiffOn ℝ ∞ (fun y : J × Model M =>
          part ((a y.1).val i) (e.symm y.2) (chartFrame c (e.symm y.2) j) l m)
          (O ×ˢ (e.target ∩ e.symm ⁻¹' B.patch i)) := by
  classical
  have mem (s : J) (hs : s ∈ O) : asForm E (b s) ∈ forms B 1 := by
    apply sectionOfSmooth
    intro i V hv sub X hX l m
    have H := joint E hc dim h i V hv sub (X 0) (hX 0) l m
    exact H.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (show MapsTo (fun x : M => (s,x)) V (O ×ˢ V) from fun _ hx => ⟨hs,hx⟩)
  let a (s : J) : forms B 1 := if hs : s ∈ O then ⟨_,mem s hs⟩ else 0
  have eq (s) (hs : s ∈ O) : (a s).val = asForm E (b s) := by simp [a,hs]
  refine ⟨a,fun s hs => injective E hc asd ht ?_,?_⟩
  · intro i x v
    rw [E.inc,eq s hs]
    rfl
  intro i c j l m e
  let V := e.source ∩ B.patch i
  have H := joint E hc dim h i V ((isOpen_extChartAt_source c).inter (B.opened i))
    inter_subset_right (fun x => chartFrame c x j)
    ((Transport.Native.extend_smooth c _).mono inter_subset_left) l m
  let D := O ×ˢ (e.target ∩ e.symm ⁻¹' B.patch i)
  have p : ContMDiffOn 𝓘(ℝ,J × Model M) 𝓘(ℝ,J) ∞ Prod.fst D :=
    contDiff_fst.contDiffOn.contMDiffOn
  have q : ContMDiffOn 𝓘(ℝ,J × Model M) 𝓘(ℝ,Model M) ∞ Prod.snd D :=
    contDiff_snd.contDiffOn.contMDiffOn
  have z := (contMDiffOn_extChartAt_symm c).comp q (fun _ hy => hy.2.1)
  refine (H.comp (p.prodMk z) (fun y hy => ⟨hy.1,e.map_target hy.2.1,hy.2.2⟩)).contDiffOn.congr ?_
  intro y hy
  rw [eq _ hy.1]
  rfl

/-- Apply the local semilinear regularity theorem simultaneously to all
moving-frame entries. Their continuous representatives agree with the
global evaluations by density of smooth sections. -/
theorem interiorFamily : InteriorFamily := by
  intro M hc r G B g o dim A asd P q hq R n hn en J _ _ _ O b ho hb eq
  let t : ℝ≥0 := ⟨q,by linarith⟩
  have ht : 4 < t := by exact_mod_cast (show (4 : ℝ) < t.val from hq)
  have h1 : 1 ≤ t := le_trans (by norm_num) ht.le
  let : Fact (1 ≤ (t : ℝ≥0∞)) := ⟨by exact_mod_cast h1⟩
  obtain ⟨E⟩ := existsEval (t := t) R hc asd ht
  apply reconstruct E hc asd ht
  intro a d j
  choose L u hu rep cu _ using Morrey.chartFamily hc asd t ht R d
  have sm := Interior.weakPatchCanonical hc B g o dim A asd P t ht
    (fun v => ProductEstimate.quadraticPlus g o dim asd.1 v v)
    (fun v _ _ hx => ProductEstimate.quadraticPlus_formula g o dim asd.1 v hx)
    R n hn en J O b ho hb eq d L u hu rep cu j
  refine sm.congr ?_
  intro w hw
  exact (component_eq E d j w.2 (u j w.2) (fun v => hu j v w.2 hw.2) (b w.1)).symm

end Reconstruction
end IndexGeometry.GEO12.ASD.Obstruction.Bootstrap

namespace IndexGeometry.GEO12.ASD.Obstruction

/-- Smooth representatives of families in the relative ASD slice, including
the harmonic right hand side of the projected equation. -/
theorem familyBootstrap : Spec.familyBootstrap :=
  Bootstrap.ofInteriorFamily Bootstrap.Reconstruction.interiorFamily

end IndexGeometry.GEO12.ASD.Obstruction
