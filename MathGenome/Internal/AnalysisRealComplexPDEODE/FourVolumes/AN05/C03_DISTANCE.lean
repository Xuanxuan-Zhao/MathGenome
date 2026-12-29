import Mathlib.Analysis.Calculus.Deriv.Polynomial
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C03_DISTANCE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DiskPrinciple
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CircleMinorant
import Batteries.Tactic.OpenPrivate

noncomputable section
open Metric Set Real
namespace FourVolumes.AN05
open private ofTest addPsh from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
open private Q Qsmooth Qsecond traceCriterion traceH from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
namespace Boundary
variable {n : ℕ} {D : Set (Cn n)}
local notation "E" => WithLp.toLp 2
local notation "δ" => euclideanComplementDistance

lemma cont : Continuous (δ D) :=
  (continuous_infDist_pt _).comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ))

lemma pos (ho : IsOpen D) (hn : D ≠ univ) {z : Cn n} (hz : z ∈ D) :
    0 < δ D z := by
  have hc : IsClosed (E '' Dᶜ) :=
    (PiLp.homeomorph 2 (fun _ : Fin n => ℂ)).symm.isClosedMap _ ho.isClosed_compl
  apply (hc.notMem_iff_infDist_pos ((nonempty_compl.mpr hn).image _)).mp
  rintro ⟨w, hw, he⟩
  have : w = z := congrArg WithLp.ofLp he
  exact hw (this.symm ▸ hz)

lemma inside {x y : Cn n} (h : ‖E (y - x)‖ < δ D x) : y ∈ D := by
  by_contra hy
  have hle : δ D x ≤ dist (E x) (E y) :=
    infDist_le_dist_of_mem (mem_image_of_mem _ (show y ∈ Dᶜ from hy))
  rw [dist_comm, dist_eq_norm] at hle
  exact h.not_ge hle

lemma center (hc : IsHolomorphicallyConvex D) (hn : D ≠ univ)
    (A : ℂ → Cn n) (ha : Differentiable ℂ A) (hi : MapsTo A (closedBall 0 1) D)
    (g : Polynomial ℂ) (hg : ∀ z ∈ sphere (0 : ℂ) 1,
      (g.eval z).re < log (δ D (A z))) :
    (g.eval 0).re ≤ log (δ D (A 0)) := by
  have h0 := mem_closedBall_self (x := (0 : ℂ)) zero_le_one
  apply (Real.le_log_iff_exp_le (pos hc.1.1 hn (hi h0))).mpr
  apply (le_infDist ((nonempty_compl.mpr hn).image _)).mpr
  rintro _ ⟨y,hy,rfl⟩
  by_contra! h
  rw [dist_comm, dist_eq_norm] at h
  let v := (Complex.exp (g.eval 0))⁻¹ • (y - A 0)
  have hv : ‖E v‖ ≤ 1 := by
    unfold v
    rw [WithLp.toLp_smul, norm_smul, norm_inv, Complex.norm_exp, inv_mul_le_iff₀ (exp_pos _), mul_one]
    exact h.le
  let F := fun (t : unitInterval) (z : ℂ) =>
    A z + ((t.val : ℂ) * Complex.exp (g.eval z)) • v
  have dg : Differentiable ℂ (fun z => g.eval z) := g.differentiable
  have ca := ha.continuous
  have cg := dg.continuous
  let B := sphere (0 : ℂ) 1
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let k := fun p : unitInterval × B => F p.1 p.2
  have ck : Continuous k := by unfold k F; fun_prop
  have sub : range k ⊆ D := by
    rintro _ ⟨⟨t,z⟩,rfl⟩
    apply inside (x := A z)
    change ‖E (F t z - A z)‖ < _
    unfold F
    rw [add_sub_cancel_left, WithLp.toLp_smul, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg t.property.1, Complex.norm_exp]
    have lt := (Real.lt_log_iff_exp_lt (pos hc.1.1 hn
      (hi (sphere_subset_closedBall z.property)))).mp (hg z z.property)
    exact lt_of_le_of_lt (by
      simpa using mul_le_mul (mul_le_mul_of_nonneg_right t.property.2
        (exp_pos (g.eval (z : ℂ)).re).le) hv (norm_nonneg _) (by positivity)) lt
  have hd : ∀ t, DifferentiableOn ℂ (F t) (ball 0 1) := by
    intro t
    apply Differentiable.differentiableOn
    unfold F
    fun_prop
  have hstart : MapsTo (F 0) (closedBall 0 1) D := by simpa [F] using hi
  have hall := diskPrinciple (F := F) hc sub (isCompact_range ck)
    (by unfold F; fun_prop) hd (fun t z hz => ⟨(t,⟨z,hz⟩),rfl⟩) hstart
  have hy' : F 1 0 ∈ D := (hall 1 h0).1
  apply hy
  simpa [F,v, smul_inv_smul₀ (Complex.exp_ne_zero _)] using hy'

lemma logCont (hc : IsHolomorphicallyConvex D) (hn : D ≠ univ) :
    ContinuousOn (fun z => -log (δ D z)) D :=
  (cont.continuousOn.log (fun _ hz => (pos hc.1.1 hn hz).ne')).neg

lemma psh (hc : IsHolomorphicallyConvex D) (hn : D ≠ univ) :
    IsPlurisubharmonicOn D (fun z => ((-log (δ D z) : ℝ) : EReal)) := by
  apply ofTest hc.1.1 ⟨(continuous_coe_real_ereal.comp_continuousOn
    (logCont hc hn)).upperSemicontinuousOn, fun _ _ => EReal.coe_ne_top _⟩
  intro b v _ a ha
  refine ⟨D,hc.1.1,ha,?_⟩
  intro r hr hs f hf hb
  apply EReal.coe_le_coe_iff.mpr
  by_contra! h
  let ε := (-log (δ D (b + a • v)) - circleAverage f a r) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  let T := fun z : ℂ => a + (r : ℂ) * z
  have ht (z : ℂ) : dist (T z) a = r * ‖z‖ := by
    simp [T, dist_eq_norm, norm_mul, abs_of_pos hr]
  have hsph (z : Circle) : T z ∈ sphere a r := by
    rw [mem_sphere, ht, Circle.norm_coe, mul_one]
  have hcf : Continuous (fun z : Circle => -f (T z)) :=
    (hf.comp_continuous (by unfold T; fun_prop) hsph).neg
  obtain ⟨g,hg⟩ := circleMinorant ⟨_,hcf⟩ ε he
  let A := fun z : ℂ => b + T z • v
  have hi : MapsTo A (closedBall 0 1) D := by
    intro z hz
    apply hs (a := T z)
    rw [mem_closedBall, ht]
    exact mul_le_of_le_one_right hr.le (by simpa using hz)
  have hcen := center hc hn A (by unfold A T; fun_prop) hi g (by
    intro z hz
    let w : Circle := ⟨z,hz⟩
    have h1 := (hg w).2
    change (g.eval z).re < -f (T z) at h1
    have h2 := EReal.coe_le_coe_iff.mp (hb (T z) (hsph w))
    change -log (δ D (A z)) ≤ f (T z) at h2
    linarith)
  simp only [A,T,mul_zero,add_zero] at hcen
  let G := fun z : ℂ => g.eval ((z - a) / (r : ℂ))
  have dg : Differentiable ℂ G :=
    g.differentiable.comp (show Differentiable ℂ (fun z : ℂ => (z - a) / (r : ℂ)) by fun_prop)
  have ig := dg.continuous.continuousOn.circleIntegrable (c := a) hr.le
  have ir := (Complex.reCLM.continuous.comp dg.continuous).continuousOn.circleIntegrable
    (c := a) hr.le
  have hm : circleAverage (Complex.reCLM ∘ G) a r = (g.eval 0).re := by
    rw [Complex.reCLM.circleAverage_comp_comm ig,
      DiffContOnCl.circleAverage (show DiffContOnCl ℂ G (ball a |r|) from
        ⟨dg.differentiableOn,dg.continuous.continuousOn⟩)]
    simp [G]
  have hle : circleAverage (fun _ => -ε) a r ≤
      circleAverage (fun z => f z + (Complex.reCLM ∘ G) z) a r := by
    apply circleAverage_mono (continuousOn_const.circleIntegrable hr.le)
      ((hf.circleIntegrable hr.le).add ir)
    rw [abs_of_pos hr]
    intro z hz
    let w := (z - a) / (r : ℂ)
    have hw : w ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere, dist_zero_right, show w = _ from rfl, norm_div, ← dist_eq_norm,
        mem_sphere.mp hz, Complex.norm_real, norm_of_nonneg hr.le, div_self hr.ne']
    have h1 := (hg ⟨w,hw⟩).1
    change -f (T w) - ε < (g.eval w).re at h1
    have tw : T w = z := by
      unfold T w
      rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)]
      abel
    rw [tw] at h1
    change -ε ≤ f z + (g.eval w).re
    linarith
  rw [circleAverage_const, circleAverage_fun_add (hf.circleIntegrable hr.le) ir, hm] at hle
  unfold ε at hle
  linarith

lemma qpsh (ho : IsOpen D) :
    IsPlurisubharmonicOn D (fun z => (Q z : EReal)) := by
  apply (traceCriterion ho Qsmooth.contDiffOn).mpr
  intro z _ v _
  unfold traceH
  rw [Qsecond, Qsecond]
  unfold Q
  positivity

lemma exhaust (hc : IsHolomorphicallyConvex D) (hn : D ≠ univ) :
    IsExhaustionOn D (fun z => -log (δ D z) + Q z) := by
  obtain ⟨b,hb⟩ := nonempty_compl.mpr hn
  intro c
  let R := c + ‖E b‖ + 1
  let K := WithLp.ofLp '' closedBall (E (0 : Cn n)) R
  have hk : IsCompact K := (isCompact_closedBall _ _).image
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ))
  refine ⟨K ∩ {z | exp (-c) ≤ δ D z}, hk.inter_right
    (isClosed_le continuous_const cont), ?_, ?_⟩
  · intro z hz
    apply inside (x := z)
    simpa using (exp_pos (-c)).trans_le hz.2
  intro z hz
  have hp := pos hc.1.1 hn hz.1
  have hu : -log (δ D z) + Q z < c := hz.2
  have hq : Q z = ‖E z‖ ^ 2 := by rw [PiLp.norm_eq_of_L2]; rfl
  rw [hq] at hu
  constructor
  · refine ⟨E z, ?_, rfl⟩
    have hle : δ D z ≤ dist (E z) (E b) := infDist_le_dist_of_mem (mem_image_of_mem _ hb)
    have hd := hle.trans (dist_le_norm_add_norm _ _)
    rw [mem_closedBall, WithLp.toLp_zero, dist_zero_right]
    unfold R
    nlinarith [log_le_sub_one_of_pos hp, sq_nonneg (‖E z‖ - 1)]
  · apply (Real.le_log_iff_exp_le hp).mp
    nlinarith [sq_nonneg ‖E z‖]

end Boundary

theorem boundaryDistance : Expected.boundaryDistance := by
  intro n D hc hn
  have hp := Boundary.psh hc hn
  refine ⟨hp, fun z => -log (euclideanComplementDistance D z) + Q z,
    (Boundary.logCont hc hn).add Qsmooth.continuous.continuousOn, ?_, Boundary.exhaust hc hn⟩
  simpa only [EReal.coe_add] using addPsh hp (Boundary.qpsh hc.1.1)

end FourVolumes.AN05
