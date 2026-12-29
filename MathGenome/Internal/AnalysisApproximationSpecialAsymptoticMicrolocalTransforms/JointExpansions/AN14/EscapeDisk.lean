import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EscapeDisk
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.UniformExistence

open Filter Metric Set Topology
open D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits
namespace JointExpansions.AN14
noncomputable section

namespace Escape
abbrev Q := FieldPoint 2 2
abbrev Data := ℂ × State 2 × State 2
variable {A B C : ℂ × ℂ → ℂ} {W : Set (ℂ × ℂ)}

def xy (q : Q) : ℂ × ℂ := (q 3 + q 4 * q 0, q 1)
def rhs (A B C : ℂ × ℂ → ℂ) (q : Q) : State 2 :=
  ![q 2, A (xy q) * (q 2)^2 + B (xy q) * q 4 * q 2 + C (xy q) * (q 4)^2]

lemma xy_fp (z : ℂ) (u : State 2) (c b : ℂ) :
    xy (fieldPoint z u ![c,b]) = (c + b*z, u 0) := by rfl

lemma hol (ho : IsOpen W) (hA : AnalyticOnNhd ℂ A W)
    (hB : AnalyticOnNhd ℂ B W) (hC : AnalyticOnNhd ℂ C W) :
    CoordinateHolomorphicOn (xy ⁻¹' W) (rhs A B C) := by
  apply coordinateHolomorphicOn_of_analyticOnNhd (ho.preimage (by unfold xy; fun_prop))
  intro q h
  have P (i : Fin 5) : AnalyticAt ℂ (fun x : Q => x i) q :=
    (ContinuousLinearMap.proj (R := ℂ) i).analyticAt q
  have X : AnalyticAt ℂ xy q := ((P 3).add ((P 4).mul (P 0))).prod (P 1)
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact P 2
  · exact ((((hA _ h).comp X).mul ((P 2).pow 2)).add
      ((((hB _ h).comp X).mul (P 4)).mul (P 2))).add
        (((hC _ h).comp X).mul ((P 4).pow 2))

def init (p : (ℂ × ℂ) × ℂ) : Data := (0, ![p.1.2,1], ![p.1.1,p.2])
def ctrl : Set Q := {q | ‖q 2 - 1‖ < 1/4}

lemma uniform {a κ : ℂ} {δ : ℝ} (ho : IsOpen W)
    (hW : closedBall (a,κ) δ ⊆ W) (hA : AnalyticOnNhd ℂ A W)
    (hB : AnalyticOnNhd ℂ B W) (hC : AnalyticOnNhd ℂ C W) :
    ∃ R : ℝ, 0 < R ∧ ∀ c y b : ℂ, (c,y) ∈ closedBall (a,κ) δ → ‖b‖ ≤ 1 →
      SolvesOnDisk (xy ⁻¹' W) ctrl (rhs A B C) (init ((c,y),b)) R := by
  have hi : Continuous init := by
    unfold init
    refine continuous_const.prodMk ((continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_))
    all_goals fin_cases i <;> simp <;> fun_prop
  have hk := ((isCompact_closedBall (a,κ) δ).prod (isCompact_closedBall (0:ℂ) 1)).image hi
  have hv : IsOpen ctrl := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨R,hR,N,_,hN,sol⟩ := uniformExistence (ho.preimage (by unfold xy; fun_prop))
    (hol ho hA hB hC) hk (by
      rintro _ ⟨⟨⟨c,y⟩,b⟩,hp,rfl⟩
      change xy (fieldPoint 0 ![y,1] ![c,b]) ∈ W
      rw [xy_fp, mul_zero, add_zero]
      exact hW hp.1) hv (by
      rintro _ ⟨p,_,rfl⟩
      change ‖(1:ℂ) - 1‖ < 1/4
      norm_num)
  refine ⟨R,hR,fun c y b hy hb => sol _ (hN ⟨((c,y),b),⟨hy,?_⟩,rfl⟩)⟩
  simpa using hb

lemma identify {c d : ℂ} {y : ℂ → ℂ} {u : ℂ → State 2}
    (ho : IsOpen W) (hc : (c,y c) ∈ W)
    (hy : AnalyticAt ℂ y c)
    (he : ∀ᶠ x in 𝓝 c, HasDerivAt (deriv y)
      (A (x,y x) * (deriv y x)^2 + B (x,y x) * deriv y x + C (x,y x)) x)
    (hd : d = deriv y c) (hn : d ≠ 0)
    (hu : UniqueSolutionGerm (xy ⁻¹' W) (rhs A B C) 0 ![y c,1] ![c,d⁻¹] u) :
    y =ᶠ[𝓝 c] fun x => u (d*(x-c)) 0 := by
  let X (z : ℂ) := c + d⁻¹*z
  let v (z : ℂ) : State 2 := ![y (X z), deriv y (X z) * d⁻¹]
  have hX : Tendsto X (𝓝 0) (𝓝 c) := by
    simpa [X] using (show Continuous X by unfold X; fun_prop).tendsto 0
  have hw : ∀ᶠ x in 𝓝 c, (x,y x) ∈ W :=
    (continuousAt_id.prodMk_nhds hy.continuousAt) (ho.mem_nhds hc)
  obtain ⟨s,hs,hsopen,hzero⟩ := _root_.mem_nhds_iff.mp
    (hX.eventually ((hy.eventually_analyticAt.and he).and hw))
  have hv : v =ᶠ[𝓝 (0:ℂ)] u := by
    apply hu s v hsopen hzero
    · simp [v,X,← hd,hn]
    intro z hz
    obtain ⟨⟨hay,hey⟩,hwz⟩ := hs hz
    refine ⟨?_, hasDerivAt_pi.mpr ?_⟩
    · change xy (fieldPoint z (v z) ![c,d⁻¹]) ∈ W
      rw [xy_fp]
      exact hwz
    have dx : HasDerivAt X d⁻¹ z := by
      simpa [X] using (((hasDerivAt_id' z).const_mul d⁻¹).const_add c)
    intro i
    fin_cases i
    · exact hay.differentiableAt.hasDerivAt.comp z dx
    · change HasDerivAt (fun t => deriv y (X t) * d⁻¹)
        (A (X z,y (X z)) * (deriv y (X z)*d⁻¹)^2 +
          B (X z,y (X z)) * d⁻¹ * (deriv y (X z)*d⁻¹) + C (X z,y (X z)) * (d⁻¹)^2) z
      convert! (hey.comp z dx).mul_const d⁻¹ using 1
      ring
  have ht : Tendsto (fun x => d*(x-c)) (𝓝 c) (𝓝 0) := by
    simpa using (show Continuous (fun x => d*(x-c)) by fun_prop).tendsto c
  filter_upwards [ht.eventually hv] with x hx
  rw [← hx]
  change y x = y (c + d⁻¹ * (d*(x-c)))
  rw [inv_mul_cancel_left₀ hn, add_sub_cancel]

lemma boundary {u : ℂ → State 2} {r R : ℝ} {κ z : ℂ}
    (hr : 0 < r) (hR : r < R)
    (h0 : ‖u 0 0 - κ‖ ≤ r/4)
    (hp : ∀ t ∈ ball (0:ℂ) R, HasDerivAt (fun w => u w 0) (u t 1) t ∧
      ‖u t 1 - 1‖ < 1/4) (hz : ‖z‖ = r) : r/2 ≤ ‖u z 0 - κ‖ := by
  have h := (convex_ball (0:ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => u w 0 - w) (f' := fun w => u w 1 - 1) (C := 1/4)
    (fun t ht => ((hp t ht).1.sub (hasDerivAt_id' t)).hasDerivWithinAt)
    (fun t ht => (hp t ht).2.le) (mem_ball_self (hr.trans hR))
    (show z ∈ ball (0:ℂ) R by simpa [hz] using hR)
  rw [sub_zero, sub_zero, hz] at h
  have h1 := norm_sub_le (u z 0 - κ) (u 0 0 - κ)
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := norm_sub_norm_le z (u z 0 - u 0 0)
  rw [hz, norm_sub_rev z, show u z 0 - u 0 0 - z = u z 0 - z - u 0 0 by abel] at h2
  linarith

end Escape

open Escape in
theorem escapeDisk : Specs.JointExpansions.AN14.escapeDiskType := by
  intro A B C a κ hA hB hC ε hε
  let W := {p | AnalyticAt ℂ A p} ∩ {p | AnalyticAt ℂ B p} ∩ {p | AnalyticAt ℂ C p}
  have ho : IsOpen W := ((isOpen_analyticAt ℂ A).inter (isOpen_analyticAt ℂ B)).inter
    (isOpen_analyticAt ℂ C)
  obtain ⟨δ,hδ,hW⟩ := nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (show (a,κ) ∈ W from ⟨⟨hA,hB⟩,hC⟩))
  obtain ⟨R,hR,sol⟩ := uniform (A := A) (B := B) (C := C) ho hW
    (fun _ h => h.1.1) (fun _ h => h.1.2) (fun _ h => h.2)
  obtain ⟨r,hr,hl⟩ := exists_between (lt_min hε (lt_min hδ hR))
  obtain ⟨hre,hrd,hrR⟩ := (lt_min_iff.mp hl).imp_right lt_min_iff.mp
  refine ⟨r,δ,hr,hre,hδ,?_⟩
  intro c hc y hy he hyc hd
  let d := deriv y c
  have hd' : 0 < ‖d‖ := lt_of_lt_of_le zero_lt_one hd
  have hn := norm_pos_iff.mp hd'
  have hcy : (c,y c) ∈ closedBall (a,κ) δ := by
    rw [mem_closedBall, Prod.dist_eq]
    refine max_le (mem_ball.mp hc).le ?_
    change dist (y c) κ ≤ δ
    rw [dist_eq_norm]
    linarith
  obtain ⟨u,hu,hsol,huniq⟩ := sol c (y c) d⁻¹ hcy (by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hd)
  change u 0 = ![y c,1] at hu
  have hp : ∀ t ∈ ball (0:ℂ) R, HasDerivAt (fun w => u w 0) (u t 1) t ∧
      ‖u t 1 - 1‖ < 1/4 := fun t ht =>
    ⟨hasDerivAt_pi.mp (hsol t ht).2 0, (hsol t ht).1.2⟩
  have hf : DifferentiableOn ℂ (fun w => u w 0) (ball (0:ℂ) R) :=
    fun t ht => (hp t ht).1.differentiableAt.differentiableWithinAt
  refine ⟨fun x => u (d*(x-c)) 0, identify ho (hW hcy) hy he rfl hn huniq, ?_, ?_⟩
  · intro x hx
    have hm : d*(x-c) ∈ ball (0:ℂ) R := by
      rw [mem_ball, dist_zero_right, norm_mul, mul_comm]
      apply lt_of_le_of_lt _ hrR
      rw [← le_div_iff₀ hd', ← dist_eq_norm]
      exact mem_closedBall.mp hx
    exact (hf.analyticAt (isOpen_ball.mem_nhds hm)).comp (f := fun t => d*(t-c))
      (show AnalyticAt ℂ (fun t => d*(t-c)) x from
        analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  · intro x hx
    apply boundary hr hrR _ hp
    · rw [norm_mul, mul_comm, ← dist_eq_norm, mem_sphere.mp hx]
      exact div_mul_cancel₀ r hd'.ne'
    · rw [hu]
      exact hyc

end
end JointExpansions.AN14
