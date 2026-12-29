import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_TURNING_NORMAL_FORM
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.TurningChart
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

open Set Filter Topology
namespace JointExpansions.AN15
noncomputable section

private lemma descend {z f : ℝ → ℝ} {I : Set ℝ} (hc : IsCompact I)
    (hz : ContinuousOn z I) (hi : InjOn z I) (hf : ContinuousOn f I) :
    ∃ R : ℝ → ℝ, ContinuousOn R (z '' I) ∧ ∀ x ∈ I, R (z x) = f x := by
  let R := f ∘ Function.invFunOn z I
  have e : ∀ x ∈ I, R (z x) = f x := fun x hx =>
    congrArg f (hi.leftInvOn_invFunOn hx)
  refine ⟨R, continuousOn_iff_isClosed.mpr ?_, e⟩
  intro t ht
  have hK : IsCompact (I ∩ f ⁻¹' t) :=
    hc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hc.isClosed ht) inter_subset_left
  refine ⟨z '' (I ∩ f ⁻¹' t), (hK.image_of_continuousOn (hz.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy,x,hx,rfl⟩
    exact ⟨⟨x,⟨hx,show f x ∈ t by rwa [← e x hx]⟩,rfl⟩,x,hx,rfl⟩
  · rintro ⟨⟨x,⟨hx,htx⟩,rfl⟩,hy⟩
    exact ⟨show R (z x) ∈ t by rw [e x hx]; exact htx,hy⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma secondComp {z : ℝ → ℝ} {x : ℝ} {W : ℝ → E}
    (cz : ContDiffAt ℝ 2 z x)
    (hw : ∀ᶠ t in 𝓝 (z x), DifferentiableAt ℝ W t)
    (dw : DifferentiableAt ℝ (deriv W) (z x)) :
    HasDerivAt (deriv (W ∘ z))
      (deriv z x • (deriv z x • deriv (deriv W) (z x)) +
        deriv (deriv z) x • deriv W (z x)) x := by
  have dz := (cz.differentiableAt (by norm_num)).hasDerivAt
  have dd : ContDiffAt ℝ 1 (deriv z) x := cz.derivWithin (by norm_num)
  have H := (dd.differentiableAt (by norm_num)).hasDerivAt.smul (dw.hasDerivAt.scomp x dz)
  apply H.congr_of_eventuallyEq
  filter_upwards [cz.eventually (by norm_num), cz.continuousAt.eventually hw] with y cy wy
  exact (wy.hasDerivAt.scomp y (cy.differentiableAt (by norm_num)).hasDerivAt).deriv

private lemma secondProd {m z : ℝ → ℝ} {x : ℝ} {W : ℝ → E}
    (cm : ContDiffAt ℝ 2 m x) (cz : ContDiffAt ℝ 2 z x)
    (hw : ∀ᶠ t in 𝓝 (z x), DifferentiableAt ℝ W t)
    (dw : DifferentiableAt ℝ (deriv W) (z x))
    (cancel : 2 * deriv m x * deriv z x + m x * deriv (deriv z) x = 0) :
    deriv (deriv (fun y => m y • W (z y))) x =
      (m x * deriv z x ^ 2) • deriv (deriv W) (z x) + deriv (deriv m) x • W (z x) := by
  have dm := (cm.differentiableAt (by norm_num)).hasDerivAt
  have dd : ContDiffAt ℝ 1 (deriv m) x := cm.derivWithin (by norm_num)
  have d := hw.self_of_nhds.hasDerivAt.scomp x (cz.differentiableAt (by norm_num)).hasDerivAt
  have H := (dm.smul (secondComp cz hw dw)).add ((dd.differentiableAt (by norm_num)).hasDerivAt.smul d)
  have he : deriv (fun y => m y • W (z y)) =ᶠ[𝓝 x]
      m • deriv (W ∘ z) + deriv m • (W ∘ z) := by
    filter_upwards [cm.eventually (by norm_num), cz.eventually (by norm_num),
      cz.continuousAt.eventually hw] with y my zy wy
    exact ((my.differentiableAt (by norm_num)).hasDerivAt.smul
      (wy.comp y (zy.differentiableAt (by norm_num))).hasDerivAt).deriv
  rw [he.deriv_eq, H.deriv, d.deriv, Function.comp_apply]
  conv_rhs => rw [← add_zero (_ + _), ← zero_smul ℝ (deriv W (z x)), ← cancel]
  module

private lemma normalAlgebra (A B : E) (h m d z : ℝ) (hd : d ≠ 0) :
    (h^2 • (d • A + m • B) = (z*d) • B ↔
      h^2 • A = (z + h^2 * (-m / d)) • B) := by
  rw [← smul_right_inj (m₁ := h^2 • A) hd, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_comm d (h^2)]
  rw [show d * (z + h^2 * (-m / d)) = z*d - h^2*m by field_simp; ring,
    sub_smul, eq_sub_iff_add_eq]

private lemma scaled {h t : ℝ} (hh : 0 < h) (R : ℝ → ℝ) (W : ℝ → E)
    (hw : ∀ᶠ y in 𝓝 t, DifferentiableAt ℝ W y)
    (dw : DifferentiableAt ℝ (deriv W) t) :
    let k := h ^ (2/3 : ℝ)
    let w := fun s => W (k * s)
    let s := t / k
    h^2 • deriv (deriv W) t = (t + h^2 * R t) • W t ↔
      deriv (deriv w) s = (s + h ^ (4/3 : ℝ) * R (k*s)) • w s := by
  intro k w s
  have hk : 0 < k := Real.rpow_pos_of_pos hh _
  have e : k*s = t := mul_div_cancel₀ _ hk.ne'
  have k2 : k^2 = h ^ (4/3 : ℝ) := by
    unfold k
    rw [← Real.rpow_mul_natCast hh.le]
    norm_num
  have k3 : k * h ^ (4/3 : ℝ) = h^2 := by
    unfold k
    rw [← Real.rpow_add hh, show (2/3:ℝ) + 4/3 = 2 by norm_num, Real.rpow_two]
  have D : deriv (fun y : ℝ => k*y) = fun _ => k := by
    ext y
    simpa using ((hasDerivAt_id' y).const_mul k).deriv
  have H := secondComp (z := fun y => k*y) (x := s) (W := W)
    (contDiffAt_const.mul contDiffAt_id) (by simpa only [e]) (by simpa only [e])
  have d : deriv (deriv w) s = h ^ (4/3 : ℝ) • deriv (deriv W) t := by
    change deriv (deriv (W ∘ (fun y => k*y))) s = _
    rw [H.deriv, D, deriv_const, zero_smul, add_zero, smul_smul, ← sq, k2, e]
  rw [d, show w s = W t by exact congrArg W e, e,
    ← smul_right_inj (m₁ := h ^ (4/3 : ℝ) • deriv (deriv W) t) hk.ne',
    smul_smul, smul_smul, k3, mul_add, e, ← mul_assoc, k3]

theorem turningNormalForm : TurningNormalFormStatement := by
  intro q a hq hzero hp z m
  obtain ⟨l,r,hl,hr,ha,mono,hz⟩ := turningChart q a hq hzero hp
  change ∀ x ∈ Icc l r, ContDiffAt ℝ 4 z x ∧ 0 < deriv z x ∧
    z x * deriv z x ^ 2 = q x at hz
  have cz : ContinuousOn z (Icc l r) := fun x hx =>
    (hz x hx).1.continuousAt.continuousWithinAt
  have cd : ∀ x ∈ Icc l r, ContDiffAt ℝ 3 (deriv z) x :=
    fun x hx => (hz x hx).1.derivWithin (by norm_num)
  have cm : ∀ x ∈ Icc l r, ContDiffAt ℝ 3 m x :=
    fun x hx => (cd x hx).rpow_const_of_ne (hz x hx).2.1.ne'
  have pos : ∀ x ∈ Icc l r, 0 < m x * deriv z x ^ 2 :=
    fun x hx => mul_pos (Real.rpow_pos_of_pos (hz x hx).2.1 _) (pow_pos (hz x hx).2.1 _)
  let f := fun x => -deriv (deriv m) x / (m x * deriv z x ^ 2)
  have cf : ContinuousOn f (Icc l r) := by
    intro x hx
    have c1 : ContDiffAt ℝ 2 (deriv m) x := (cm x hx).derivWithin (by norm_num)
    have c2 : ContDiffAt ℝ 1 (deriv (deriv m)) x := c1.derivWithin (by norm_num)
    exact (c2.continuousAt.neg.div ((cm x hx).continuousAt.mul
      ((cd x hx).continuousAt.pow 2)) (pos x hx).ne').continuousWithinAt
  obtain ⟨R,cR,eR⟩ := descend isCompact_Icc cz mono.injOn cf
  refine ⟨l,r,R,hl,hr,ha,mono,cR,?_,?_⟩
  · simpa only [Real.norm_eq_abs] using
      (isCompact_Icc.image_of_continuousOn cz).exists_bound_of_continuousOn cR
  intro x hx
  obtain ⟨cx,dx,ex⟩ := hz x hx
  have cancel : 2 * deriv m x * deriv z x + m x * deriv (deriv z) x = 0 := by
    have d := ((cd x hx).differentiableAt (by norm_num)).hasDerivAt.rpow_const
      (p := -(1/2 : ℝ)) (Or.inl dx.ne')
    unfold m
    rw [d.deriv, Real.rpow_sub_one dx.ne']
    field_simp
    <;> ring
  refine ⟨cx,dx,ex,eR x hx,cancel,?_⟩
  intro h hh E _ _ W hw dw u k w s
  refine ⟨?_, scaled hh R W hw dw⟩
  unfold u
  rw [secondProd ((cm x hx).of_le (by norm_num)) (cx.of_le (by norm_num)) hw dw cancel,
    ← ex, smul_smul, eR x hx]
  rw [show z x * deriv z x ^ 2 * m x = z x * (m x * deriv z x ^ 2) by ring]
  exact normalAlgebra _ _ _ _ _ _ (pos x hx).ne'

end
end JointExpansions.AN15
