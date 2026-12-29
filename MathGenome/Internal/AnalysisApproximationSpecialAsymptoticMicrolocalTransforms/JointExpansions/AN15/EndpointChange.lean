import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.EndpointChange
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace JointExpansions.AN15

private lemma shrinkPos {r : ℝ} {f : ℝ → ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (Icc 0 r)) (hp : 0 < f 0) :
    ∃ d : ℝ, 0 < d ∧ d ≤ r ∧ ∀ x ∈ Icc 0 d, 0 < f x := by
  have h := (hc 0 (left_mem_Icc.mpr hr.le)).preimage_mem_nhdsWithin (Ioi_mem_nhds hp)
  rw [nhdsWithin_Icc_eq_nhdsGE hr] at h
  obtain ⟨d,hd,hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp h
  exact ⟨min d r, lt_min hd hr, min_le_right _ _, fun _ hx =>
    hs (Icc_subset_Icc_right (min_le_left _ r) hx)⟩

private lemma smoothInverse {e : ℝ} (he : 0 < e) {U D : ℝ → ℝ}
    (hu : ContinuousOn U (Icc 0 e)) (hz : U 0 = 0)
    (hd : ∀ x ∈ Icc 0 e, HasDerivWithinAt U (D x) (Icc 0 e) x)
    (hp : ∀ x ∈ Icc 0 e, 0 < D x) (hs : ContDiffOn ℝ ∞ D (Icc 0 e)) :
    let S := Icc 0 e
    let T := Icc 0 (U e)
    StrictMonoOn U S ∧ 0 < U e ∧ ∃ X : ℝ → ℝ,
      MapsTo X T S ∧ MapsTo U S T ∧ LeftInvOn X U S ∧ LeftInvOn U X T ∧
      X 0 = 0 ∧ StrictMonoOn X T ∧ ContDiffOn ℝ ∞ X T ∧
      ∀ y ∈ T, derivWithin X T y = (D (X y))⁻¹ := by
  intro S T
  have hm : StrictMonoOn U S := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..) hu
    (f' := D) (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => hp x (interior_subset hx))
  have hb := hm (left_mem_Icc.mpr he.le) (right_mem_Icc.mpr he.le) he
  rw [hz] at hb
  have hi : U '' S = T := by rw [hu.image_Icc_of_monotoneOn he.le hm.monotoneOn, hz]
  let X := Function.invFunOn U S
  have hl : LeftInvOn X U S := hm.injOn.leftInvOn_invFunOn
  have hx : MapsTo X T S := by
    rw [← hi]
    rintro _ ⟨x,hx,rfl⟩
    rwa [hl hx]
  have hr : LeftInvOn U X T := by
    rw [← hi]
    rintro _ ⟨x,hx,rfl⟩
    rw [hl hx]
  have hc : ContinuousOn X T := by
    apply continuousOn_iff_isClosed.mpr
    intro t ht
    refine ⟨U '' (S ∩ t), ((isCompact_Icc.inter_right ht).image_of_continuousOn
      (hu.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · exact fun h => ⟨⟨X y, ⟨hx h.2,h.1⟩,hr h.2⟩, h.2⟩
    · rintro ⟨⟨x,⟨h1,h2⟩,rfl⟩,h3⟩
      exact ⟨show X (U x) ∈ t by rwa [hl h1],h3⟩
  have hder : ∀ y ∈ T, HasDerivWithinAt X (D (X y))⁻¹ T y := by
    intro y hy
    let L := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (D (X y)) (hp _ (hx hy)).ne')
    have H : HasFDerivWithinAt U (L : ℝ →L[ℝ] ℝ) S (X y) := hd _ (hx hy)
    have G := HasFDerivWithinAt.of_local_left_inverse (hc y hy |>.tendsto_nhdsWithin hx)
      H hy (eventually_mem_nhdsWithin.mono fun _ h => hr h)
    exact G
  have uniq := uniqueDiffOn_Icc hb
  have eq : ∀ y ∈ T, derivWithin X T y = (D (X y))⁻¹ :=
    fun y hy => (hder y hy).derivWithin (uniq y hy)
  refine ⟨hm,hb,X,hx,?_,hl,hr,?_,?_,?_,eq⟩
  · rw [← hi]; exact mapsTo_image _ _
  · simpa [hz] using hl (left_mem_Icc.mpr he.le)
  · intro x hx' y hy hxy
    exact lt_of_not_ge fun h => hxy.not_ge (by
      simpa [hr hx', hr hy] using hm.monotoneOn (hx hy) (hx hx') h)
  · apply contDiffOn_infty.mpr
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin uniq]
      exact ⟨fun y hy => (hder y hy).differentiableWithinAt, by simp,
        (((contDiffOn_infty.mp hs n).comp ih hx).inv
          (fun y hy => (hp _ (hx hy)).ne')).congr eq⟩

private lemma jacobianPower {m : ℕ} (hm : 0 < m) {u R : ℝ} (hu : 0 < u)
    (hR : 0 < R) (ν d : ℝ) :
    (m : ℝ) * u ^ (m - 1) * ((u ^ m) ^ (ν / m - 1) * (R ^ (ν - 1) * d / m)) =
    d * (u * R) ^ (ν - 1) := by
  have hn : (m : ℝ) ≠ 0 := by positivity
  have h : u ^ (m - 1) * (u ^ m) ^ (ν / m - 1) = u ^ (ν - 1) := by
    rw [← Real.rpow_natCast_mul hu.le, ← Real.rpow_natCast, ← Real.rpow_add hu,
      Nat.cast_sub hm, Nat.cast_one]
    congr 1
    field_simp
    ring
  rw [Real.mul_rpow hu.le hR.le, ← h]
  field_simp

private lemma substitute {m : ℕ} (hm : 0 < m) {ν e b : ℝ} (hb : 0 < b)
    {X R q : ℝ → ℝ} {A B : ℝ → ℂ}
    (hz : X 0 = 0) (he : X b = e)
    (hs : ContDiffOn ℝ ∞ X (Icc 0 b))
    (hp : ∀ u ∈ Icc 0 b, 0 < derivWithin X (Icc 0 b) u)
    (hr : ∀ u ∈ Icc 0 b, 0 < R u ∧ X u = u * R u)
    (hq : ∀ u ∈ Icc 0 b, X u ^ m * q (X u) = u ^ m)
    (hB : ∀ u ∈ Icc 0 b, B u =
      (R u ^ (ν - 1) * derivWithin X (Icc 0 b) u / m : ℝ) • A (X u))
    (w : ℝ → ℂ) :
    let f := fun x => x ^ (ν - 1) • (A x * w (x ^ m * q x))
    let g := fun t : ℝ => t ^ (ν / m - 1) • (B (t ^ (1 / (m : ℝ))) * w t)
    IntegrableOn f (Icc 0 e) → IntegrableOn g (Icc 0 (b ^ m)) ∧
      (∫ x in Icc 0 e, f x) = ∫ t in Icc 0 (b ^ m), g t := by
  intro f g hf
  let D := derivWithin X (Icc 0 b)
  let P := fun u : ℝ => (m : ℝ) * u ^ (m - 1)
  have dx : ∀ u ∈ Ioo 0 b, HasDerivAt X (D u) u := fun u hu =>
    ((hs.differentiableOn (by simp) u (Ioo_subset_Icc_self hu)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)
  have px : ∀ u ∈ Ioo 0 b, 0 ≤ D u := fun u hu => (hp u (Ioo_subset_Icc_self hu)).le
  have cp : ContinuousOn (fun u : ℝ => u ^ m) (Icc 0 b) := continuousOn_id.pow m
  have dp : ∀ u ∈ Ioo 0 b, HasDerivAt (fun x => x ^ m) (P u) u :=
    fun u _ => hasDerivAt_pow m u
  have pp : ∀ u ∈ Ioo 0 b, 0 ≤ P u :=
    fun u hu => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1.le _)
  have eq : EqOn (fun u => D u • f (X u)) (fun u => P u • g (u ^ m)) (Ioo 0 b) := by
    intro u hu
    have h := Ioo_subset_Icc_self hu
    have hn : (m : ℝ) ≠ 0 := by positivity
    have root : (u ^ m) ^ (1 / (m : ℝ)) = u := by
      rw [← Real.rpow_natCast_mul hu.1.le, mul_one_div_cancel hn, Real.rpow_one]
    dsimp only [f,g,P,D]
    rw [root, hB u h, hq u h, smul_mul_assoc, smul_smul, smul_smul ((u ^ m) ^ (ν / m - 1)), smul_smul,
      jacobianPower hm hu.1 (hr u h).1, ← (hr u h).2]
  have ix := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (g := f) hs.continuousOn dx px hb.le
  have ip := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (g := g) cp dp pp hb.le
  have ex := integral_Icc_deriv_smul_of_deriv_nonneg (g := f) hs.continuousOn dx px hb.le
  have ep := integral_Icc_deriv_smul_of_deriv_nonneg (g := g) cp dp pp hb.le
  rw [hz,he] at ix ex
  rw [zero_pow hm.ne'] at ip ep
  constructor
  · apply ip.mp
    rw [integrableOn_Icc_iff_integrableOn_Ioo, ← integrableOn_congr_fun eq measurableSet_Ioo,
      ← integrableOn_Icc_iff_integrableOn_Ioo]
    exact ix.mpr hf
  · rw [← ex, ← ep, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo eq

private lemma leading {a : ℝ} (ha : 0 < a) (ν : ℝ) (m : ℕ) :
    ((a ^ (1 / (m : ℝ)))⁻¹) ^ (ν - 1) * (a ^ (1 / (m : ℝ)))⁻¹ =
      a ^ (-ν / (m : ℝ)) := by
  rw [← Real.rpow_neg ha.le, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
  congr 1
  ring

theorem endpointChange : EndpointChangeSpec := by
  intro m ν r q A hm hν hr hq cq ca
  have hn : (m : ℝ) ≠ 0 := by positivity
  obtain ⟨a,ha,har,pa⟩ := shrinkPos hr cq.continuousOn hq
  let Q := fun x => q x ^ (1 / (m : ℝ))
  let U := fun x => x * Q x
  let J := Icc 0 a
  have sq : ContDiffOn ℝ ∞ Q J :=
    (cq.mono (Icc_subset_Icc_right har)).rpow_const_of_ne (fun x hx => (pa x hx).ne')
  have pq : ∀ x ∈ J, 0 < Q x := fun x hx => Real.rpow_pos_of_pos (pa x hx) _
  have su : ContDiffOn ℝ ∞ U J := contDiffOn_id.mul sq
  have uz : U 0 = 0 := zero_mul _
  let D := derivWithin U J
  obtain ⟨du,sd⟩ := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc ha)).mp su
  have dz : D 0 = Q 0 := by
    have h := (hasDerivWithinAt_id (0 : ℝ) J).mul
      ((sq.differentiableOn (by simp) 0 (left_mem_Icc.mpr ha.le)).hasDerivWithinAt)
    simpa [D,U,Pi.mul_def] using h.derivWithin (uniqueDiffOn_Icc ha 0 (left_mem_Icc.mpr ha.le))
  obtain ⟨δ,hδ,hδa,pd⟩ := shrinkPos ha sd.continuousOn
    (show 0 < D 0 by rw [dz]; exact pq _ (left_mem_Icc.mpr ha.le))
  refine ⟨δ,hδ,hδa.trans har,?_⟩
  intro ε hε
  let S := Icc 0 ε
  let T := Icc 0 (U ε)
  have sub : S ⊆ J := Icc_subset_Icc_right (hε.2.trans hδa)
  have subr : S ⊆ Icc 0 r := sub.trans (Icc_subset_Icc_right har)
  have pos : ∀ x ∈ S, 0 < D x := fun x hx => pd x (Icc_subset_Icc_right hε.2 hx)
  have phase : ∀ x ∈ S, 0 < q x ∧ U x ^ m = x ^ m * q x := by
    intro x hx
    have p := pa x (sub hx)
    refine ⟨p,?_⟩
    unfold U Q
    rw [mul_pow, ← Real.rpow_mul_natCast p.le, one_div_mul_cancel hn, Real.rpow_one]
  obtain ⟨mu,hb,X,mx,mu',hl,hi,xz,xm,sx,dx⟩ :=
    smoothInverse hε.1 (su.mono sub).continuousOn uz (D := D)
      (fun x hx => (du x (sub hx)).hasDerivWithinAt.mono sub) pos (sd.mono sub)
  let R := fun u => (Q (X u))⁻¹
  have sr : ContDiffOn ℝ ∞ R T := (sq.comp sx (fun {_} hu => sub (mx hu))).inv
    (fun u hu => (pq _ (sub (mx hu))).ne')
  have rp : ∀ u ∈ T, 0 < R u ∧ X u = u * R u := by
    intro u hu
    have p := pq _ (sub (mx hu))
    refine ⟨inv_pos.mpr p,?_⟩
    exact (eq_mul_inv_iff_mul_eq₀ p.ne').mpr (hi hu)
  let B := fun u => (R u ^ (ν - 1) * derivWithin X T u / m : ℝ) • A (X u)
  have sb : ContDiffOn ℝ ∞ B T := by
    have ds := ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hb)).mp sx).2
    exact (((sr.rpow_const_of_ne (p := ν - 1) (fun u hu => (rp u hu).1.ne')).mul ds).div
      (contDiffOn_const (c := (m : ℝ))) (fun _ _ => hn)).smul
        (ca.comp sx (fun {_} hu => subr (mx hu)))
  refine ⟨phase,su.mono sub,mu,hb,X,R,B,mx,mu',hl,hi,xz,xm,sx,sr,rp,sb,
    fun _ _ => rfl,?_,?_⟩
  · unfold B R
    rw [dx 0 (left_mem_Icc.mpr hb.le), xz,dz]
    unfold Q
    rw [leading hq]
  · intro w hw
    have hf : IntegrableOn (fun x => x ^ (ν - 1) • (A x * w (x ^ m * q x))) S := by
      have hi' : IntegrableOn (fun x : ℝ => x ^ (ν - 1)) S :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hε.1.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      exact hi'.smul_continuousOn ((ca.continuousOn.mono subr).mul
        (hw.comp_continuousOn ((continuousOn_id.pow m).mul (cq.continuousOn.mono subr))))
        isCompact_Icc
    refine ⟨hf, substitute hm hb xz (hl (right_mem_Icc.mpr hε.1.le)) sx
      (fun u hu => by rw [dx u hu]; exact inv_pos.mpr (pos _ (mx hu))) rp
      (q := q) (fun u hu => by rw [← (phase _ (mx hu)).2, hi hu])
      (B := B) (A := A) (ν := ν) (fun _ _ => rfl) w hf⟩

end JointExpansions.AN15
