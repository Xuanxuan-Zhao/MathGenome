import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.TransportIBP
import Mathlib.Tactic.Ring
noncomputable section
open MeasureTheory Filter Topology ComplexConjugate
open scoped ContDiff
namespace JointExpansions.AN15.Transport
variable {d : ℕ} {x : Space d} {f g : Space d → ℂ} {n : ℕ} {A B : ℝ}

private lemma NearSmooth.atPt (h : NearSmooth f x) : ContDiffAt ℝ ∞ f x :=
  Filter.Eventually.self_of_nhds h

private lemma NearSmooth.D (h : NearSmooth f x) (j : Fin d) :
    NearSmooth (partialD j f) x := by
  filter_upwards [h] with y hy
  exact (hy.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private lemma NearSmooth.mul (h : NearSmooth f x) (k : NearSmooth g x) :
    NearSmooth (fun y => f y * g y) x := by
  filter_upwards [h,k] with y a b using a.mul b

private lemma NearSmooth.cj (h : NearSmooth f x) :
    NearSmooth (fun y => conj (f y)) x := by
  filter_upwards [h] with y a using Complex.conjCLE.contDiff.contDiffAt.comp y a

private lemma NearSmooth.inv (h : NearSmooth f x) (e : f x ≠ 0) :
    NearSmooth (fun y => (f y)⁻¹) x := by
  filter_upwards [h,h.atPt.continuousAt.eventually_ne e] with y a b using a.inv b

private lemma NearSmooth.sum (u : Fin d → Space d → ℂ) (h : ∀ j, NearSmooth (u j) x) :
    NearSmooth (fun y => ∑ j, u j y) x := by
  filter_upwards [eventually_all.mpr h] with y a using ContDiffAt.sum fun j _ => a j

private lemma energy_eq (φ : Space d → ℂ) :
    (fun y => (energy φ y : ℂ)) =
      fun y => ∑ j, partialD j φ y * conj (partialD j φ y) := by
  funext y
  simp [energy,Complex.mul_conj,Complex.sq_norm]

private lemma NearSmooth.energyC (h : NearSmooth f x) :
    NearSmooth (fun y => (energy f y : ℂ)) x := by
  rw [energy_eq]
  exact NearSmooth.sum _ fun j => (h.D j).mul (h.D j).cj

private lemma NearSmooth.vec (h : NearSmooth f x) (e : 0 < energy f x) (j : Fin d) :
    NearSmooth (V f j) x :=
  (h.D j).cj.mul (h.energyC.inv (Complex.ofReal_ne_zero.mpr e.ne'))

private lemma jetBound.congr (h : jetBound B x n f) (e : g =ᶠ[𝓝 x] f) :
    jetBound B x n g := by
  induction n generalizing f g with
  | zero => simpa [jetBound,e.eq_of_nhds] using h
  | succ n ih =>
    rw [jetBound] at h ⊢
    refine ⟨by rw [e.eq_of_nhds]; exact h.1, fun j => ih (h.2 j) ?_⟩
    filter_upwards [e.fderiv (𝕜 := ℝ)] with y hy
    simp only [partialD,hy]

private lemma jetBound.down (h : jetBound B x (n+1) f) : jetBound B x n f := by
  induction n generalizing f with
  | zero => exact (jetBound.eq_2 .. ▸ h : ‖f x‖ ≤ B ∧ _).1
  | succ n ih =>
    rw [jetBound] at h ⊢
    exact ⟨h.1,fun j => ih (h.2 j)⟩

private lemma jetBound.add (h : jetBound A x n f) (k : jetBound B x n g)
    (a : NearSmooth f x) (b : NearSmooth g x) :
    jetBound (A+B) x n (fun y => f y + g y) := by
  induction n generalizing f g with
  | zero => exact (norm_add_le _ _).trans (add_le_add h k)
  | succ n ih =>
    rw [jetBound] at h k ⊢
    refine ⟨(norm_add_le _ _).trans (add_le_add h.1 k.1), fun j =>
      (ih (h.2 j) (k.2 j) (a.D j) (b.D j)).congr ?_⟩
    filter_upwards [a,b] with y p q
    exact congrArg (fun l : Space d →L[ℝ] ℂ => l (Pi.single j 1))
      ((p.differentiableAt (by simp)).hasFDerivAt.add (q.differentiableAt (by simp)).hasFDerivAt).fderiv

private lemma jetBound.neg (h : jetBound B x n f) (a : NearSmooth f x) :
    jetBound B x n (fun y => -f y) := by
  induction n generalizing f with
  | zero => simpa [jetBound] using h
  | succ n ih =>
    rw [jetBound] at h ⊢
    refine ⟨by simpa using h.1, fun j => (ih (h.2 j) (a.D j)).congr ?_⟩
    filter_upwards [a] with y p
    exact congrArg (fun l : Space d →L[ℝ] ℂ => l (Pi.single j 1))
      (p.differentiableAt (by simp)).hasFDerivAt.neg.fderiv

private lemma jetBound.cj (h : jetBound B x n f) (a : NearSmooth f x) :
    jetBound B x n (fun y => conj (f y)) := by
  induction n generalizing f with
  | zero => simpa [jetBound] using h
  | succ n ih =>
    rw [jetBound] at h ⊢
    refine ⟨by simpa using h.1, fun j => (ih (h.2 j) (a.D j)).congr ?_⟩
    filter_upwards [a] with y p
    exact congrArg (fun l : Space d →L[ℝ] ℂ => l (Pi.single j 1))
      ((Complex.conjCLE.hasFDerivAt.comp y (p.differentiableAt (by simp)).hasFDerivAt).fderiv)

private lemma jetBound.val (h : jetBound B x n f) : ‖f x‖ ≤ B := by
  cases n with
  | zero => exact h
  | succ n => rw [jetBound] at h; exact h.1

private lemma jetBound.mono (h : jetBound A x n f) (e : A ≤ B) : jetBound B x n f := by
  induction n generalizing f with
  | zero => exact h.val.trans e
  | succ n ih =>
    rw [jetBound] at h ⊢
    exact ⟨h.1.trans e,fun j => ih (h.2 j)⟩

private def prodB (A B : ℝ) : ℕ → ℝ
  | 0 => A*B
  | n+1 => max (A*B) (prodB A B n + prodB A B n)

private lemma jetBound.mul (h : jetBound A x n f) (k : jetBound B x n g)
    (a : NearSmooth f x) (b : NearSmooth g x) :
    jetBound (prodB A B n) x n (fun y => f y * g y) := by
  induction n generalizing f g with
  | zero =>
    rw [jetBound,prodB,norm_mul]
    exact mul_le_mul h.val k.val (norm_nonneg _) ((norm_nonneg _).trans h.val)
  | succ n ih =>
    have u := h.down
    have v := k.down
    rw [jetBound] at h k
    rw [jetBound,prodB,norm_mul]
    refine ⟨le_max_of_le_left (mul_le_mul h.1 k.1 (norm_nonneg _)
      ((norm_nonneg _).trans h.1)),fun j => ?_⟩
    apply jetBound.mono _ (le_max_right _ _)
    apply ((ih u (k.2 j) a (b.D j)).add (ih (h.2 j) v (a.D j) b)
      (a.mul (b.D j)) ((a.D j).mul b)).congr
    filter_upwards [a,b] with y p q
    unfold partialD
    rw [((p.differentiableAt (by simp)).hasFDerivAt.fun_mul
      (q.differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp [mul_comm]

private def invB (A c : ℝ) : ℕ → ℝ
  | 0 => c⁻¹
  | n+1 => max c⁻¹ (prodB (prodB (invB A c n) A n) (invB A c n) n)

private lemma jetBound.inv {c : ℝ} (h : jetBound A x n f)
    (a : NearSmooth f x) (hc : 0 < c) (e : c ≤ ‖f x‖) :
    jetBound (invB A c n) x n (fun y => (f y)⁻¹) := by
  have ne := norm_pos_iff.mp (hc.trans_le e)
  have ai := a.inv ne
  have z : ‖(f x)⁻¹‖ ≤ c⁻¹ := by rw [norm_inv]; simpa using one_div_le_one_div_of_le hc e
  induction n with
  | zero => exact z
  | succ n ih =>
    have t := ih h.down
    rw [jetBound] at h
    rw [jetBound,invB]
    refine ⟨le_max_of_le_left z, fun j => ?_⟩
    apply jetBound.mono _ (le_max_right _ _)
    have p := ai.mul (a.D j)
    apply ((((t.mul (h.2 j) ai (a.D j)).mul t p ai).neg (p.mul ai))).congr
    filter_upwards [a,a.atPt.continuousAt.eventually_ne ne] with y q r
    exact congrArg (fun l : Space d →L[ℝ] ℂ => l (Pi.single j 1))
      (((hasFDerivAt_inv' r).comp y (q.differentiableAt (by simp)).hasFDerivAt).fderiv)

private lemma jetBound.sum (u : Fin d → Space d → ℂ)
    (a : ∀ j, NearSmooth (u j) x) (h : ∀ j, jetBound A x n (u j)) (s : Finset (Fin d)) :
    jetBound (∑ _j ∈ s, A) x n (fun y => ∑ j ∈ s, u j y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    clear h
    induction n with
    | zero => simp [jetBound]
    | succ n ih =>
      rw [jetBound]
      refine ⟨by simp,fun j => ?_⟩
      apply ih.congr
      exact Eventually.of_forall fun y => by simp [partialD]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    apply (h j).add ih (a j)
    filter_upwards [eventually_all.mpr a] with y p using ContDiffAt.sum fun i _ => p i

private lemma NearSmooth.transp (a : NearSmooth f x) (b : NearSmooth g x)
    (e : 0 < energy f x) : NearSmooth (T f g) x := by
  have h := NearSmooth.sum _ fun j => ((a.vec e j).mul b).D j
  filter_upwards [h] with y hy using hy.neg

private lemma estimate (d n : ℕ) (c B A : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ a : Space d → ℂ) (x : Space d),
      NearSmooth φ x → NearSmooth a x → c ^ 2 ≤ energy φ x →
      (∀ j, jetBound B x n (partialD j φ)) →
      jetBound A x n a → ‖(T φ)^[n] a x‖ ≤ C := by
  induction n generalizing A with
  | zero =>
    exact ⟨max 0 A,le_max_left _ _,fun _ _ _ _ _ _ _ h => h.val.trans (le_max_right _ _)⟩
  | succ n ih =>
    let E := ∑ _j : Fin d, prodB B B (n+1)
    let W := prodB B (invB E (c^2) (n+1)) (n+1)
    let R := ∑ _j : Fin d, prodB W A (n+1)
    obtain ⟨C,hC,H⟩ := ih R
    refine ⟨C,hC,?_⟩
    intro φ a x p q e u v
    have hc2 := pow_pos hc 2
    have he := hc2.trans_le e
    rw [Function.iterate_succ_apply]
    apply H φ _ x p (p.transp q he) e (fun j => (u j).down)
    have en : jetBound E x (n+1) (fun y => (energy φ y : ℂ)) := by
      rw [energy_eq]
      exact jetBound.sum _ (fun j => (p.D j).mul (p.D j).cj)
        (fun j => (u j).mul ((u j).cj (p.D j)) (p.D j) (p.D j).cj) _
    have w : ∀ j, jetBound W x (n+1) (V φ j) := by
      intro j
      exact ((u j).cj (p.D j)).mul (en.inv p.energyC hc2 (by
        simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]; exact e))
        (p.D j).cj (p.energyC.inv (Complex.ofReal_ne_zero.mpr he.ne'))
    have t (j : Fin d) := (p.vec he j).mul q
    apply jetBound.neg (jetBound.sum _ (fun j => (t j).D j) _ _)
      (NearSmooth.sum _ fun j => (t j).D j)
    intro j
    have b := (w j).mul v (p.vec he j) q
    rw [jetBound] at b
    exact b.2 j

theorem bound :
  ∀ (d n : ℕ) (c B : ℝ), 0 < c → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (φ a : Space d → ℂ) (x : Space d), NearSmooth φ x → NearSmooth a x →
      c ^ 2 ≤ energy φ x → (∀ j, jetBound B x n (partialD j φ)) →
      jetBound B x n a → ‖(T φ)^[n] a x‖ ≤ C := fun d n c B hc => estimate d n c B B hc

variable {K : Set (Space d)}

private structure TestOn (K : Set (Space d)) (f : Space d → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : tsupport f ⊆ K

private lemma TestOn.near (a : TestOn K f) (x : Space d) : NearSmooth f x :=
  Eventually.of_forall fun _ => a.smooth.contDiffAt

private lemma TestOn.off (a : TestOn K f) (h : x ∉ K) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (mt (@a.supp x) h)

private lemma TestOn.create (h : ∀ x ∈ K, NearSmooth f x)
    (k : ∀ x ∉ K, f =ᶠ[𝓝 x] 0) : TestOn K f := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases e : y ∈ K
    · exact (h y e).atPt
    · exact contDiffAt_const.congr_of_eventuallyEq (k y e)
  · intro y hy
    by_contra e
    exact notMem_tsupport_iff_eventuallyEq.mpr (k y e) hy

private lemma TestOn.mul (a : TestOn K g) (b : ∀ x ∈ K, NearSmooth f x) :
    TestOn K (fun y => f y * g y) := by
  apply TestOn.create fun y e => (b y e).mul (a.near y)
  intro y e
  filter_upwards [a.off e] with z hz
  simp [show g z = 0 from hz]

private lemma TestOn.D (a : TestOn K f) (j : Fin d) : TestOn K (partialD j f) := by
  apply TestOn.create fun y _ => (a.near y).D j
  intro y e
  filter_upwards [(a.off e).fderiv (𝕜 := ℝ)] with z hz
  simp [partialD,hz]

private lemma TestOn.int (a : TestOn K f) (k : IsCompact K) : Integrable f := by
  exact a.smooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact k (subset_tsupport f |>.trans a.supp))

private lemma TestOn.step (a : TestOn K g)
    (p : ∀ x ∈ K, NearSmooth f x ∧ 0 < energy f x) : TestOn K (T f g) := by
  apply TestOn.create fun y e => (p y e).1.transp (a.near y) (p y e).2
  intro y e
  have h (j : Fin d) := ((a.mul (f := V f j) fun z hz =>
    (p z hz).1.vec (p z hz).2 j).D j).off e
  filter_upwards [eventually_all.mpr h] with z hz
  exact neg_eq_zero.mpr (Finset.sum_eq_zero fun j _ => hz j)

private lemma contraction (a : TestOn K g)
    (p : ∀ x ∈ K, NearSmooth f x ∧ 0 < energy f x) (z : ℂ) (y : Space d) :
    (∑ j, partialD j (fun w => Complex.exp (z * f w)) y * (V f j y * g y)) =
      z * (Complex.exp (z * f y) * g y) := by
  by_cases e : y ∈ K
  · obtain ⟨h,r⟩ := p y e
    have m := ((h.atPt.differentiableAt (by simp)).hasFDerivAt.const_mul z).cexp
    calc
      _ = (∑ j, partialD j f y * conj (partialD j f y)) *
          ((energy f y : ℂ)⁻¹ * (z * (Complex.exp (z * f y) * g y))) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [partialD, V, m.fderiv, smul_apply, smul_eq_mul]
        ring
      _ = _ := by
        rw [← congrFun (energy_eq f) y, ← mul_assoc, mul_inv_cancel₀
          (Complex.ofReal_ne_zero.mpr r.ne'), one_mul]
  · simp [show g y = 0 from (a.off e).eq_of_nhds]

private lemma integrateStep (a : TestOn K g) (k : IsCompact K)
    (p : ∀ x ∈ K, NearSmooth f x ∧ 0 < energy f x) (z : ℂ) :
    (∫ y, Complex.exp (z * f y) * T f g y) =
      z * ∫ y, Complex.exp (z * f y) * g y := by
  let E := fun y => Complex.exp (z * f y)
  let u := fun j y => V f j y * g y
  have h (y) (e : y ∈ K) : NearSmooth E y := by
    filter_upwards [(p y e).1] with w hw using (contDiffAt_const.mul hw).cexp
  have b (j) : TestOn K (u j) :=
    a.mul fun y e => (p y e).1.vec (p y e).2 j
  have l (j) : Integrable (fun y => E y * partialD j (u j) y) :=
    (((b j).D j).mul h).int k
  have r (j) : Integrable (fun y => partialD j E y * u j y) :=
    ((b j).mul (f := partialD j E) fun y e => (h y e).D j).int k
  have ibp (j) : (∫ y, E y * partialD j (u j) y) = -∫ y, partialD j E y * u j y :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := E) (g := u j) (v := Pi.single j 1) (r j) (l j) (((b j).mul h).int k)
      (fun y e => (h y ((b j).supp e)).atPt.differentiableAt (by simp))
      (fun y _ => ((b j).near y).atPt.differentiableAt (by simp))
  change (∫ y, E y * -∑ j, partialD j (u j) y) = z * ∫ y, E y * g y
  simp only [mul_neg,Finset.mul_sum,integral_neg]
  rw [integral_finsetSum _ (fun j _ => l j)]
  simp only [ibp,Finset.sum_neg_distrib,neg_neg]
  rw [← integral_finsetSum _ (fun j _ => r j), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (contraction a p z))

theorem transport :
  ∀ {d : ℕ} (φ a : Space d → ℂ), ContDiff ℝ ∞ a → HasCompactSupport a →
    (∀ x ∈ tsupport a, NearSmooth φ x ∧ 0 < energy φ x) →
    ∀ n : ℕ, ContDiff ℝ ∞ ((T φ)^[n] a) ∧ tsupport ((T φ)^[n] a) ⊆ tsupport a ∧
    ∀ r : ℝ, 0 < r →
      (∫ x, Complex.exp (Complex.I * r * φ x) * a x) =
      ((Complex.I * r) ^ n)⁻¹ *
        ∫ x, Complex.exp (Complex.I * r * φ x) * (T φ)^[n] a x := by
  intro d φ a ha k p n
  induction n with
  | zero => exact ⟨ha,Set.Subset.rfl,fun r _ => by simp⟩
  | succ n ih =>
    have b : TestOn (tsupport a) ((T φ)^[n] a) := ⟨ih.1,ih.2.1⟩
    rw [Function.iterate_succ_apply']
    refine ⟨(b.step p).smooth,(b.step p).supp,?_⟩
    intro r hr
    have ne := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
    rw [ih.2.2 r hr, integrateStep b k p, pow_succ', mul_inv_rev, mul_assoc,
      inv_mul_cancel_left₀ ne]

end JointExpansions.AN15.Transport
