import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HarmonicAlgebra
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open MvPolynomial JointExpansions.AN19
namespace JointExpansions.AN16.HarmonicAlgebra
set_option maxHeartbeats 800000
local notation "Y" => MvPolynomial.X

private lemma scale_eval {l : ℕ} {p : Poly3} (hp : p.IsHomogeneous l)
    (c : ℂ) (x : Fin 3 → ℂ) :
    eval (fun i => c * x i) p = c^l * eval x p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have e : ∑ i, d i = l := by
    rw [← Finsupp.degree_eq_sum]
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hd)
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem restrictionInjective : Expected.restrictionInjective := by
  intro l p hp q hq h
  let f : ℕ → ℂ := fun n => ((n : ℝ) + 1 : ℝ)
  have hf : Function.Injective f := by
    intro i j e
    simpa [f] using e
  apply MvPolynomial.funext_set (fun _ => Set.range f)
    (fun _ => Set.infinite_range_of_injective hf)
  intro z hz
  choose n hn using fun i => hz i (Set.mem_univ i)
  let y : E 3 := WithLp.toLp 2 (fun i => (n i : ℝ) + 1)
  have hy : y ≠ 0 := by
    intro e
    have e' : (n 0 : ℝ) + 1 = 0 := congrArg (fun v : E 3 => v 0) e
    exact (by positivity : (n 0 : ℝ) + 1 ≠ 0) e'
  let x : Direction 3 := ⟨NormedSpace.normalize y,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hy)⟩
  have ez : z = fun i => (‖y‖ : ℂ) * (x.val i : ℂ) := by
    funext i
    rw [← hn i, ← Complex.ofReal_mul]
    change ((y i : ℝ) : ℂ) = _
    congr 1
    change y i = (‖y‖ • NormedSpace.normalize y) i
    rw [NormedSpace.norm_smul_normalize]
  rw [ez, scale_eval (mem_homogeneousSubmodule _ _ |>.mp hp),
    scale_eval (mem_homogeneousSubmodule _ _ |>.mp hq)]
  exact congrArg ((‖y‖ : ℂ)^l * ·) (congrFun h x)

private lemma rad_hom : radiusSq.IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℂ i).pow 2

private lemma rad_deriv (i : Fin 3) : pderiv i radiusSq = 2 * Y i := by
  simp [radiusSq, Pi.single_apply, mul_ite]

private lemma lap_apply (p : Poly3) :
    polyLaplacian p = ∑ i, pderiv i (pderiv i p) := by
  simp [polyLaplacian, LinearMap.sum_apply]

private lemma lap_mul {n : ℕ} {p : Poly3} (hp : p.IsHomogeneous n) :
    polyLaplacian (radiusSq * p) = (6 + 4 * (n : Poly3)) * p + radiusSq * polyLaplacian p := by
  have e (i : Fin 3) : pderiv i (pderiv i (radiusSq * p)) =
      2 * p + 4 * (Y i * pderiv i p) + radiusSq * pderiv i (pderiv i p) := by
    simp only [pderiv_mul, rad_deriv, map_add, pderiv_X_self, show (2 : Poly3) = 1+1 by norm_num,
      pderiv_one]
    ring
  rw [lap_apply, lap_apply]
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_X_mul_pderiv,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

private def factor (a b : ℕ) : ℂ := 2 * (a : ℂ) * (2 * b + 2 * a + 1)

private lemma factor_ne (a b : ℕ) : factor (a+1) b ≠ 0 := by
  unfold factor
  norm_cast

private lemma radial (a b : ℕ) (H : Poly3) (h : H ∈ harmonicPolys b) :
    polyLaplacian (radiusSq ^ (a+1) * H) =
      factor (a+1) b • (radiusSq ^ a * H) := by
  have hh : H.IsHomogeneous b := h.1
  have hz : polyLaplacian H = 0 := h.2
  induction a with
  | zero =>
    rw [pow_one, lap_mul hh, hz, pow_zero, MvPolynomial.smul_eq_C_mul]
    simp [factor, map_ofNat]
    left; ring
  | succ a ih =>
    rw [pow_succ' _ (a.succ), mul_assoc, lap_mul ((rad_hom.pow _).mul hh), ih,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, pow_succ]
    simp [factor, map_ofNat]
    ring

theorem laplacianRadial : Expected.laplacianRadial := by
  rintro (_|a) b ha H h
  · omega
  exact radial a b H h

private lemma low {n : ℕ} (hn : n < 2) {p : Poly3} (hp : p.IsHomogeneous n) :
    polyLaplacian p = 0 := by
  rw [lap_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h : (pderiv i p).totalDegree ≤ n-1 := hp.pderiv.totalDegree_le
  rw [totalDegree_eq_zero_iff_eq_C.mp (show (pderiv i p).totalDegree = 0 by omega), pderiv_C]

private lemma lower {n : ℕ} {p : Poly3} (hp : p.IsHomogeneous (n+2)) :
    (polyLaplacian p).IsHomogeneous n := by
  rw [lap_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ => hp.pderiv.pderiv

private def Valid (n : ℕ) (H : ℕ → Poly3) : Prop :=
  (∀ a, H a ∈ harmonicPolys (n - 2*a)) ∧ (∀ a, n / 2 < a → H a = 0)

private def assemble (n : ℕ) (H : ℕ → Poly3) :=
  ∑ a ∈ Finset.range (n / 2 + 1), radiusSq ^ a * H a

private lemma assemble_hom {n : ℕ} {H : ℕ → Poly3} (h : Valid n H) :
    (assemble n H).IsHomogeneous n := by
  apply IsHomogeneous.sum
  intro a ha
  rw [Finset.mem_range] at ha
  have ha' : (H a).IsHomogeneous (n - 2*a) := (h.1 a).1
  simpa only [Nat.add_sub_of_le (show 2*a ≤ n by omega)] using (rad_hom.pow a).mul ha'

private lemma split_sum (n : ℕ) (H : ℕ → Poly3) :
    assemble (n+2) H = H 0 + ∑ a ∈ Finset.range (n/2+1), radiusSq^(a+1) * H (a+1) := by
  unfold assemble
  rw [show (n+2)/2 = n/2+1 by omega, Finset.sum_range_succ', pow_zero, one_mul, add_comm]

private def down (n : ℕ) (H : ℕ → Poly3) (a : ℕ) :=
  factor (a+1) (n-2*a) • H (a+1)

private lemma shifted {n : ℕ} {H : ℕ → Poly3} (h : Valid (n+2) H) (a : ℕ) :
    H (a+1) ∈ harmonicPolys (n-2*a) := by
  simpa only [show n+2-2*(a+1) = n-2*a by omega] using h.1 (a+1)

private lemma descend {n : ℕ} {H : ℕ → Poly3} (h : Valid (n+2) H) :
    Valid n (down n H) ∧ polyLaplacian (assemble (n+2) H) = assemble n (down n H) := by
  refine ⟨⟨fun a => Submodule.smul_mem _ _ (shifted h a), ?_⟩, ?_⟩
  · intro a ha
    rw [down, h.2 _ (by omega), smul_zero]
  · rw [split_sum, map_add, show polyLaplacian (H 0) = 0 from (h.1 0).2, zero_add, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [radial _ _ _ (shifted h a), down, mul_smul_comm]

private def liftTerms (n : ℕ) (H : ℕ → Poly3) (p : Poly3) : ℕ → Poly3
  | 0 => p
  | a+1 => (factor (a+1) (n-2*a))⁻¹ • H a

private lemma lift_valid {n : ℕ} {H : ℕ → Poly3} (h : Valid n H)
    {p : Poly3} (hp : p ∈ harmonicPolys (n+2)) : Valid (n+2) (liftTerms n H p) := by
  constructor
  · rintro (_|a)
    · simpa [liftTerms] using hp
    · rw [show n+2-2*(a+1) = n-2*a by omega, liftTerms]
      exact Submodule.smul_mem _ _ (h.1 a)
  · rintro (_|a) ha
    · omega
    rw [liftTerms, h.2 _ (by omega), smul_zero]

private lemma down_lift (n : ℕ) (H : ℕ → Poly3) (p : Poly3) :
    down n (liftTerms n H p) = H := by
  funext a
  rw [down, liftTerms, smul_inv_smul₀ (factor_ne _ _)]

private lemma lift_exists {n : ℕ} {H : ℕ → Poly3} (h : Valid n H) :
    ∃ q : Poly3, q.IsHomogeneous (n+2) ∧ polyLaplacian q = assemble n H := by
  have hv := lift_valid h ((harmonicPolys (n+2)).zero_mem)
  exact ⟨_, assemble_hom hv, (descend hv).2.trans (by rw [down_lift])⟩

private lemma exists_terms (n : ℕ) (p : Poly3) (hp : p.IsHomogeneous n) :
    ∃ H, Valid n H ∧ p = assemble n H := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : n < 2
    · refine ⟨fun a => if a = 0 then p else 0, ⟨?_, ?_⟩, ?_⟩
      · intro a
        dsimp only
        split
        · subst a
          simpa using (show p ∈ harmonicPolys n from ⟨hp, low hn hp⟩)
        exact Submodule.zero_mem _
      · intro a ha
        simp [show a ≠ 0 by omega]
      simp [assemble, show n/2 = 0 by omega]
    obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    obtain ⟨H,hH,e⟩ := ih m (by omega) _ (lower hp)
    let q := assemble (m+2) (liftTerms m H 0)
    have hv := lift_valid hH ((harmonicPolys (m+2)).zero_mem)
    have hr : p-q ∈ harmonicPolys (m+2) := by
      refine ⟨hp.sub (assemble_hom hv), LinearMap.mem_ker.mpr ?_⟩
      unfold q
      rw [map_sub, (descend hv).2, down_lift, e, sub_self]
    refine ⟨_, lift_valid hH hr, ?_⟩
    rw [split_sum]
    change p = p-q + ∑ a ∈ Finset.range (m/2+1), radiusSq^(a+1) * liftTerms m H 0 (a+1)
    have eq : q = ∑ a ∈ Finset.range (m/2+1), radiusSq^(a+1) * liftTerms m H 0 (a+1) := by
      unfold q
      rw [split_sum, liftTerms, zero_add]
    rw [← eq, sub_add_cancel]

private lemma unique_terms (n : ℕ) {H G : ℕ → Poly3} (h : Valid n H) (g : Valid n G)
    (e : assemble n H = assemble n G) : H = G := by
  induction n using Nat.strong_induction_on generalizing H G with
  | h n ih =>
    by_cases hn : n < 2
    · funext a
      by_cases ha : a = 0
      · subst a
        simpa [assemble, show n/2 = 0 by omega] using e
      rw [h.2 a (by omega), g.2 a (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    have ed := ih m (by omega) (descend h).1 (descend g).1
      ((descend h).2.symm.trans ((congrArg polyLaplacian e).trans (descend g).2))
    have es (a : ℕ) : H (a+1) = G (a+1) :=
      smul_right_injective _ (factor_ne (a := a) (b := m-2*a)) (congrFun ed a)
    funext a
    cases a with
    | succ a => exact es a
    | zero =>
      rw [split_sum, split_sum] at e
      simp_rw [es] at e
      exact add_right_cancel e

theorem harmonicDecomposition : Expected.harmonicDecomposition := by
  intro n p hp
  obtain ⟨H,h,e⟩ := exists_terms n p hp
  exact ⟨H, ⟨h.1,h.2,e⟩, fun G g => unique_terms n ⟨g.1,g.2.1⟩ h (g.2.2.symm.trans e)⟩

local notation "P" => homogeneousSubmodule (Fin 3) ℂ

private lemma count (n : ℕ) : Module.finrank ℂ (P n) = (n+2).choose 2 := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let s := (Finset.univ : Finset (Fin 3)).finsuppAntidiag n
  have hs : {d : Fin 3 →₀ ℕ | d.degree = n} = (↑s : Set (Fin 3 →₀ ℕ)) := by
    ext d
    simp [s, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [hs]
  change Module.finrank ℂ (AddMonoidAlgebra.supported ℂ ℂ (↑s : Set (Fin 3 →₀ ℕ))) = _
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ) (↑s : Set (Fin 3 →₀ ℕ))).finrank_eq,
    Module.finrank_finsupp, Module.finrank_self, mul_one]
  refine (Fintype.card_coe s).trans ?_
  rw [
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 3+n-1 = n+2 by omega, Nat.choose_symm_add]

private lemma range_lap (n : ℕ) :
    LinearMap.range (polyLaplacian.domRestrict (P (n+2))) = P n := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    exact lower (n := n) (p := p.val) p.property
  intro p hp
  obtain ⟨H,hH,e⟩ := exists_terms n p hp
  obtain ⟨q,hq,eq⟩ := lift_exists hH
  exact ⟨⟨q,hq⟩,eq.trans e.symm⟩

lemma harmonicPolys_finrank (n : ℕ) : Module.finrank ℂ (harmonicPolys n) = 2*n+1 := by
  by_cases hn : n < 2
  · have he : harmonicPolys n = P n :=
      inf_eq_left.mpr fun p hp => LinearMap.mem_ker.mpr (low hn hp)
    rw [he, count]
    interval_cases n <;> decide
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  let : Module.Finite ℂ (P (m+2)) := Module.Finite.iff_fg.mpr
    (homogeneousSubmodule_fg _ _ _)
  have e := (polyLaplacian.domRestrict (P (m+2))).finrank_range_add_finrank_ker
  rw [range_lap, LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective _ (P (m+2)).subtype_injective
      ((LinearMap.ker polyLaplacian).comap (P (m+2)).subtype)).finrank_eq,
    Submodule.map_comap_subtype, count, count] at e
  change (m+2).choose 2 + Module.finrank ℂ (harmonicPolys (m+2)) = _ at e
  rw [Nat.choose_succ_succ (m+2+1) 1, Nat.choose_succ_succ (m+2) 1,
    Nat.choose_one_right, Nat.choose_one_right] at e
  norm_num only [Nat.succ_eq_add_one, Nat.reduceAdd] at e
  omega

theorem harmonicDimension : Expected.harmonicDimension := by
  intro n
  rw [sphericalHarmonics, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj, harmonicPolys_finrank]
  intro p q e
  exact Subtype.ext (restrictionInjective n p.property.1 q.property.1 e)

private lemma rad_one (x : Direction 3) :
    eval (fun i => (x.val i : ℂ)) radiusSq = 1 := by
  have e := EuclideanSpace.norm_sq_eq x.val
  rw [mem_sphere_zero_iff_norm.mp x.property] at e
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at e
  simpa [radiusSq] using congrArg Complex.ofReal e.symm

private lemma restrict_term (a : ℕ) (p : Poly3) :
    sphereRestriction (radiusSq^a * p) = sphereRestriction p := by
  funext x
  change eval (fun i => (x.val i : ℂ)) _ = eval (fun i => (x.val i : ℂ)) p
  rw [map_mul, map_pow, rad_one, one_pow, one_mul]

theorem restrictionSpan : Expected.restrictionSpan := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    rw [← sum_homogeneousComponent p, map_sum]
    apply Submodule.sum_mem
    intro n _
    obtain ⟨H,h,e⟩ := exists_terms n _ (homogeneousComponent_isHomogeneous n p)
    rw [e, assemble, map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [restrict_term]
    exact (le_iSup sphericalHarmonics (n-2*a) : sphericalHarmonics (n-2*a) ≤ _)
      (show sphereRestriction (H a) ∈ sphericalHarmonics (n-2*a) from ⟨_,h.1 a,rfl⟩)
  · apply iSup_le
    intro n
    rintro _ ⟨p,_,rfl⟩
    exact ⟨p,rfl⟩

end JointExpansions.AN16.HarmonicAlgebra
