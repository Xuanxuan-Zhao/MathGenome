import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.Mobius
import Mathlib.RingTheory.EuclideanDomain
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter Polynomial
open DiskSpec (S SphereHolomorphicOn)
open scoped BigOperators Topology
open D12Complex (sphereInfty finiteCoordinate infinityCoordinate
  SphereCoordinate sphereCoordinate)
open D12Complex.RationalInfinity (extension)
open D12Complex.RationalDegree (Nonconstant localMultiplicity sourceFunction sourceCenter)
open D12Complex.LocalQuotientsArithmetic (fill fill_congr)

private theorem rat_reduced_fraction {d : ℕ} (r : Rat d) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ IsCoprime P Q ∧
      max P.natDegree Q.natDegree = d ∧ r.val = extension P Q := by
  obtain ⟨hd, M, heq⟩ := r.property
  obtain ⟨hQ, hc, hdeg⟩ := (admissible_iff_dehomogenize hd M.val).mp M.property
  exact ⟨_, _, hQ, hc, hdeg, heq.trans (evalHomogeneousPair_eq_extension hd M)⟩

private theorem reduced_nonconstant {P Q : Polynomial ℂ}
    (hc : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree) : Nonconstant P Q := by
  intro c he
  have hunit : IsUnit Q :=
    hc.isRelPrime (he ▸ dvd_mul_left _ _) dvd_rfl
  have hq := natDegree_eq_zero_of_isUnit hunit
  have hp : P.natDegree = 0 := by
    rw [he]
    exact Nat.eq_zero_of_le_zero (by simpa [hq] using (natDegree_mul_le (p := C c) (q := Q)))
  simp [hp, hq] at hd

theorem rat_holomorphic : MapsSpec.rat_holomorphic_type := by
  intro d r
  obtain ⟨P, Q, hQ, _, _, he⟩ := rat_reduced_fraction r
  rw [he]
  exact (Germs.sphere_scalar_bridge univ _ isOpen_univ isConnected_univ).mpr
    (Or.inl (D12Complex.RationalInfinity.meromorphic_extension P Q hQ).1)

theorem rat_nonconstant : MapsSpec.rat_nonconstant_type := by
  intro d r
  obtain ⟨P, Q, hQ, hc, hdeg, he⟩ := rat_reduced_fraction r
  rw [he]
  exact (D12Complex.RationalDegree.nonconstant_iff P Q hQ hc.isRelPrime).mp
    (reduced_nonconstant hc (hdeg ▸ r.property.1))

private theorem extension_cancel (P Q G : Polynomial ℂ) (hG : G ≠ 0) :
    extension (G * P) (G * Q) = extension P Q := by
  have he (z : ℂ) (hz : G.eval z ≠ 0) :
      (G * P).eval z / (G * Q).eval z = P.eval z / Q.eval z := by
    simp only [eval_mul]
    exact mul_div_mul_left _ _ hz
  have hfinite (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, G.eval w ≠ 0 :=
    (eventually_eval_ne_zero_cofinite hG).filter_mono (nhdsNE_le_cofinite z)
  have hinfty : ∀ᶠ w : ℂ in 𝓝[≠] 0, G.eval w⁻¹ ≠ 0 :=
    (tendsto_inv₀_nhdsNE_zero.mono_right
      (Metric.cobounded_eq_cocompact.trans_le cocompact_le_cofinite)).eventually
      (eventually_eval_ne_zero_cofinite hG)
  funext p
  induction p using OnePoint.rec with
  | infty =>
    change fill (fun w => (G * P).eval w⁻¹ / (G * Q).eval w⁻¹) 0 =
      fill (fun w => P.eval w⁻¹ / Q.eval w⁻¹) 0
    exact fill_congr _ _ _ (hinfty.mono fun w hw => he w⁻¹ hw)
  | coe z =>
    change fill (fun w => (G * P).eval w / (G * Q).eval w) z =
      fill (fun w => P.eval w / Q.eval w) z
    exact fill_congr _ _ _ ((hfinite z).mono he)

private theorem extension_reduced (P Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ∃ U V : Polynomial ℂ, V ≠ 0 ∧ IsCoprime U V ∧ extension P Q = extension U V := by
  classical
  let := EuclideanDomain.gcdMonoid (Polynomial ℂ)
  let G := GCDMonoid.gcd P Q
  have hG : G ≠ 0 := gcd_ne_zero_of_right hQ
  refine ⟨P / G, Q / G, right_div_gcd_ne_zero hQ, isCoprime_div_gcd_div_gcd hQ, ?_⟩
  have hP' : G * (P / G) = P := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left P Q)
  have hQ' : G * (Q / G) = Q := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_right P Q)
  simpa only [hP', hQ'] using extension_cancel (P / G) (Q / G) G hG

theorem rational_iff : MapsSpec.rational_iff_type := by
  intro f
  constructor
  · rintro ⟨d, r, rfl⟩
    exact ⟨rat_holomorphic r, rat_nonconstant r⟩
  · rintro ⟨hf, hn⟩
    have hs : D12Complex.ScalarMeromorphicOnSphere univ f := by
      rcases (Germs.sphere_scalar_bridge univ f isOpen_univ isConnected_univ).mp hf with h | h
      · exact h
      · exact (hn ⟨sphereInfty, funext fun p => h (mem_univ p)⟩).elim
    obtain ⟨P, Q, hQ, hfin, hinf⟩ := D12Complex.SphereRationality.rationality f hs
    have he : f = extension P Q := by
      funext p
      induction p using OnePoint.rec with
      | infty => exact hinf
      | coe z => exact hfin z
    obtain ⟨U, V, hV, hc, hUV⟩ := extension_reduced P Q hQ
    let d := max U.natDegree V.natDegree
    have hd : 1 ≤ d := by
      by_contra! ht
      have hu : U.natDegree = 0 := by dsimp [d] at ht; omega
      have hv : V.natDegree = 0 := by dsimp [d] at ht; omega
      have hn' := (D12Complex.RationalDegree.nonconstant_iff U V hV hc.isRelPrime).mpr
        (fun ⟨c, h⟩ => hn ⟨c, he.trans (hUV.trans h)⟩)
      apply hn' (U.coeff 0 / V.coeff 0)
      have hv' : V.coeff 0 ≠ 0 := by
        intro hz
        exact hV (by rw [eq_C_of_natDegree_eq_zero hv, hz, map_zero])
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hu]
      conv_rhs => arg 2; rw [eq_C_of_natDegree_eq_zero hv]
      rw [← map_mul, div_mul_cancel₀ _ hv']
    let A : HomogeneousPair d := (homogenize d U, homogenize d V)
    have hA₁ : dehomogenize A.1 = U := dehomogenize_homogenize d U (le_max_left _ _)
    have hA₂ : dehomogenize A.2 = V := dehomogenize_homogenize d V (le_max_right _ _)
    have hA : IsAdmissible A := (admissible_iff_dehomogenize hd A).mpr
      (by rw [hA₁, hA₂]; exact ⟨hV, hc, rfl⟩)
    let M : AdmissiblePair d := ⟨A, hA⟩
    refine ⟨d, representedRat hd M, ?_⟩
    change RatdefsSpec.evalHomogeneousPair M = f
    rw [evalHomogeneousPair_eq_extension hd M]
    change extension (dehomogenize A.1) (dehomogenize A.2) = f
    rw [hA₁, hA₂, he, hUV]

theorem rat_degree_unique : MapsSpec.rat_degree_unique_type := by
  intro d e r s h
  obtain ⟨hd, M, hM⟩ := r.property
  obtain ⟨he, N, hN⟩ := s.property
  exact (admissiblePair_unique hd he M N (hM.symm.trans (h.trans hN))).choose

theorem rat_fibers_finite : MapsSpec.rat_fibers_finite_type := by
  intro d r y
  obtain ⟨P, Q, hQ, hc, hdeg, he⟩ := rat_reduced_fraction r
  rw [he]
  exact D12Complex.RationalDegree.fibers_finite P Q hQ hc.isRelPrime
    (reduced_nonconstant hc (hdeg ▸ r.property.1)) y

theorem rat_comp : MapsSpec.rat_comp_type := by
  intro d e r s
  obtain ⟨hd, M, hM⟩ := r.property
  obtain ⟨he, N, hN⟩ := s.property
  obtain ⟨K, _, hK⟩ := admissiblePair_comp M N
  exact ⟨representedRat (Nat.mul_pos hd he) K, by
    change RatdefsSpec.evalHomogeneousPair K = _
    rw [hK, hM, hN]⟩

private theorem eval_linear_form (A : BinaryForm 1) (x y : ℂ) :
    RatdefsSpec.evalBinaryForm A x y = A 1 * x + A 0 * y := by
  simp [RatdefsSpec.evalBinaryForm, Fin.sum_univ_two, add_comm]

private def matrixOfPair (A : HomogeneousPair 1) : D12Complex.Mobius.Coefficients :=
  !![A.1 1, A.1 0; A.2 1, A.2 0]

private theorem pair_matrix_regular (A : AdmissiblePair 1) :
    D12Complex.Mobius.Regular (matrixOfPair A.val) := by
  change (matrixOfPair A.val).det ≠ 0
  rw [Matrix.det_fin_two]
  intro h
  let a := A.val.1 1
  let b := A.val.1 0
  let c := A.val.2 1
  let e := A.val.2 0
  change a * e - b * c = 0 at h
  have hnonzero (x y : ℂ) (hxy : (x, y) ≠ 0) :
      a * x + b * y ≠ 0 ∨ c * x + e * y ≠ 0 := by
    simpa only [eval_linear_form] using A.property x y hxy
  by_cases hab : (b, -a) = 0
  · have ha : a = 0 := neg_eq_zero.mp (congrArg Prod.snd hab)
    have hb : b = 0 := congrArg Prod.fst hab
    have hc : c ≠ 0 := by simpa [ha] using hnonzero 1 0 (by simp)
    have hpair : (e, -c) ≠ 0 := fun hh => hc (neg_eq_zero.mp (congrArg Prod.snd hh))
    have he : c * e + e * (-c) = 0 := by ring
    simpa only [ha, hb, zero_mul, add_zero, he, ne_self_iff_false, or_self] using hnonzero e (-c) hpair
  · have ha : a * b + b * (-a) = 0 := by ring
    have hc : c * b + e * (-a) = 0 := by linear_combination -h
    simpa only [ha, hc, ne_self_iff_false, or_self] using hnonzero b (-a) hab

private theorem eval_linear_pair (A : AdmissiblePair 1) :
    evalHomogeneousPair A = D12Complex.Mobius.mobiusMap (matrixOfPair A.val) := by
  funext p
  induction p using OnePoint.rec with
  | infty =>
    change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm A.val.1 1 0)
      (RatdefsSpec.evalBinaryForm A.val.2 1 0) = _
    simp [eval_linear_form, D12Complex.Mobius.mobiusMap, matrixOfPair,
      RatdefsSpec.projectivePoint, D12Complex.Mobius.spherePair]
  | coe z =>
    change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm A.val.1 z 1)
      (RatdefsSpec.evalBinaryForm A.val.2 z 1) = _
    simp [eval_linear_form, D12Complex.Mobius.mobiusMap, matrixOfPair,
      RatdefsSpec.projectivePoint, D12Complex.Mobius.spherePair]

theorem degree_one_iff_mobius : MapsSpec.degree_one_iff_mobius_type := by
  intro f
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨_, A, hA⟩ := r.property
    exact ⟨matrixOfPair A.val, pair_matrix_regular A, hA.trans (eval_linear_pair A)⟩
  · rintro ⟨M, hM, rfl⟩
    let A : HomogeneousPair 1 :=
      (fun i => M 0 (1 - i), fun i => M 1 (1 - i))
    have hA : IsAdmissible A := by
      intro x y hxy
      have hxy' : x ≠ 0 ∨ y ≠ 0 := by
        contrapose! hxy
        simp [hxy.1, hxy.2]
      simpa [A, eval_linear_form] using D12Complex.Mobius.image_pair_nonzero M hM x y hxy'
    let K : AdmissiblePair 1 := ⟨A, hA⟩
    refine ⟨representedRat (by decide) K, (eval_linear_pair K).trans ?_⟩
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private theorem rat_identity : ∃ r : Rat 1, r.val = id := by
  apply (degree_one_iff_mobius id).mpr
  exact ⟨1, by simp [D12Complex.Mobius.Regular], D12Complex.Mobius.mobiusMap_one.symm⟩

theorem rat_iterate : MapsSpec.rat_iterate_type := by
  intro d r n
  change ∃ t : Rat (d ^ n), t.val = r.val^[n]
  induction n with
  | zero => simpa using rat_identity
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    rw [pow_succ]
    obtain ⟨s, hs⟩ := rat_comp t r
    exact ⟨s, by rw [hs, ht, Function.iterate_succ]⟩

theorem rat_fixedPoints_finite : MapsSpec.rat_fixedPoints_finite_type := by
  intro d r hn
  by_contra! h
  obtain ⟨p, hp⟩ := h.exists_accPt_principal
  obtain ⟨i, hi⟩ := rat_identity
  have hf : GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ r.val := rat_holomorphic r
  have hg : GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ id :=
    hi ▸ rat_holomorphic i
  exact hn (funext fun x => Germs.identity hf hg isPreconnected_univ
    (subset_univ _) (mem_univ p) hp (fun _ hx => hx) (mem_univ x))

open private analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem order_toNat_of_analytic {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    ((meromorphicOrderAt f a).untopD 0).toNat = analyticOrderNatAt f a := by
  rw [hf.meromorphicOrderAt_eq]
  unfold analyticOrderNatAt
  cases analyticOrderAt f a with
  | top => rfl
  | coe n =>
    change (n : ℤ).toNat = n
    simp

private theorem inv_finiteCoordinate (p : S) : (finiteCoordinate p)⁻¹ = infinityCoordinate p := by
  induction p using OnePoint.rec <;> simp [finiteCoordinate, infinityCoordinate]

private theorem localMultiplicity_eq_degree {f : S → S}
    (hf : SphereHolomorphicOn univ f) (p : S) :
    localMultiplicity f (f p) p = localDegree f p := by
  let c := DegreeDefsSpec.degreeCoordinate p
  let d := DegreeDefsSpec.degreeCoordinate (f p)
  let k : ℂ → S := (sphereCoordinate c).symm
  let a := sphereCoordinate c p
  have hk : sourceFunction f p = fun z => finiteCoordinate (f (k z)) := by
    by_cases hp : p = sphereInfty <;>
      simp [sourceFunction, c, DegreeDefsSpec.degreeCoordinate, hp, k,
        sphereCoordinate, Function.comp_def]
    all_goals rfl
  have ha : sourceCenter p = a := by
    by_cases hp : p = sphereInfty <;>
      simp [sourceCenter, a, c, DegreeDefsSpec.degreeCoordinate, hp, sphereCoordinate]
    all_goals rfl
  have hhol : GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ f := hf
  have hcharts := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f).mp hhol).2
    p (mem_univ p)
  have hana : AnalyticAt ℂ (fun z => sphereCoordinate d (f (k z))) a :=
    analytic_germ.mp (hcharts.2 c d (Germs.chart_valid .sphere p)
      (Germs.chart_valid .sphere (f p)))
  change localMultiplicity f (f p) p =
    analyticOrderNatAt (fun z => sphereCoordinate d (f (k z)) - sphereCoordinate d (f p)) a
  unfold localMultiplicity
  rw [hk, ha]
  by_cases hp : f p = sphereInfty
  · have hd : d = .reciprocal := by simp [d, DegreeDefsSpec.degreeCoordinate, hp]
    have hzero : sphereCoordinate d (f p) = 0 := by rw [hd, hp]; rfl
    simp only [ite_eq_left hp, hzero, sub_zero]
    have untop_neg (b : WithTop ℤ) : -(b.untopD 0) = (-b).untopD 0 := by
      cases b <;> rfl
    rw [untop_neg, ← meromorphicOrderAt_inv]
    have heq : (fun z => finiteCoordinate (f (k z)))⁻¹ =
        (fun z => sphereCoordinate d (f (k z))) := by
      funext z
      rw [hd]
      exact inv_finiteCoordinate _
    rw [heq]
    exact order_toNat_of_analytic hana
  · have hd : d = .finite := by simp [d, DegreeDefsSpec.degreeCoordinate, hp]
    simp only [ite_eq_right hp]
    have hana' : AnalyticAt ℂ (fun z => finiteCoordinate (f (k z))) a := by
      rw [hd] at hana
      exact hana
    rw [hd]
    exact order_toNat_of_analytic (hana'.sub analyticAt_const)

theorem rat_localMultiplicity : MapsSpec.rat_localMultiplicity_type := by
  intro d r p
  exact localMultiplicity_eq_degree (rat_holomorphic r) p

theorem rat_fiber_total : MapsSpec.rat_fiber_total_type := by
  intro d r y
  classical
  obtain ⟨P, Q, hQ, hc, hdeg, he⟩ := rat_reduced_fraction r
  obtain ⟨A, hA, hsum⟩ := D12Complex.RationalDegree.fiber_total P Q hQ hc.isRelPrime
    (reduced_nonconstant hc (hdeg ▸ r.property.1)) y
  have hmem (p : S) : p ∈ A ↔ r.val p = y := by rw [he]; exact hA p
  refine ⟨A, hmem, ?_⟩
  refine Eq.trans ?_ (hsum.trans hdeg)
  apply Finset.sum_congr rfl
  intro p hp
  have hy : r.val p = y := (hmem p).mp hp
  change localDegree r.val p = localMultiplicity (extension P Q) y p
  rw [← he, ← hy]
  exact (rat_localMultiplicity r p).symm

theorem rat_surjective : MapsSpec.rat_surjective_type := by
  intro d r y
  classical
  obtain ⟨A, hA, hsum⟩ := rat_fiber_total r y
  have hne : A.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty] at hsum
    have hd := r.property.1
    omega
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, (hA p).mp hp⟩

theorem rat_localDegree_le : MapsSpec.rat_localDegree_le_type := by
  intro d r p
  classical
  obtain ⟨A, hA, hsum⟩ := rat_fiber_total r (r.val p)
  refine le_trans ?_ hsum.le
  exact Finset.single_le_sum (f := fun x => localDegree r.val x) (fun _ _ => Nat.zero_le _)
    ((hA p).mpr rfl)

private theorem rat_localDegree_eq_one_of_injective {d : ℕ} (r : Rat d)
    (hr : Function.Injective r.val) (p : S) : localDegree r.val p = 1 := by
  let c := GermSpec.chosenChart .sphere p
  let k := GermSpec.chosenChart .sphere (r.val p)
  have hf : GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ r.val :=
    rat_holomorphic r
  have hn : GermSpec.ComponentwiseNonconstant univ r.val := by
    intro x _ hx
    apply rat_nonconstant r
    refine ⟨r.val x, funext fun y => hx ?_⟩
    simp [connectedComponentIn_univ]
  have hc := Germs.chart_valid .sphere p
  have hk := Germs.chart_valid .sphere (r.val p)
  obtain ⟨ρ, W, φ, ψ, hρ, hpos, _, hW, _, _, _, _, hfib, _⟩ :=
    Germs.power_normal_form c k hf hn (mem_univ p) hc hk
  let z₀ := GermSpec.chart k (r.val p)
  let R := ρ ^ GermSpec.degree (M := .sphere) (N := .sphere) r.val p
  have hR : 0 < R := pow_pos hρ _
  let y := z₀ + ((R / 2 : ℝ) : ℂ)
  have hy : y ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, show dist y z₀ = R / 2 by
      simp [y, dist_eq_norm, hR.le]]
    linarith
  have hy' : y ≠ z₀ := by
    intro he
    have hz : ((R / 2 : ℝ) : ℂ) = 0 := add_left_cancel (he.trans (add_zero z₀).symm)
    exact (ne_of_gt (half_pos hR)) (Complex.ofReal_eq_zero.mp hz)
  obtain ⟨hfin, hcard⟩ := hfib y hy hy'
  have hle := (Set.ncard_le_one hfin).mpr (by
    intro a ha b hb
    apply (GermSpec.chart c).symm.injOn (hW ha.1).1 (hW hb.1).1
    apply hr
    apply (GermSpec.chart k).injOn (hW ha.1).2.2 (hW hb.1).2.2
    exact ha.2.trans hb.2.symm)
  rw [hcard] at hle
  exact Nat.le_antisymm hle hpos

theorem rat_bijective_iff : MapsSpec.rat_bijective_iff_type := by
  intro d r
  constructor
  · intro h
    classical
    obtain ⟨A, hA, hsum⟩ := rat_fiber_total r (r.val sphereInfty)
    have hsingleton : A = {sphereInfty} := by
      ext x
      simp only [Finset.mem_singleton, hA]
      exact h.1.eq_iff
    rw [hsingleton, Finset.sum_singleton] at hsum
    exact hsum.symm.trans (rat_localDegree_eq_one_of_injective r h.1 sphereInfty)
  · rintro rfl
    obtain ⟨M, hM, he⟩ := (degree_one_iff_mobius r.val).mp ⟨r, rfl⟩
    rw [he]
    exact D12Complex.Mobius.mobiusMap_bijective M hM


end YeChenII
