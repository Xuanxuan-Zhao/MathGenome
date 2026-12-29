import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonicBasis
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GHarmonics
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

noncomputable section
open MvPolynomial
namespace A056.Geometry.GHarmonicBasis
variable {n d : ℕ}
local notation "Poly" => MvPolynomial (Fin n) ℝ
local notation "L" => polynomialLaplacian n

private def radius (n : ℕ) : MvPolynomial (Fin n) ℝ := ∑ i, MvPolynomial.X i * MvPolynomial.X i

private lemma radius_hom : (radius n).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)

private lemma dr (i : Fin n) : pderiv i (radius n) = 2 * MvPolynomial.X i := by
  simp [radius, map_sum, Pi.single_apply, mul_ite,
    Finset.sum_add_distrib, two_mul]

private lemma lap (P : Poly) : L P = ∑ i, pderiv i (pderiv i P) := by
  simp [polynomialLaplacian, LinearMap.sum_apply]

private lemma lap_hom {P : Poly} (h : P.IsHomogeneous d) :
    (L P).IsHomogeneous (d - 2) := by
  rw [lap]
  exact IsHomogeneous.sum _ _ _ fun _ _ => h.pderiv.pderiv

private lemma lap_small {P : Poly} (h : P.IsHomogeneous d) (hd : d < 2) :
    L P = 0 := by
  rw [lap]
  apply Finset.sum_eq_zero
  intro i _
  have hi : (pderiv i P).IsHomogeneous 0 := by
    simpa [show d - 1 = 0 by omega] using h.pderiv (i := i)
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hi
  rw [hi, pderiv_C]

private lemma lap_radius {P : Poly} (h : P.IsHomogeneous d) :
    L (radius n * P) = radius n * L P + (2 * (n : ℝ) + 4 * d) • P := by
  have step (i : Fin n) : pderiv i (pderiv i (radius n * P)) =
      radius n * pderiv i (pderiv i P) + 2 • P + 4 • (MvPolynomial.X i * pderiv i P) := by
    simp only [pderiv_mul, map_add, dr, pderiv_X_self,
      show pderiv i (2 : Poly) = 0 by rw [show (2 : Poly) = 1 + 1 by ring, map_add, pderiv_one, zero_add],
      nsmul_eq_mul]
    ring
  rw [lap, lap]
  simp_rw [step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, h.sum_X_mul_pderiv]
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- Solve the shifted Laplacian equation by correcting the lower-degree Laplacian first. -/
private lemma solve (hn : 2 ≤ n) {P : Poly} (h : P.IsHomogeneous d)
    (a : ℝ) (ha : 0 ≤ a) :
    ∃ Q : Poly, Q.IsHomogeneous d ∧ L (radius n * Q) + a • Q = P := by
  induction d using Nat.strong_induction_on generalizing P a with
  | h d ih =>
    let b : ℝ := 2 * n + 4 * d + a
    have bn : b ≠ 0 := by
      unfold b
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α := ℝ) d]
    obtain ⟨T, ht, he⟩ : ∃ T : Poly, T.IsHomogeneous d ∧
        ∃ U : Poly, T = radius n * U ∧ L P - L T = b • U := by
      by_cases hd : d < 2
      · exact ⟨0, isHomogeneous_zero ..,
          0, by simp, by simp [lap_small h hd]⟩
      · obtain ⟨U, hu, eq⟩ := ih (d-2) (by omega) (lap_hom h) b (by unfold b; positivity)
        refine ⟨radius n * U, ?_, U, rfl, ?_⟩
        · simpa [show 2 + (d-2) = d by omega] using radius_hom.mul hu
        · exact sub_eq_iff_eq_add.mpr (by rw [add_comm, eq])
    obtain ⟨U, rfl, he⟩ := he
    have hq : (b⁻¹ • (P - radius n * U)).IsHomogeneous d :=
      (homogeneousSubmodule (Fin n) ℝ d).smul_mem _ (h.sub ht)
    refine ⟨_, hq, ?_⟩
    rw [lap_radius hq, add_assoc, ← add_smul, map_smul, map_sub, he,
      inv_smul_smul₀ bn, smul_inv_smul₀ bn, add_sub_cancel]

private lemma span_hom (hn : 2 ≤ n) {P : Poly} (h : P.IsHomogeneous d) :
    restrictPolynomial n P ∈ ⨆ l, sphericalHarmonics n l := by
  induction d using Nat.strong_induction_on generalizing P with
  | h d ih =>
    have mem (Q : Poly) (hq : Q.IsHomogeneous d) (hz : L Q = 0) :
        restrictPolynomial n Q ∈ ⨆ l, sphericalHarmonics n l :=
      (le_iSup (sphericalHarmonics n) d : sphericalHarmonics n d ≤ _)
        (Submodule.mem_map.mpr ⟨Q, ⟨hq, hz⟩, rfl⟩)
    by_cases hd : d < 2
    · exact mem _ h (lap_small h hd)
    obtain ⟨Q, hq, eq⟩ := solve hn (lap_hom h) 0 le_rfl
    simp only [zero_smul, add_zero] at eq
    have hr : (radius n * Q).IsHomogeneous d := by
      simpa [show 2 + (d-2) = d by omega] using radius_hom.mul hq
    have hh := mem _ (h.sub hr) (by rw [map_sub, eq, sub_self])
    have er : restrictPolynomial n (radius n * Q) = restrictPolynomial n Q := by
      funext u
      change aeval (fun i => u.val i) (radius n * Q) = aeval (fun i => u.val i) Q
      simp [radius, ← pow_two, ← EuclideanSpace.real_norm_sq_eq]
    rw [map_sub, er] at hh
    simpa using (⨆ l, sphericalHarmonics n l).add_mem hh (ih _ (by omega) hq)

theorem polynomial_mem : GHarmonicBasisSpec.polynomial_mem := by
  intro n hn P
  rw [← sum_homogeneousComponent P, map_sum]
  exact Submodule.sum_mem _ fun _ _ => span_hom hn (homogeneousComponent_isHomogeneous ..)

theorem uniform_density : GHarmonicBasisSpec.uniform_density := by
  intro n hn f hf ε hε
  let x : Fin n → C(UnitSphere n, ℝ) := fun i => ⟨fun u => u.val i, by fun_prop⟩
  let A : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(UnitSphere n, ℝ) := aeval x
  have sep : A.range.SeparatesPoints := by
    intro u v huv
    obtain ⟨i, hi⟩ : ∃ i, u.val i ≠ v.val i := by
      by_contra! he
      exact huv (Subtype.ext (PiLp.ext he))
    refine ⟨x i, ⟨x i, ⟨MvPolynomial.X i, ?_⟩, rfl⟩, hi⟩
    simp [A]
  obtain ⟨⟨g, P, rfl⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A.range sep f hf ε hε
  refine ⟨_, polynomial_mem hn P, fun u => ?_⟩
  have e : (ContinuousMap.evalAlgHom ℝ ℝ u).comp A =
      (aeval (fun i => u.val i) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ) := by
    ext i
    simp [A, x]
  have eq : A P u = restrictPolynomial n P u := DFunLike.congr_fun e P
  rw [abs_sub_comm, ← eq, ← Real.norm_eq_abs]
  exact hg u

theorem parity : GHarmonicBasisSpec.parity := by
  intro n _ l Y hy u
  obtain ⟨P,h,_,he⟩ := (mem_sphericalHarmonics_iff Y).mp hy
  rw [← he, ← he, ← P.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, h.degree_eq_sum_deg_support hm]
  change _ * (∏ i ∈ m.support, (-u.val i) ^ m i) = _ * (_ * ∏ i ∈ m.support, u.val i ^ m i)
  simp_rw [neg_eq_neg_one_mul (u.val _), mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  ring

theorem dimension : GHarmonicBasisSpec.dimension := by
  intro n hn l
  let v : Sym (Fin n) l → MvPolynomial (Fin n) ℝ :=
    fun s => monomial (Sym.equivNatSum _ _ s).val 1
  have incl : homogeneousSubmodule (Fin n) ℝ l ≤ Submodule.span ℝ (Set.range v) := by
    rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single]
    apply Submodule.span_mono
    rintro _ ⟨m, hm, rfl⟩
    have h : m.sum (fun _ => id) = l := by
      change m.degree = l at hm
      rwa [Finsupp.degree_apply] at hm
    refine ⟨(Sym.equivNatSum _ _).symm ⟨m,h⟩, ?_⟩
    simp [v, single_eq_monomial]
  let S := homogeneousSubmodule (Fin n) ℝ l ⊓ LinearMap.ker (polynomialLaplacian n)
  have hs : S ≤ Submodule.span ℝ (Set.range v) := inf_le_left.trans incl
  have := Module.Finite.span_of_finite ℝ (Set.finite_range v)
  have : Module.Finite ℝ S := Module.Finite.of_injective (Submodule.inclusion hs)
    (Submodule.inclusion_injective hs)
  change FiniteDimensional ℝ (S.map (restrictPolynomial n)) ∧ _
  refine ⟨inferInstance, (Submodule.finrank_map_le (restrictPolynomial n) S).trans
    ((Submodule.finrank_mono hs).trans ((finrank_range_le_card v).trans ?_))⟩
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_comm n,
    ← Nat.choose_symm (show l ≤ l+n-1 by omega), show l+n-1-l = n-1 by omega]

private def row (g : O n) (i : Fin n) : E n := g.symm (EuclideanSpace.single i 1)
private def lin (g : O n) (i : Fin n) : Poly :=
  ∑ j, row g i j • (MvPolynomial.X j : Poly)

open scoped InnerProductSpace
private lemma dot (x y : E n) :
    ∑ j, x j * y j = ⟪y, x⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma rows (g : O n) (i k : Fin n) :
    ∑ j, row g i j * row g k j = if i = k then 1 else 0 := by
  rw [dot]
  simp [row, EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

private lemma lin_eval (g : O n) (x : E n) (i : Fin n) :
    aeval (fun j => x j) (lin g i) = g x i := by
  simp only [lin, map_sum, map_smul, aeval_X, smul_eq_mul, dot]
  rw [← g.inner_map_map, row, g.apply_symm_apply]
  simp [EuclideanSpace.inner_single_right]

private lemma chain (g : O n) (P : Poly) (j : Fin n) :
    pderiv j (aeval (lin g) P) =
      ∑ i, row g i j • aeval (lin g) (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X P k hp =>
    have dl : pderiv j (lin g k) = row g k j • (1 : Poly) := by
      simp [lin, map_sum, Pi.single_apply, smul_ite]
    rw [map_mul, aeval_X, pderiv_mul, hp, dl, Finset.sum_mul]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, smul_add, Finset.sum_add_distrib,
      smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp

private lemma lap_lin (g : O n) (P : Poly) :
    L (aeval (lin g) P) = aeval (lin g) (L P) := by
  rw [lap, lap, map_sum]
  simp_rw [chain, map_sum, Derivation.map_smul, chain, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, rows]
  simp [ite_smul]

theorem orthogonal : GHarmonicBasisSpec.orthogonal := by
  intro n _ l Y hy g
  obtain ⟨P,h,hz,he⟩ := (mem_sphericalHarmonics_iff Y).mp hy
  refine (mem_sphericalHarmonics_iff _).mpr ⟨aeval (lin g) P, ?_, ?_, ?_⟩
  · have hl (i : Fin n) : (lin g i).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun j _ =>
        (homogeneousSubmodule (Fin n) ℝ 1).smul_mem _ (isHomogeneous_X ℝ j)
    simpa using h.aeval (lin g) hl
  · rw [← lap, lap_lin, lap, hz, map_zero]
  · intro u
    rw [← he]
    have e : (aeval (fun j => u.val j)).comp (aeval (lin g)) =
        (aeval (fun i => g u.val i) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ) := by
      ext i
      simp only [AlgHom.comp_apply, aeval_X, lin_eval]
    exact DFunLike.congr_fun e P

private lemma lapX (P : Poly) (i : Fin n) :
    L (MvPolynomial.X i * P) = MvPolynomial.X i * L P + 2 * pderiv i P := by
  rw [lap, lap, Finset.mul_sum]
  have step (j : Fin n) : pderiv j (pderiv j (MvPolynomial.X i * P)) =
      MvPolynomial.X i * pderiv j (pderiv j P) + if i = j then 2 * pderiv i P else 0 := by
    by_cases e : i = j
    · subst j; simp only [pderiv_mul, pderiv_X_self, pderiv_one, map_add, ite_true]; ring
    · simp only [pderiv_mul, pderiv_X_of_ne e, map_zero, map_add, ite_eq_right e]; ring
  simp_rw [step, Finset.sum_add_distrib]
  simp

private lemma lapD (P : Poly) (i : Fin n) :
    L (pderiv i P) = pderiv i (L P) := by
  rw [lap, lap, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_comm j i P, pderiv_comm j i]

private def valP (P : Poly) (x : E n) := aeval (fun i => x i) P

private lemma diffP (P : Poly) (x : E n) (i : Fin n) :
    DifferentiableAt ℝ (valP P) x ∧
    fderiv ℝ (valP P) x (EuclideanSpace.single i 1) = valP (pderiv i P) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show valP (C a : Poly) = fun _ => a by funext y; simp [valP]]
    simp [valP]
  | add P Q hp hq =>
    have he : valP (P+Q) = fun y => valP P y + valP Q y := by ext; simp [valP]
    rw [he, fderiv_fun_add hp.1 hq.1]
    refine ⟨hp.1.add hq.1, ?_⟩
    rw [add_apply, hp.2, hq.2]
    simp [valP]
  | mul_X P k hp =>
    let pr : E n →L[ℝ] ℝ := EuclideanSpace.proj k
    have he : valP (P * MvPolynomial.X k) = fun y => valP P y * pr y := by
      funext y
      simp only [valP, map_mul, aeval_X]
      rfl
    rw [he, fderiv_fun_mul hp.1 pr.differentiableAt]
    refine ⟨hp.1.mul pr.differentiableAt, ?_⟩
    simp only [add_apply, smul_apply, hp.2,
      pr.hasFDerivAt.fderiv, smul_eq_mul]
    change valP P x * (EuclideanSpace.single i (1:ℝ)) k + x k * _ = _
    by_cases e : k = i <;> simp [valP, PiLp.single_apply, e]

private def projS (x : E n) := ‖x‖⁻¹ • x

private lemma proj_deriv (u : UnitSphere n) (v : E n) (hv : ⟪u.val,v⟫_ℝ = 0) :
    DifferentiableAt ℝ (projS (n := n)) u.val ∧ fderiv ℝ projS u.val v = v := by
  have hu : ‖u.val‖ = 1 := by simp
  have hnorm : HasFDerivAt (fun x : E n => ‖x‖)
      ((1 / (2 * (1:ℝ))) • (2 • innerSL ℝ u.val)) u.val := by
    simpa only [Real.sqrt_sq (norm_nonneg _), hu, one_pow, Real.sqrt_one] using
      (hasStrictFDerivAt_norm_sq u.val).hasFDerivAt.sqrt (by simp)
  have hi := (hasFDerivAt_inv (show ‖u.val‖ ≠ 0 by simp)).comp u.val hnorm
  have hd := hi.smul (hasFDerivAt_id u.val)
  refine ⟨hd.differentiableAt, ?_⟩
  unfold projS
  rw [show fderiv ℝ (fun x : E n => ‖x‖⁻¹ • x) u.val = _ from hd.fderiv]
  simp [hv]

open Filter Topology in
private lemma radial (P : Poly) (u : UnitSphere n) (v : E n) (hv : ⟪u.val,v⟫_ℝ = 0)
    (i : Fin n) :
    fderiv ℝ (sphereRadialExtension (restrictPolynomial n P)) u.val v =
      fderiv ℝ (valP P) u.val v := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have he : sphereRadialExtension (restrictPolynomial n P) =ᶠ[𝓝 u.val] valP P ∘ projS := by
    filter_upwards [eventually_ne_nhds hu] with x hx
    unfold sphereRadialExtension
    rw [dite_eq_right hx]
    rfl
  obtain ⟨hd, hv'⟩ := proj_deriv u v hv
  rw [he.fderiv_eq, fderiv_comp _ (diffP P (projS u.val) i).1 hd,
    ContinuousLinearMap.comp_apply, hv', show projS u.val = u.val by simp [projS]]

theorem infinitesimal : GHarmonicBasisSpec.infinitesimal := by
  intro n _ l Y hy i j
  obtain ⟨P,h,hz,he⟩ := (mem_sphericalHarmonics_iff Y).mp hy
  have e : restrictPolynomial n P = Y := funext he
  subst Y
  refine (mem_sphericalHarmonics_iff _).mpr
    ⟨MvPolynomial.X i * pderiv j P - MvPolynomial.X j * pderiv i P, ?_, ?_, ?_⟩
  · have hom (a b : Fin n) : (MvPolynomial.X a * pderiv b P).IsHomogeneous l := by
      by_cases hl : l = 0
      · subst l
        rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
        rw [h, pderiv_C, mul_zero]
        exact isHomogeneous_zero ..
      simpa [show 1 + (l-1) = l by omega] using
        (isHomogeneous_X ℝ a).mul (h.pderiv (i := b))
    exact (hom i j).sub (hom j i)
  · rw [← lap, map_sub, lapX, lapX, lapD, lapD, lap, hz, map_zero, map_zero,
      pderiv_comm i j, mul_zero, mul_zero, sub_self]
  · intro u
    let v : E n := u.val i • EuclideanSpace.single j 1 - u.val j • EuclideanSpace.single i 1
    have hv : ⟪u.val,v⟫_ℝ = 0 := by
      simp [v, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
    have eq := radial P u v hv i
    simp only [v, map_sub, map_smul, smul_eq_mul, (diffP P u.val j).2, (diffP P u.val i).2] at eq
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X]
    exact eq.symm

end A056.Geometry.GHarmonicBasis
