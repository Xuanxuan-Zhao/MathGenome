import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_CIChart
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Interpolation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_CM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FreeSeries
import Mathlib.GroupTheory.CosetCover
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.PolynomialExample

namespace JointGeometry.GEO02.CIChart

open _root_.Specs.JointGeometry.Residual
open _root_.Specs.JointGeometry.GEO02.Interpolation
open MvPolynomial
open scoped BigOperators
open RingTheory.Sequence

noncomputable section

universe v

variable {K : Type v} [Field K] {n : ℕ}

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) K
attribute [local instance] MvPolynomial.gradedAlgebra

private def series (H : Ideal (S K n)) : PowerSeries ℤ :=
  PowerSeries.mk fun j => (hilbertFunction (quotientMap H) j : ℤ)

private theorem pieceFinite (H : Ideal (S K n)) (j : ℕ) :
    Module.Finite K (quotientPiece H j) :=
  Module.Finite.of_fg ((homogeneousSubmodule_fg (Fin (n + 1)) K j).map
    (quotientMap H).toLinearMap)

private theorem ofList_homogeneous (G : List (S K n))
    (hG : ∀ g ∈ G, SetLike.IsHomogeneousElem 𝒜 g) :
    (Ideal.ofList G).IsHomogeneous 𝒜 :=
  Ideal.homogeneous_span 𝒜 _ hG

private theorem mul_mem_piece (H : Ideal (S K n)) {g : S K n} {a j : ℕ}
    (hg : g.IsHomogeneous a) {x : S K n ⧸ H} (hx : x ∈ quotientPiece H j) :
    quotientMap H g * x ∈ quotientPiece H (a + j) := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
  exact Submodule.mem_map.mpr ⟨g * p, hg.mul hp, map_mul (quotientMap H) g p⟩

private theorem cut_coefficient {H : Ideal (S K n)} (hH : H.IsHomogeneous 𝒜)
    {g : S K n} {a : ℕ} (hg : g.IsHomogeneous a)
    (hreg : Function.Injective ((quotientMap H g) * ·)) (j : ℕ) :
    hilbertFunction (quotientMap (H ⊔ Ideal.span {g})) j +
      (if a ≤ j then hilbertFunction (quotientMap H) (j - a) else 0) =
      hilbertFunction (quotientMap H) j := by
  classical
  let J := H ⊔ Ideal.span {g}
  let f := (Ideal.Quotient.factorₐ K (show H ≤ J from le_sup_left)).toLinearMap
  let F := f.comp (quotientPiece H j).subtype
  let := pieceFinite H j
  have hF (p : S K n) (hp : p ∈ 𝒜 j) :
      F ⟨quotientMap H p, Submodule.mem_map.mpr ⟨p, hp, rfl⟩⟩ = quotientMap J p :=
    rfl
  have hrange : LinearMap.range F = quotientPiece J j := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
      exact Submodule.mem_map.mpr ⟨p, hp, (hF p hp).symm⟩
    · intro hx
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨⟨_, Submodule.mem_map.mpr ⟨p, hp, rfl⟩⟩, hF p hp⟩
  have hker (p : S K n) (hp : p ∈ 𝒜 j) (hz : quotientMap J p = 0) :
      ∃ q ∈ 𝒜 (j - a),
        quotientMap H p = if a ≤ j then quotientMap H (g * q) else 0 := by
    let hex : ∃ q : S K n, p - g * q ∈ H := by
      have hmem : p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hz
      obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hc
      exact ⟨q, by rwa [← he, add_sub_cancel_right]⟩
    let q := hex.choose
    have hproj := hH j hex.choose_spec
    change (DirectSum.decompose 𝒜 (p - g * q) j : S K n) ∈ H at hproj
    have hp' : (DirectSum.decompose 𝒜 p j : S K n) = p := DirectSum.decompose_of_mem_same 𝒜 hp
    rw [DirectSum.decompose_sub, DFinsupp.sub_apply, Submodule.coe_sub, hp',
      DirectSum.coe_decompose_mul_of_left_mem 𝒜 j hg] at hproj
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr hproj
    rw [map_sub, sub_eq_zero] at hm
    refine ⟨_, (DirectSum.decompose 𝒜 q (j - a)).property, ?_⟩
    change quotientMap H p = quotientMap H (if a ≤ j then _ else 0) at hm
    split_ifs at hm ⊢ with ha
    · exact hm
    · simpa using hm
  have rankNull := F.finrank_range_add_finrank_ker
  rw [hrange] at rankNull
  change Module.finrank K (quotientPiece J j) + _ = _
  by_cases ha : a ≤ j
  · rw [ite_eq_left ha]
    let m := LinearMap.mulLeft K (quotientMap H g)
    let M : quotientPiece H (j - a) →ₗ[K] quotientPiece H j :=
      (m.comp (quotientPiece H (j - a)).subtype).codRestrict _ fun x => by
        change quotientMap H g * x.val ∈ quotientPiece H j
        simpa only [Nat.add_sub_of_le ha] using mul_mem_piece H hg x.property
    have hM : Function.Injective M := fun x y hxy =>
      Subtype.ext (hreg (congrArg Subtype.val hxy))
    have hEq : LinearMap.range M = LinearMap.ker F := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨p, hp, hyp⟩ := Submodule.mem_map.mp y.property
        rw [LinearMap.mem_ker]
        change f (quotientMap H g * y.val) = 0
        change quotientMap H p = y.val at hyp
        rw [← hyp, ← map_mul]
        change quotientMap J (g * p) = 0
        have hle : Ideal.span {g} ≤ J := le_sup_right
        have hgJ : g ∈ J := hle (Ideal.subset_span (Set.mem_singleton g))
        have hzero : quotientMap J g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hgJ
        rw [map_mul, hzero, zero_mul]
      · intro hx
        obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.property
        change quotientMap H p = x.val at hpx
        have he : x = ⟨quotientMap H p, Submodule.mem_map.mpr ⟨p, hp, rfl⟩⟩ :=
          Subtype.ext hpx.symm
        have hz : quotientMap J p = 0 := by
          rw [LinearMap.mem_ker, he, hF p hp] at hx
          exact hx
        obtain ⟨q, hq, h⟩ := hker p hp hz
        rw [ite_eq_left ha] at h
        refine ⟨⟨_, Submodule.mem_map.mpr ⟨q, hq, rfl⟩⟩,
          Subtype.ext ?_⟩
        change quotientMap H g * quotientMap H _ = x.val
        rw [← map_mul, ← h, hpx]
    rw [← hEq, LinearMap.finrank_range_of_inj hM] at rankNull
    exact rankNull
  · rw [ite_eq_right ha]
    have hEq : LinearMap.ker F = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.property
      change quotientMap H p = x.val at hpx
      have he : x = ⟨quotientMap H p, Submodule.mem_map.mpr ⟨p, hp, rfl⟩⟩ :=
        Subtype.ext hpx.symm
      have hz : quotientMap J p = 0 := by
        rw [LinearMap.mem_ker, he, hF p hp] at hx
        exact hx
      obtain ⟨_, _, h⟩ := hker p hp hz
      rw [ite_eq_right ha, hpx] at h
      rw [Submodule.mem_bot]
      exact Subtype.ext h
    rw [hEq, finrank_bot, add_zero] at rankNull
    rw [add_zero]
    exact rankNull

private theorem series_cut {H : Ideal (S K n)} (hH : H.IsHomogeneous 𝒜)
    {g : S K n} {a : ℕ} (hg : g.IsHomogeneous a)
    (hreg : Function.Injective ((quotientMap H g) * ·)) :
    series (H ⊔ Ideal.span {g}) = series H * (1 - PowerSeries.X ^ a) := by
  ext j
  simp only [series, PowerSeries.coeff_mk, mul_sub, mul_one, map_sub,
    PowerSeries.coeff_mul_X_pow']
  have h := cut_coefficient hH hg hreg j
  by_cases ha : a ≤ j
  · rw [ite_eq_left ha] at h ⊢
    omega
  · rw [ite_eq_right ha] at h ⊢
    omega

open private rankOneEval_mem from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GradedPieces

private theorem series_bot :
    series (⊥ : Ideal (S K n)) = FreeSeries.polynomialRingSeries (n + 1) := by
  let shifts : Fin 1 → ℤ := fun _ => 0
  let e := (Specs.JointGeometry.GEO02.GradedPieces.rankOneEval K (n + 1)).restrictScalars K
  ext j
  have hm :
      (Specs.JointGeometry.GEO02.ResolutionDefs.freeDegreePiece
        (k := K) (n := n + 1) shifts (j : ℤ)).map e.toLinearMap = degreePiece K n j := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h := (rankOneEval_mem y (j : ℤ)).mpr hy
      simpa [Specs.JointGeometry.GEO02.GradedPieces.polynomialPiece, degreePiece,
        show ¬ (j : ℤ) < 0 by omega, e] using h
    · intro hx
      refine ⟨e.symm x, (rankOneEval_mem _ _).mp ?_, e.apply_symm_apply x⟩
      change e (e.symm x) ∈ _
      simpa [Specs.JointGeometry.GEO02.GradedPieces.polynomialPiece, degreePiece,
        show ¬ (j : ℤ) < 0 by omega, e] using hx
  have he := (Submodule.equivMapOfInjective e.toLinearMap e.injective
    (Specs.JointGeometry.GEO02.ResolutionDefs.freeDegreePiece
      (k := K) (n := n + 1) shifts (j : ℤ))).finrank_eq
  rw [hm] at he
  have hq := (Submodule.equivMapOfInjective (quotientMap (⊥ : Ideal (S K n))).toLinearMap
    ((RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk (⊥ : Ideal (S K n)))).mpr Ideal.mk_ker) (degreePiece K n j)).finrank_eq
  simp only [series, PowerSeries.coeff_mk, hilbertFunction, ← hq, ← he]
  have hs := FreeSeries.freeHilbertSeries_eq K (n + 1) shifts (j : ℤ)
  simpa [Specs.JointGeometry.GEO02.ResolutionDefs.freeHilbertSeries,
    Specs.JointGeometry.GEO02.ResolutionDefs.freeHilbertFunction, shifts,
    FreeSeries.shiftedCoeff, Specs.JointGeometry.GEO02.FreeSeries.shiftedCoeff] using hs

private theorem regular_snoc {G : List (S K n)} {g : S K n}
    (h : IsWeaklyRegular (S K n) (G ++ [g])) :
    IsWeaklyRegular (S K n) G ∧
      Function.Injective ((quotientMap (Ideal.ofList G) g) * ·) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
  refine ⟨h.1, ?_⟩
  have h' := h.2
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h'
  exact h'

private theorem series_regular (G : List (S K n)) (d : ℕ)
    (hG : ∀ g ∈ G, g.IsHomogeneous d) (hreg : IsWeaklyRegular (S K n) G) :
    series (Ideal.ofList G) =
      FreeSeries.polynomialRingSeries (n + 1) * (1 - PowerSeries.X ^ d) ^ G.length := by
  induction G using List.reverseRecOn with
  | nil => simpa using (series_bot (K := K) (n := n))
  | append_singleton G g ih =>
    obtain ⟨hprev, hg⟩ := regular_snoc hreg
    have hG' : ∀ x ∈ G, x.IsHomogeneous d := fun x hx => hG x (List.mem_append_left _ hx)
    rw [Ideal.ofList_append, Ideal.ofList_singleton,
      series_cut (ofList_homogeneous G fun x hx => ⟨d, hG' x hx⟩)
        (hG g (by simp)) hg, ih hG' hprev]
    rw [List.length_append, List.length_singleton, pow_succ, mul_assoc]

private theorem section_series (G : List (S K n)) (u : S K n) (d : ℕ)
    (hlen : G.length = n) (hG : ∀ g ∈ G, g.IsHomogeneous d)
    (hreg : IsWeaklyRegular (S K n) G) (hu : u.IsHomogeneous 1)
    (hu' : Function.Injective ((quotientMap (Ideal.ofList G) u) * ·)) :
    series (Ideal.ofList (G ++ [u])) =
      ((∑ i ∈ Finset.range d, Polynomial.X ^ i : Polynomial ℤ) ^ n : Polynomial ℤ) := by
  let E : PowerSeries ℤ := PowerSeries.mk 1
  let D : PowerSeries ℤ := 1 - PowerSeries.X
  let B : PowerSeries ℤ := ∑ i ∈ Finset.range d, PowerSeries.X ^ i
  have hED : E * D = 1 := PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  have hBD : B * D = 1 - PowerSeries.X ^ d := geom_sum_mul_neg _ _
  have hbase : FreeSeries.polynomialRingSeries (n + 1) = E ^ (n + 1) :=
    FreeSeries.polynomialRingSeries_eq_geometric_pow _
  rw [Ideal.ofList_append, Ideal.ofList_singleton,
    series_cut (ofList_homogeneous G fun x hx => ⟨d, hG x hx⟩) hu hu',
    series_regular G d hG hreg, hlen, hbase, ← hBD, pow_one]
  have he : E ^ n * D ^ n = 1 := by rw [← mul_pow, hED, one_pow]
  have hcalc : E ^ (n + 1) * (B * D) ^ n * D = B ^ n := by
    rw [pow_succ E n, mul_pow]
    calc
      E ^ n * E * (B ^ n * D ^ n) * D = (E ^ n * D ^ n) * (E * D) * B ^ n := by ac_rfl
      _ = B ^ n := by rw [he, hED, one_mul, one_mul]
  change E ^ (n + 1) * (B * D) ^ n * D = _
  rw [hcalc]
  rw [Polynomial.coe_pow]
  congr 1
  change B = (Polynomial.coeToPowerSeries.ringHom
    (∑ i ∈ Finset.range d, (Polynomial.X : Polynomial ℤ) ^ i))
  rw [map_sum]
  simp [B]

theorem completeIntersectionChart :
    _root_.Specs.JointGeometry.GEO02.CIChart.completeIntersectionChartType.{v} := by
  classical
  intro K _ n d G u hd hlen hG hreg hu hu'
  dsimp only
  let H := Ideal.ofList G
  let J := Ideal.ofList (G ++ [u])
  let P : Polynomial ℤ := (∑ i ∈ Finset.range d, Polynomial.X ^ i) ^ n
  have hseries : series J = (P : PowerSeries ℤ) :=
    section_series G u d hlen hG hreg.toIsWeaklyRegular hu hu'
  refine ⟨hseries, ?_⟩
  have hcut (j : ℕ) : (hilbertFunction (quotientMap H) j : ℤ) =
      P.coeff j + (if 1 ≤ j then (hilbertFunction (quotientMap H) (j - 1) : ℤ) else 0) := by
    have hc := congrArg (PowerSeries.coeff j) hseries
    simp only [series, PowerSeries.coeff_mk, Polynomial.coeff_coe] at hc
    have h := cut_coefficient (ofList_homogeneous G fun x hx => ⟨d, hG x hx⟩) hu hu' j
    rw [← Ideal.ofList_singleton, ← Ideal.ofList_append] at h
    change hilbertFunction (quotientMap J) j +
      (if 1 ≤ j then hilbertFunction (quotientMap H) (j - 1) else 0) =
      hilbertFunction (quotientMap H) j at h
    by_cases hj : 1 ≤ j <;> simp only [hj, ite_true, ite_false] at h ⊢ <;> omega
  have hsum (j : ℕ) : (hilbertFunction (quotientMap H) j : ℤ) =
      ∑ i ∈ Finset.range (j + 1), P.coeff i := by
    induction j with
    | zero => simpa using hcut 0
    | succ j ih =>
      rw [hcut, ite_eq_left (by omega), Nat.succ_sub_one, ih,
        Finset.sum_range_succ (f := P.coeff) (j + 1), add_comm]
  have hdeg : P.natDegree ≤ n * (d - 1) := by
    calc
      _ ≤ n * (∑ i ∈ Finset.range d, (Polynomial.X : Polynomial ℤ) ^ i).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ n * (d - 1) := by
        gcongr
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
          (Polynomial.natDegree_X_pow_le i).trans (by
            have := Finset.mem_range.mp hi
            omega)
  have hrank (j : ℕ) (hj : n * (d - 1) ≤ j) :
      Module.finrank K (quotientPiece H j) = d ^ n := by
    have he : (d : ℤ) ^ n = P.eval 1 := by simp [P, Polynomial.eval_finsetSum]
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hdeg.trans hj) (Nat.lt_succ_self j))] at he
    simp only [one_pow, mul_one] at he
    rw [← hsum] at he
    have he' : (d : ℤ) ^ n = (Module.finrank K (quotientPiece H j) : ℤ) := by
      exact he
    exact_mod_cast he'.symm
  have hLayerRank (j : ℕ) :
      Module.finrank K (layer H u j) = Module.finrank K (quotientPiece H j) :=
    (Submodule.equivMapOfInjective (fraction H u j)
      (JointGeometry.GEO02.Interpolation.fractionInjective H u hu' j)
      (quotientPiece H j)).finrank_eq.symm
  have hfinite (j : ℕ) : Module.Finite K (layer H u j) :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp (pieceFinite H j)).map (fraction H u j))
  have hfull (j : ℕ) (hj : n * (d - 1) ≤ j) :
      layer H u j = (chart H u).toSubmodule := by
    apply JointGeometry.GEO02.Interpolation.layerStable H u hu j
    let := hfinite (j + 1)
    apply Submodule.eq_of_le_of_finrank_eq
      (JointGeometry.GEO02.Interpolation.layer_mono hu (Nat.le_succ j))
    rw [hLayerRank, hLayerRank, hrank j hj, hrank (j + 1) (by omega)]
  let j := n * (d - 1)
  have hf := hfull j le_rfl
  have hfin : Module.Finite K (chart H u).toSubmodule := hf ▸ hfinite j
  refine ⟨hfin, ?_, hfull⟩
  change Module.finrank K (chart H u).toSubmodule = d ^ n
  rw [← hf, hLayerRank, hrank j le_rfl]

open AdvCommAlg.Koszul.PolynomialExample in
theorem existsLinearParameter :
    _root_.Specs.JointGeometry.GEO02.CIChart.existsLinearParameterType.{v} := by
  classical
  intro K _ _ n d G _ hlen _ hreg _
  let H := Ideal.ofList G
  let E := homogeneousSubmodule (Fin (n + 1)) K 1
  let primes := associatedPrimes (S K n) (S K n ⧸ H)
  let W (p : primes) : Subspace K E :=
    ((p.val : Submodule (S K n) (S K n)).restrictScalars K).comap E.subtype
  let : Finite primes := (associatedPrimes.finite (S K n) (S K n ⧸ H)).to_subtype
  have hCM := JointGeometry.polynomialCohenMacaulay K (n + 1)
  have hproper (p : primes) : W p ≠ ⊤ := by
    intro hp
    have hheight :=
      (JointGeometry.regularCutAssociatedHeight hCM G hreg p.val p.property).2
    rw [hlen] at hheight
    have hvars : Ideal.ofList (variableList K (n + 1)) ≤ p.val := by
      apply Ideal.span_le.mpr
      intro f hf
      obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), MvPolynomial.X i = f := by
        change f ∈ List.ofFn (fun i : Fin (n + 1) => MvPolynomial.X i) at hf
        exact List.mem_ofFn.mp hf
      exact show (⟨MvPolynomial.X i, isHomogeneous_X K i⟩ : E) ∈ W p by rw [hp]; trivial
    have hheight' := JointGeometry.regularSequenceHeight hCM (variableList K (n + 1))
      (variableList_regular K (n + 1))
    have hle := Ideal.height_mono hvars
    rw [hheight', variableList_length, hheight] at hle
    exact (not_le_of_gt (show (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) by exact_mod_cast Nat.lt_succ_self n)) hle
  have hex : ∃ x : E, ∀ p, x ∉ W p := by
    by_contra! h
    have hc : (⋃ p, (W p : Set E)) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (h x)
    obtain ⟨p, hp⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
    exact hproper p hp
  obtain ⟨u, hu⟩ := hex
  refine ⟨u.val, u.property, ?_⟩
  have havoid : u.val ∉ ⋃ p ∈ primes, (p : Set (S K n)) := by
    intro h
    obtain ⟨p, hp, hup⟩ := Set.mem_iUnion₂.mp h
    exact hu ⟨p, hp⟩ hup
  change u.val ∉ ⋃ p ∈ associatedPrimes (S K n) (S K n ⧸ H),
    (p : Set (S K n)) at havoid
  rw [biUnion_associatedPrimes_eq_zero_divisors] at havoid
  intro x y hxy
  by_contra hne
  apply havoid
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
  change quotientMap H u.val * (x - y) = 0
  change quotientMap H u.val * x = quotientMap H u.val * y at hxy
  rw [mul_sub, hxy, sub_self]

end

end JointGeometry.GEO02.CIChart
