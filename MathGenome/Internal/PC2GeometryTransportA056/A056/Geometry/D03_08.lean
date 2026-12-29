import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D03_08
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GEhrhartSpan
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GEhrhartPolynomial
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GGridVolume
import Mathlib.Analysis.Polynomial.Basic

open scoped Topology Pointwise
open A056.GLattice Polynomial Filter MeasureTheory
namespace A056.Geometry

private lemma dilatedInterior {d : ℕ} {P : Set (E d)} (hf : affineSpan ℝ P = ⊤)
    {a : ℝ} (ha : a ≠ 0) :
    intrinsicInterior ℝ (a • P) = interior (a • P) := by
  let f := (LinearEquiv.smulOfNeZero ℝ (E d) a ha).toAffineEquiv
  have hs : affineSpan ℝ (a • P) = ⊤ :=
    AffineMap.span_eq_top_of_surjective f.toAffineMap f.surjective hf
  have ho : IsOpen (affineSpan ℝ (a • P) : Set (E d)) := by
    rw [hs]
    exact isOpen_univ
  refine Set.Subset.antisymm (interior_maximal intrinsicInterior_subset ?_)
    interior_subset_intrinsicInterior
  exact ho.isOpenMap_subtype_val _ isOpen_interior

private lemma gridDegree {d : ℕ} {P : Set (E d)} (hn : P.Nonempty) (hp : IsPolytope P)
    (hf : affineSpan ℝ P = ⊤) (p : Polynomial ℚ) (hd : p.natDegree ≤ d)
    (hc : ∀ k : ℕ, p.eval (k : ℚ) = (((k : ℝ) • P ∩ integerGrid).ncard : ℚ)) :
    p.degree = d ∧ (p.leadingCoeff : ℝ) = volume.real P := by
  obtain ⟨ht,hpos⟩ := gridVolume hn hp hf
  let f := Rat.castHom ℝ
  have hl : Tendsto (fun k : ℕ => (p.map f).eval (k : ℝ) /
      (X ^ d : Polynomial ℝ).eval (k : ℝ)) atTop (𝓝 (volume.real P)) := by
    apply ht.congr'
    filter_upwards with k
    rw [eval_map, eval₂_at_natCast, hc, map_natCast, eval_pow, eval_X]
    rfl
  have he : (p.map f).degree = (X ^ d : Polynomial ℝ).degree := by
    have hle : (p.map f).degree ≤ (X ^ d : Polynomial ℝ).degree := by
      rw [degree_map_eq_of_injective f.injective, degree_X_pow]
      exact natDegree_le_iff_degree_le.mp hd
    refine hle.eq_or_lt.resolve_right fun hlt => ?_
    have hz := (div_tendsto_atTop_zero_of_degree_lt _ _ hlt).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact hpos.ne (tendsto_nhds_unique hz hl)
  have hlim := (div_tendsto_atTop_leadingCoeff_div_of_degree_eq _ _ he).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [degree_map_eq_of_injective f.injective, degree_X_pow] at he
  have hv := tendsto_nhds_unique hlim hl
  rw [leadingCoeff_map_of_injective f.injective, leadingCoeff_X_pow, div_one] at hv
  exact ⟨he, hv⟩

/-- Ehrhart polynomial, reciprocity and normalized leading volume (D03.08). -/
theorem ehrhart : D03_08Spec.ehrhart := by
  intro n d Q hp hn hd hz
  obtain ⟨v,e,B,P,hv,hr,hl,_,hpp,hpn,hf,hzP,hc,hi,hm,hzero⟩ :=
    ehrhartSpan hp hn hd hz
  by_cases h : d = 0
  · obtain ⟨hvol, hcounts⟩ := hzero h
    refine ⟨1,v,e,B,?_,?_,?_,hv,hr,hl,?_,?_⟩
    · simp [h]
    · intro k
      simp [(hcounts k).1]
    · intro k _
      simp [h, (hcounts k).2]
    · rw [← hm, hvol]
      simp
    · exact fun _ => ⟨rfl, hm.symm.trans hvol⟩
  have hdim : affineDim P = d := by
    rw [affineDim, hf, AffineSubspace.direction_top, finrank_top]
    simp [E]
  have hint : ∀ x ∈ P.extremePoints ℝ, ∀ j, ∃ z : ℤ, x j = z := by
    intro x hx j
    obtain ⟨z,hzj⟩ := hzP hx j
    exact ⟨z, by simpa using hzj.symm⟩
  obtain ⟨D,b,u,_,_,_,_,_,hdeg,_,hclosed,hopen⟩ :=
    HalfOpen.ehrhartPolynomial (Nat.one_le_iff_ne_zero.mpr h) P hpp hpn hdim hint
  let p := HalfOpen.ehrhartSum (fun i : Fin (d+1) =>
    Nat.card (HalfOpen.remainders b u i.val))
  obtain ⟨he,hvol⟩ := gridDegree hpn hpp hf p hdeg hclosed
  refine ⟨p,v,e,B,he,?_,?_,hv,hr,hl,?_,fun h' => (h h').elim⟩
  · intro k
    rw [hc k]
    exact hclosed k
  · intro k hk
    rw [hi k hk, dilatedInterior hf (Nat.cast_ne_zero.mpr hk.ne')]
    exact hopen k hk
  · rw [← hm]
    exact hvol

end A056.Geometry
