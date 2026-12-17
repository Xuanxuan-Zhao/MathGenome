import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FourierTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CompactTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Shift
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.TorusTests

open Filter MeasureTheory Set
open scoped Topology Pointwise ENNReal

namespace ComplexShiftLimits.FourierTests

noncomputable section

open FourierTestsSpec (UnitDisc)
abbrev discMonomial := FourierTestsSpec.discMonomial
abbrev cylinderMonomial := @FourierTestsSpec.cylinderMonomial

theorem finiteTorusApproximation : FourierTestsSpec.finiteTorusApproximation.{u} :=
  ShiftLimits.exists_trigonometricPolynomial_approx

private abbrev DiscPolynomials : Submodule ℂ C(UnitDisc, ℂ) :=
  Submodule.span ℂ (Set.range fun ab : ℕ × ℕ => discMonomial ab.1 ab.2)

private theorem discMonomial_mem (a b : ℕ) : discMonomial a b ∈ DiscPolynomials :=
  Submodule.subset_span (Set.mem_range_self (a, b))

private theorem discMonomial_mul (a b c d : ℕ) :
    discMonomial a b * discMonomial c d = discMonomial (a + c) (b + d) := by
  ext z
  change ((z : ℂ) ^ a * star (z : ℂ) ^ b) * ((z : ℂ) ^ c * star (z : ℂ) ^ d) = _
  simp only [discMonomial, FourierTestsSpec.discMonomial, ContinuousMap.coe_mk, pow_add]
  ac_rfl

private theorem discMonomial_star (a b : ℕ) :
    star (discMonomial a b) = discMonomial b a := by
  ext z
  change star ((z : ℂ) ^ a * star (z : ℂ) ^ b) = (z : ℂ) ^ b * star (z : ℂ) ^ a
  rw [star_mul, star_pow, star_pow, star_star]

private theorem discMonomial_one : discMonomial 0 0 = 1 := by
  ext z
  simp [discMonomial, FourierTestsSpec.discMonomial]

private def discPolynomialAlgebra : StarSubalgebra ℂ C(UnitDisc, ℂ) where
  carrier := DiscPolynomials
  zero_mem' := DiscPolynomials.zero_mem
  add_mem' := DiscPolynomials.add_mem
  one_mem' := discMonomial_one ▸ discMonomial_mem 0 0
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one, ← discMonomial_one]
    exact DiscPolynomials.smul_mem c (discMonomial_mem 0 0)
  mul_mem' := by
    intro p q hp hq
    have hm := Submodule.mul_mem_mul hp hq
    change _ ∈ Submodule.span _ _ * Submodule.span _ _ at hm
    rw [Submodule.span_mul_span] at hm
    refine Submodule.span_le.mpr ?_ hm
    rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, _, ⟨⟨c, d⟩, rfl⟩, rfl⟩
    change discMonomial a b * discMonomial c d ∈ DiscPolynomials
    rw [discMonomial_mul]
    exact discMonomial_mem _ _
  star_mem' := by
    intro p hp
    change star p ∈ DiscPolynomials
    change p ∈ Submodule.span _ _ at hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hp
        rw [discMonomial_star]
        exact discMonomial_mem b a
    | zero => simp
    | add p q _ _ hp hq => simpa only [star_add] using DiscPolynomials.add_mem hp hq
    | smul c p _ hp =>
        simpa only [star_smul] using DiscPolynomials.smul_mem (star c) hp

theorem discApproximation : FourierTestsSpec.discApproximation := by
  intro f ε hε
  let : CompactSpace UnitDisc := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hs : discPolynomialAlgebra.SeparatesPoints := by
    intro x y hxy
    refine ⟨discMonomial 1 0, ⟨_, discMonomial_mem 1 0, rfl⟩, ?_⟩
    simpa [discMonomial, FourierTestsSpec.discMonomial] using
      (fun h : (x : ℂ) = (y : ℂ) => hxy (Subtype.ext h))
  have hc : f ∈ discPolynomialAlgebra.topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]
    trivial
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp hc ε hε
  exact ⟨p, hp, by simpa [dist_comm f p, dist_eq_norm] using hd⟩

private abbrev CylinderPolynomials (ι : Type*) : Submodule ℂ C(ι → Circle, ℂ) :=
  Submodule.span ℂ (Set.range fun Ha : Finset ι × (ι → ℤ) => cylinderMonomial Ha.1 Ha.2)

private def restrictSites {ι : Type*} (H : Finset ι) : C(ι → Circle, H → Circle) :=
  ⟨H.restrict, H.continuous_restrict⟩

private theorem pullback_mem {ι : Type*} (H : Finset ι) {p : C(H → Circle, ℂ)}
    (hp : p ∈ ShiftLimits.trigonometricPolynomials H) :
    p.comp (restrictSites H) ∈ CylinderPolynomials ι := by
  classical
  let pull := (ContinuousMap.compRightAlgHom ℂ ℂ (restrictSites H)).toLinearMap
  have hmap : (ShiftLimits.trigonometricPolynomials H).map pull ≤ CylinderPolynomials ι := by
    apply (Submodule.map_span_le _ _ _).mpr
    rintro _ ⟨b, rfl⟩
    let a (i : ι) : ℤ := if hi : i ∈ H then b ⟨i, hi⟩ else 0
    have h : pull (ShiftLimits.finiteCircleMonomial b) = cylinderMonomial H a := by
      ext x
      change (∏ i : H, (x i : ℂ) ^ b i) = ∏ i ∈ H, (x i : ℂ) ^ a i
      calc
        (∏ i : H, (x i : ℂ) ^ b i) = ∏ i : H, (x i : ℂ) ^ a i :=
          Finset.prod_congr rfl fun i _ => by simp [a, i.property]
        _ = ∏ i ∈ H, (x i : ℂ) ^ a i :=
          Finset.prod_coe_sort (s := H) (f := fun i => (x i : ℂ) ^ a i)
    rw [h]
    exact Submodule.subset_span (Set.mem_range_self (H, a))
  exact hmap (Submodule.mem_map_of_mem hp)

theorem cylinderUniformDensity : FourierTestsSpec.cylinderUniformDensity := by
  intro ι f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨H, _, he⟩ :=
    CompactTests.finiteCoordinateApproximation ι (fun _ => Circle) ℂ f (ε / 2) hhalf
  obtain ⟨g, hg⟩ := he (fun _ => 1)
  obtain ⟨p, hp, _, hpg⟩ :=
    ShiftLimits.exists_trigonometricPolynomial_approx g ‖g‖ (ε / 2) le_rfl hhalf
  let q := p.comp (restrictSites H)
  refine ⟨q, pullback_mem H hp, ?_⟩
  rw [dist_eq_norm]
  apply (f - q).norm_lt_iff hε |>.mpr
  intro x
  have h1 : dist (f x) (g (H.restrict x)) < ε / 2 := hg x
  have h2 : dist (g (H.restrict x)) (p (H.restrict x)) < ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    exact (ContinuousMap.norm_coe_le_norm (p - g) (H.restrict x)).trans_lt hpg
  change ‖f x - p (H.restrict x)‖ < ε
  rw [← dist_eq_norm]
  calc
    dist (f x) (p (H.restrict x)) ≤
        dist (f x) (g (H.restrict x)) + dist (g (H.restrict x)) (p (H.restrict x)) :=
      dist_triangle _ _ _
    _ < ε := by linarith

theorem cylinderL2Density : FourierTestsSpec.cylinderL2Density := by
  intro ι _ μ _
  let toL2 := (ContinuousMap.toLp 2 μ ℂ : C(ι → Circle, ℂ) →L[ℂ] Lp ℂ 2 μ)
  have hd : DenseRange toL2 :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by simp : (2 : ℝ≥0∞) ≠ ∞)
  refine hd.dense_of_mapsTo toL2.continuous (cylinderUniformDensity (ι := ι)) ?_
  intro p hp
  have hm := Submodule.mem_map_of_mem (f := toL2.toLinearMap) hp
  change _ ∈ (CylinderPolynomials ι).map toL2.toLinearMap at hm
  rw [Submodule.map_span] at hm
  exact Submodule.span_mono (by rintro _ ⟨_, ⟨Ha, rfl⟩, rfl⟩; exact ⟨Ha, rfl⟩) hm

theorem torusLaw_eq_iff_moments : FourierTestsSpec.torusLaw_eq_iff_moments.{u} :=
  ShiftLimits.torusLaw_eq_iff_moments

theorem torusLaw_weakConverges_iff_moments :
    FourierTestsSpec.torusLaw_weakConverges_iff_moments.{u} :=
  ShiftLimits.torusLaw_weakConverges_iff_moments

theorem processLaw_eq_iff_moments : FourierTestsSpec.processLaw_eq_iff_moments :=
  ShiftLimits.processLaw_eq_iff_moments

theorem processLaw_weakConverges_iff_moments :
    FourierTestsSpec.processLaw_weakConverges_iff_moments :=
  ShiftLimits.processLaw_weakConverges_iff_moments

end
end ComplexShiftLimits.FourierTests
