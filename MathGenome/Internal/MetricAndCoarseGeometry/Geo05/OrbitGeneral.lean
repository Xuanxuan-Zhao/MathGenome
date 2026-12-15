import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.OrbitWords
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.WordComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.OrbitGeneral
import Mathlib.Tactic.Linarith

open scoped NNReal

namespace Geo05.OrbitGeneral

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
  [IsIsometricSMul G X]

/-- The orbit hypotheses at one point imply finite generation and give a
quasi-isometry from any finite generating-set word metric at every basepoint. -/
theorem orbitQuasiIsometry (o : X) (R : ℝ≥0) (hgeo : Geodesic X)
    (hnet : IsOrbitNet G o R) (hfinite : HasFiniteDisplacements G o) :
    Group.FG G ∧
      ∀ (x : X) {T : Set G}, T.Finite → ∀ hT : Subgroup.closure T = ⊤,
        letI : NormedGroup G := wordNormedGroup hT
        IsQuasiIsometry (fun g : G => g • x) := by
  obtain ⟨hSf, hfg, hS, hbounds, horbit⟩ :=
    OrbitWords.orbitWordQuasiIsometry o R hgeo hnet hfinite
  refine ⟨hfg, fun x T hTf hT => ?_⟩
  let : NormedGroup G := wordNormedGroup hT
  obtain ⟨C, hC, hcompare⟩ := wordDist_comparison hSf hTf hS hT
  let D : ℝ := 2 * (R : ℝ) + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [R.coe_nonneg]
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hDnonneg : 0 ≤ D := zero_le_one.trans hD
  have hlam : 1 ≤ D * C := hC.trans (le_mul_of_one_le_left hCpos.le hD)
  constructor
  · refine ⟨D * C, 1 + 2 * dist o x, hlam, by linarith [dist_nonneg (x := o) (y := x)],
      fun g h => ?_⟩
    rw [dist_wordNormedGroup hT g h]
    obtain ⟨hST, hTS⟩ := hcompare g h
    obtain ⟨hlo, hhi⟩ := hbounds g h
    have hscaledLo : (D * C)⁻¹ * wordDist hT g h ≤ wordDist hS g h := by
      rw [← div_eq_inv_mul, div_le_iff₀ (zero_lt_one.trans_le hlam), mul_comm]
      have hSnonneg : 0 ≤ wordDist hS g h := Nat.cast_nonneg _
      exact hTS.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hCpos.le hD) hSnonneg)
    have hscaledHi : D * wordDist hS g h ≤ (D * C) * wordDist hT g h := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [mul_comm] using (div_le_iff₀ hCpos).mp hST) hDnonneg
    have hchangeLo := dist_triangle4 (g • o) (g • x) (h • x) (h • o)
    have hchangeHi := dist_triangle4 (g • x) (g • o) (h • o) (h • x)
    simp only [dist_smul, dist_comm x o] at hchangeLo hchangeHi
    change dist (g • o) (h • o) ≤ D * wordDist hS g h at hhi
    constructor <;> linarith
  · apply isCoarselySurjective_iff.mpr
    obtain ⟨B, hB⟩ := isCoarselySurjective_iff.mp horbit.2
    refine ⟨B + nndist o x, fun y => ?_⟩
    obtain ⟨g, hg⟩ := hB y
    refine ⟨g, ?_⟩
    calc
      dist (g • x) y ≤ dist (g • x) (g • o) + dist (g • o) y := dist_triangle _ _ _
      _ ≤ (B : ℝ) + dist o x := by
        rw [dist_smul, dist_comm x o, add_comm (B : ℝ)]
        exact add_le_add le_rfl hg
      _ = (↑(B + nndist o x) : ℝ) := by rw [NNReal.coe_add, coe_nndist]

end Geo05.OrbitGeneral
