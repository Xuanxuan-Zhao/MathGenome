import MathGenome.Internal.RiemannianGeometry01.Geo0701.KulkarniContractions
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Pointwise Schouten and Weyl decomposition in the convention of C02.13. -/

namespace Geo0701.RicciDecomposition

open LinearMap (BilinForm)
open MetricTensorAlgebra MetricContractions KulkarniContractions

open private metricTrace_metric from MathGenome.Internal.RiemannianGeometry01.Geo0701.KulkarniContractions

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

private theorem dimension_sub_two_ne_zero (hn : 3 ≤ Module.finrank ℝ V) :
    (Module.finrank ℝ V : ℝ) - 2 ≠ 0 := by
  have h : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hn
  linarith

private theorem twice_dimension_sub_one_ne_zero (hn : 3 ≤ Module.finrank ℝ V) :
    2 * ((Module.finrank ℝ V : ℝ) - 1) ≠ 0 := by
  have h : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hn
  linarith

variable [FiniteDimensional ℝ V]

/-- The trace of Schouten is the scalar curvature divided by twice (n-1). -/
theorem metricTrace_schouten (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hn : 3 ≤ Module.finrank ℝ V) (L : CovariantFour V) :
    metricTrace g hg (schouten g hg hn L) =
      scalarCurvature g hg L / (2 * ((Module.finrank ℝ V : ℝ) - 1)) := by
  unfold schouten MetricTensorAlgebra.Specs.schouten
  dsimp only
  have trace_sub (A B : BilinForm ℝ V) :
      metricTrace g hg (A - B) = metricTrace g hg A - metricTrace g hg B :=
    (metricTrace g hg).map_sub A B
  rw [map_smul, trace_sub, map_smul, metricTrace_metric]
  change ((Module.finrank ℝ V : ℝ) - 2)⁻¹ *
    (scalarCurvature g hg L - (scalarCurvature g hg L /
      (2 * ((Module.finrank ℝ V : ℝ) - 1))) * (Module.finrank ℝ V : ℝ)) = _
  have h₁ : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := by
    have h : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hn
    linarith
  field_simp [dimension_sub_two_ne_zero hn, h₁]
  ring

/-- Recover Ricci from Schouten and its metric trace. -/
theorem ricci_eq_schouten (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hn : 3 ≤ Module.finrank ℝ V) (L : CovariantFour V) :
    ricci g hg L = ((Module.finrank ℝ V : ℝ) - 2) • schouten g hg hn L +
      (metricTrace g hg (schouten g hg hn L)) • g := by
  rw [metricTrace_schouten]
  unfold schouten MetricTensorAlgebra.Specs.schouten
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ (dimension_sub_two_ne_zero hn), one_smul]
  ext x y
  simp only [LinearMap.add_apply, LinearMap.sub_apply, sub_add_cancel]

private theorem schouten_isSymm (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hG : g.IsSymm) (hn : 3 ≤ Module.finrank ℝ V) (L : CovariantFour V)
    (hL : IsAlgebraicCurvature L) : (schouten g hg hn L).IsSymm := by
  have hRic := ricci_isSymm g hg hG L hL
  constructor
  intro x y
  unfold schouten MetricTensorAlgebra.Specs.schouten
  simp only [LinearMap.smul_apply, LinearMap.sub_apply]
  rw [hRic.eq x y, hG.eq x y]

omit [FiniteDimensional ℝ V] in
private theorem isAlgebraicCurvature_sub {L A : CovariantFour V}
    (hL : IsAlgebraicCurvature L) (hA : IsAlgebraicCurvature A) :
    IsAlgebraicCurvature (L - A) := by
  rcases hL with ⟨hL₁, hL₂, hL₃, hL₄⟩
  rcases hA with ⟨hA₁, hA₂, hA₃, hA₄⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z t
    simp only [sub_apply, hL₁ x y z t, hA₁ x y z t]
    ring
  · intro x y z t
    simp only [sub_apply, hL₂ x y z t, hA₂ x y z t]
    ring
  · intro x y z t
    simp only [sub_apply, hL₃ x y z t, hA₃ x y z t]
  · intro x y z t
    simp only [sub_apply]
    linarith only [hL₄ x y z t, hA₄ x y z t]

private theorem ricci_add (g : BilinForm ℝ V) (hg : g.Nondegenerate) (hG : g.IsSymm)
    (L A : CovariantFour V) :
    ricci g hg (L + A) = ricci g hg L + ricci g hg A := by
  obtain ⟨b, ε, hε, hb⟩ := exists_signedOrthonormalBasis g hg hG
  ext y t
  simp only [LinearMap.add_apply, ricci_eq_sum_signed g hg b ε hε hb,
    add_apply, mul_add, Finset.sum_add_distrib]

/-- The canonical Weyl tensor and Schouten tensor give the required decomposition. -/
theorem weyl_decomposition (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hG : g.IsSymm) (hn : 3 ≤ Module.finrank ℝ V) (L : CovariantFour V)
    (hL : IsAlgebraicCurvature L) :
    IsAlgebraicCurvature (weyl g hg hn L) ∧ IsTotallyTraceFree g hg (weyl g hg hn L) ∧
      (schouten g hg hn L).IsSymm ∧
      L = weyl g hg hn L + kulkarniNomizu (schouten g hg hn L) g := by
  have hP := schouten_isSymm g hg hG hn L hL
  have hn₂ : 2 ≤ Module.finrank ℝ V := Nat.le_trans (by decide) hn
  have hW : IsAlgebraicCurvature (weyl g hg hn L) :=
    isAlgebraicCurvature_sub hL (isAlgebraicCurvature_kulkarniNomizu _ _ hP hG)
  have hdecomp : L = weyl g hg hn L + kulkarniNomizu (schouten g hg hn L) g :=
    (sub_add_cancel _ _).symm
  have hRic := congrArg (ricci g hg) hdecomp
  rw [ricci_add g hg hG, ricci_kulkarniNomizu g hg hG hn₂ _ hP,
    ← ricci_eq_schouten g hg hn L] at hRic
  have hzero : ricci g hg (weyl g hg hn L) = 0 := by
    ext y t
    have h := congrArg (fun R : BilinForm ℝ V => R y t) hRic
    simp only [LinearMap.add_apply] at h
    simp only [LinearMap.zero_apply]
    linarith only [h]
  exact ⟨hW, (ricci_eq_zero_iff_isTotallyTraceFree g hg hG _ hW).mp hzero, hP, hdecomp⟩

/-- The Weyl tensor and the symmetric tensor in the decomposition are unique as a pair. -/
theorem existsUnique_ricciDecomposition (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hG : g.IsSymm) (hn : 3 ≤ Module.finrank ℝ V) (L : CovariantFour V)
    (hL : IsAlgebraicCurvature L) :
    ∃! p : CovariantFour V × BilinForm ℝ V,
      IsAlgebraicCurvature p.1 ∧ IsTotallyTraceFree g hg p.1 ∧ p.2.IsSymm ∧
        L = p.1 + kulkarniNomizu p.2 g := by
  refine ⟨(weyl g hg hn L, schouten g hg hn L), weyl_decomposition g hg hG hn L hL, ?_⟩
  rintro ⟨W, S⟩ ⟨_, hW, hS, hdecomp⟩
  change IsTotallyTraceFree g hg W at hW
  change S.IsSymm at hS
  change L = W + kulkarniNomizu S g at hdecomp
  have hn₂ : 2 ≤ Module.finrank ℝ V := Nat.le_trans (by decide) hn
  have hRic : ricci g hg L = ricci g hg (kulkarniNomizu S g) := by
    rw [hdecomp, ricci_add g hg hG, show ricci g hg W = 0 from hW ricciSlots, zero_add]
  have hScal := congrArg (metricTrace g hg) hRic
  change scalarCurvature g hg L = scalarCurvature g hg (kulkarniNomizu S g) at hScal
  rw [scalarCurvature_kulkarniNomizu g hg hG hn₂ S hS] at hScal
  have htrace : metricTrace g hg S =
      scalarCurvature g hg L / (2 * ((Module.finrank ℝ V : ℝ) - 1)) := by
    apply (eq_div_iff (twice_dimension_sub_one_ne_zero hn)).2
    rw [mul_comm, ← hScal]
  rw [ricci_kulkarniNomizu g hg hG hn₂ S hS, htrace] at hRic
  have hsub : ((Module.finrank ℝ V : ℝ) - 2) • S =
      ricci g hg L - (scalarCurvature g hg L /
        (2 * ((Module.finrank ℝ V : ℝ) - 1))) • g := by
    ext y t
    have h := congrArg (fun R : BilinForm ℝ V => R y t) hRic
    simp only [LinearMap.add_apply, LinearMap.smul_apply] at h
    simp only [LinearMap.sub_apply, LinearMap.smul_apply]
    exact eq_sub_of_add_eq h.symm
  have hs : S = schouten g hg hn L := by
    unfold schouten MetricTensorAlgebra.Specs.schouten
    dsimp only
    rw [← hsub, smul_smul,
      inv_mul_cancel₀ (dimension_sub_two_ne_zero hn), one_smul]
  have hw : W = weyl g hg hn L := by
    exact eq_sub_of_add_eq (by simpa only [hs] using hdecomp.symm)
  exact Prod.ext hw hs

end Geo0701.RicciDecomposition
