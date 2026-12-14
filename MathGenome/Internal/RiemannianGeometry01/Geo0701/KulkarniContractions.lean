import MathGenome.Internal.RiemannianGeometry01.Geo0701.MetricContractions
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-! Algebraic curvature and its metric contractions for C02.13. -/

namespace Geo0701.KulkarniContractions

open LinearMap (BilinForm)
open MetricTensorAlgebra MetricContractions

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

theorem isAlgebraicCurvature_kulkarniNomizu (S T : BilinForm ℝ V)
    (hS : S.IsSymm) (hT : T.IsSymm) :
    IsAlgebraicCurvature (kulkarniNomizu S T) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x y z t <;>
    simp only [kulkarniNomizu_apply, hS.eq, hT.eq] <;> ring

variable [FiniteDimensional ℝ V]

private theorem metricTrace_metric (g : BilinForm ℝ V) (hg : g.Nondegenerate) :
    metricTrace g hg g = (Module.finrank ℝ V : ℝ) := by
  have h : (sharp g hg).toLinearMap.comp g = LinearMap.id := by
    ext x
    exact (g.toDual hg).symm_apply_apply x
  change LinearMap.trace ℝ V ((sharp g hg).toLinearMap.comp g) = _
  rw [h, LinearMap.trace_id]

private theorem metricTrace_smulRight (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (f k : Module.Dual ℝ V) :
    metricTrace g hg (f.smulRight k) = f (sharp g hg k) := by
  have h : (sharp g hg).toLinearMap.comp (f.smulRight k) =
      f.smulRight (sharp g hg k) := by
    ext x
    simp
  change LinearMap.trace ℝ V ((sharp g hg).toLinearMap.comp (f.smulRight k)) = _
  rw [h, LinearMap.trace_smulRight]

theorem ricci_kulkarniNomizu (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hG : g.IsSymm) (_hn : 2 ≤ Module.finrank ℝ V) (S : BilinForm ℝ V)
    (hS : S.IsSymm) :
    ricci g hg (kulkarniNomizu S g) =
      ((Module.finrank ℝ V : ℝ) - 2) • S + (metricTrace g hg S) • g := by
  have hflat (x : V) : sharp g hg (g x) = x := (g.toDual hg).symm_apply_apply x
  have hsharp (f : Module.Dual ℝ V) : g (sharp g hg f) = f :=
    (g.toDual hg).apply_symm_apply f
  ext y t
  change contract g hg ricciSlots (kulkarniNomizu S g) y t = _
  rw [contract_apply]
  have hslice : contractionSlices ricciSlots (kulkarniNomizu S g) ![y, t] =
      g y t • S + S y t • g - (S t).smulRight (g y) - (g t).smulRight (S y) := by
    ext x z
    rw [ricciSlice_apply, kulkarniNomizu_apply]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, smul_eq_mul]
    rw [hS.eq t x, hG.eq t x]
    ring
  rw [hslice]
  have trace_sub (A B : BilinForm ℝ V) :
      metricTrace g hg (A - B) = metricTrace g hg A - metricTrace g hg B :=
    (metricTrace g hg).map_sub A B
  let A : BilinForm ℝ V := (S t).smulRight (g y)
  let B : BilinForm ℝ V := (g t).smulRight (S y)
  change metricTrace g hg (g y t • S + S y t • g - A - B) = _
  rw [trace_sub, trace_sub, map_add, map_smul, map_smul, metricTrace_metric]
  dsimp only [A, B]
  rw [metricTrace_smulRight, metricTrace_smulRight, hflat,
    hG.eq t (sharp g hg (S y)), hsharp, hS.eq t y]
  simp only [smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply]
  ring

theorem scalarCurvature_kulkarniNomizu (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hG : g.IsSymm) (hn : 2 ≤ Module.finrank ℝ V) (S : BilinForm ℝ V)
    (hS : S.IsSymm) :
    scalarCurvature g hg (kulkarniNomizu S g) =
      2 * ((Module.finrank ℝ V : ℝ) - 1) * metricTrace g hg S := by
  change metricTrace g hg (ricci g hg (kulkarniNomizu S g)) = _
  rw [ricci_kulkarniNomizu g hg hG hn S hS, map_add, map_smul, map_smul, metricTrace_metric]
  simp only [smul_eq_mul]
  ring

theorem ricci_isSymm (g : BilinForm ℝ V) (hg : g.Nondegenerate) (hG : g.IsSymm)
    (L : CovariantFour V) (hL : IsAlgebraicCurvature L) : (ricci g hg L).IsSymm := by
  obtain ⟨b, ε, hε, hb⟩ := exists_signedOrthonormalBasis g hg hG
  constructor
  intro y t
  rw [ricci_eq_sum_signed g hg b ε hε hb, ricci_eq_sum_signed g hg b ε hε hb]
  exact Finset.sum_congr rfl fun i _ => congrArg (ε i * ·) (hL.2.2.1 (b i) t (b i) y)

/-- With the two traced slots identified, the two copies either occur in
the same pair, or one in each pair in one of the listed orders. -/
private theorem contraction_orders : ∀ p : Equiv.Perm (Fin 4),
    let c := (![1, 2, 0, 0] : Fin 4 → Fin 3) ∘ p
    c 0 = c 1 ∨ c 2 = c 3 ∨
    c = ![0, 1, 0, 2] ∨ c = ![0, 2, 0, 1] ∨
    c = ![0, 1, 2, 0] ∨ c = ![0, 2, 1, 0] ∨
    c = ![1, 0, 0, 2] ∨ c = ![2, 0, 0, 1] ∨
    c = ![1, 0, 2, 0] ∨ c = ![2, 0, 1, 0] := by
  let : Fintype (Equiv.Perm (Fin 4)) := fintypePerm
  decide

private theorem compose_vector {X : Type*} (v : Fin 3 → X) (a b c d : Fin 3) :
    v ∘ ![a, b, c, d] = ![v a, v b, v c, v d] := by
  funext j
  fin_cases j <;> rfl

theorem ricci_eq_zero_iff_isTotallyTraceFree (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hG : g.IsSymm) (L : CovariantFour V) (hL : IsAlgebraicCurvature L) :
    ricci g hg L = 0 ↔ IsTotallyTraceFree g hg L := by
  refine ⟨?_, fun h => h ricciSlots⟩
  intro hRic p
  obtain ⟨b, ε, hε, hb⟩ := exists_signedOrthonormalBasis g hg hG
  ext y t
  rw [contract_apply, metricTrace_eq_sum_signed g hg b ε hε hb]
  have slice (a : V) :
      contractionSlices p L ![y, t] a a =
        L ((![a, y, t] : Fin 3 → V) ∘ ((![1, 2, 0, 0] : Fin 4 → Fin 3) ∘
          (p.symm.trans finSumFinEquiv))) := by
    change contractionSlices p L ![y, t] ((![a, a] : Fin 2 → V) 0)
      ((![a, a] : Fin 2 → V) 1) = _
    rw [contractionSlices_apply]
    congr 1
    funext j
    simp only [Function.comp_apply, Equiv.trans_apply]
    cases h : p.symm j with
    | inl k => fin_cases k <;> rfl
    | inr k => fin_cases k <;> rfl
  simp only [slice, LinearMap.zero_apply]
  have sum_zero (v w : V) : ∑ i, ε i * L ![b i, v, b i, w] = 0 := by
    rw [← ricci_eq_sum_signed g hg b ε hε hb, hRic]
    rfl
  rcases hL with ⟨h₁, h₂, _, _⟩
  let c := (![1, 2, 0, 0] : Fin 4 → Fin 3) ∘ (p.symm.trans finSumFinEquiv)
  change ∑ i, ε i * L ((![b i, y, t] : Fin 3 → V) ∘ c) = 0
  rcases contraction_orders (p.symm.trans finSumFinEquiv) with
    he | he | he | he | he | he | he | he | he | he
  · have hz (a : V) : L ((![a, y, t] : Fin 3 → V) ∘ c) = 0 := by
      let f := (![a, y, t] : Fin 3 → V) ∘ c
      have hf : f 0 = f 1 := congrArg (![a, y, t] : Fin 3 → V) he
      have htuple : f = ![f 0, f 1, f 2, f 3] := by
        funext j
        fin_cases j <;> rfl
      change L f = 0
      rw [htuple, ← hf]
      exact CharZero.eq_neg_self_iff.mp (h₁ (f 0) (f 0) (f 2) (f 3))
    simp [hz]
  · have hz (a : V) : L ((![a, y, t] : Fin 3 → V) ∘ c) = 0 := by
      let f := (![a, y, t] : Fin 3 → V) ∘ c
      have hf : f 2 = f 3 := congrArg (![a, y, t] : Fin 3 → V) he
      have htuple : f = ![f 0, f 1, f 2, f 3] := by
        funext j
        fin_cases j <;> rfl
      change L f = 0
      rw [htuple, ← hf]
      exact CharZero.eq_neg_self_iff.mp (h₂ (f 0) (f 1) (f 2) (f 2))
    simp [hz]
  · rw [show c = _ from he]
    simp only [compose_vector]
    exact sum_zero y t
  · rw [show c = _ from he]
    simp only [compose_vector]
    exact sum_zero t y
  · rw [show c = _ from he]
    simp only [compose_vector]
    change ∑ i, ε i * L ![b i, y, t, b i] = 0
    simp only [h₂ (b _) y (b _) t, mul_neg, Finset.sum_neg_distrib, sum_zero, neg_zero]
  · rw [show c = _ from he]
    simp only [compose_vector]
    change ∑ i, ε i * L ![b i, t, y, b i] = 0
    simp only [h₂ (b _) t (b _) y, mul_neg, Finset.sum_neg_distrib, sum_zero, neg_zero]
  · rw [show c = _ from he]
    simp only [compose_vector]
    change ∑ i, ε i * L ![y, b i, b i, t] = 0
    simp only [h₁ (b _) y (b _) t, mul_neg, Finset.sum_neg_distrib, sum_zero, neg_zero]
  · rw [show c = _ from he]
    simp only [compose_vector]
    change ∑ i, ε i * L ![t, b i, b i, y] = 0
    simp only [h₁ (b _) t (b _) y, mul_neg, Finset.sum_neg_distrib, sum_zero, neg_zero]
  · rw [show c = _ from he]
    simp only [compose_vector]
    change ∑ i, ε i * L ![y, b i, t, b i] = 0
    simp only [h₁ (b _) y t (b _), h₂ (b _) y (b _) t, neg_neg, sum_zero]
  · rw [show c = _ from he]
    simp only [compose_vector]
    change ∑ i, ε i * L ![t, b i, y, b i] = 0
    simp only [h₁ (b _) t y (b _), h₂ (b _) t (b _) y, neg_neg, sum_zero]

end Geo0701.KulkarniContractions
