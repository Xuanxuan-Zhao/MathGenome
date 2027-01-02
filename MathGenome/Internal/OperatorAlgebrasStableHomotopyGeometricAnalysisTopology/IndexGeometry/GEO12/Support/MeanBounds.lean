import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Bernstein
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanSpatialCommutation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanJetRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanCubicEstimate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanFixedChartBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
open IndexGeometry.GEO12.Parabolic Set Filter
namespace IndexGeometry.GEO12.MeanBounds
variable {M : Manifold} {m : ℕ}

private lemma root_bound {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x := by
  nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1)]

private lemma lower_bound {T s : ℝ} {y : ℕ → ℝ → M → ℝ}
    (hs : 0 ≤ s) (h0 : TailBound (y 0) 0 T) (k : ℕ)
    (low : ∀ j < k, TailBound (y j) s T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, j = 0 ∨ j < k → ∀ t ∈ Ico s T, ∀ x, y j t x ≤ B := by
  induction k with
  | zero =>
    obtain ⟨B,hB⟩ := h0
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    rintro j hj t ht x
    obtain rfl : j = 0 := by omega
    exact (hB t ⟨hs.trans ht.1,ht.2⟩ x).trans (le_max_left _ _)
  | succ k ih =>
    obtain ⟨B,hB,h⟩ := ih (fun j hj => low j (by omega))
    obtain ⟨D,hD⟩ := low k (by omega)
    refine ⟨max B D,hB.trans (le_max_left _ _),fun j hj t ht x => ?_⟩
    by_cases e : j = k
    · subst j
      exact (hD t ht x).trans (le_max_right _ _)
    exact (h j (by omega) t ht x).trans (le_max_left _ _)

private lemma product_bound (z : ℕ → ℝ) (hn : ∀ i, 0 ≤ z i) {k a b c : ℕ}
    (h : a+b+c = k) {B : ℝ} (hB : 0 ≤ B) (low : ∀ i, i = 0 ∨ i < k → z i ≤ B) :
    z a * z b * z c ≤ B * B * (B + z k) := by
  have all : ∀ i ≤ k, z i ≤ B + z k := by
    intro i hi
    rcases hi.eq_or_lt with rfl|hl
    · exact le_add_of_nonneg_left hB
    exact (low i (.inr hl)).trans (le_add_of_nonneg_right (hn _))
  by_cases ha : a = k
  · rw [show z a * z b * z c = z b * z c * z a by ring]
    exact mul_le_mul (mul_le_mul (low b (by omega)) (low c (by omega)) (hn _) hB)
      (all a (by omega)) (hn _) (mul_nonneg hB hB)
  by_cases hb : b = k
  · rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul (low a (by omega)) (low c (by omega)) (hn _) hB)
      (all b (by omega)) (hn _) (mul_nonneg hB hB)
  exact mul_le_mul (mul_le_mul (low a (by omega)) (low b (by omega)) (hn _) hB)
    (all c (by omega)) (hn _) (mul_nonneg hB hB)

theorem derivativeBounds {T : ℝ} {g : ℝ → RiemannianMetric M} {y : ℕ → ℝ → M → ℝ}
    (cl : Closed M)
    (hc : ∀ k, ContinuousOn (Function.uncurry (y k)) (Ico 0 T ×ˢ univ))
    (hs : ∀ k t, t ∈ Ioo 0 T → ScalarOn M univ (y k t))
    (hn : ∀ k t, t ∈ Ico 0 T → ∀ x, 0 ≤ y k t x)
    (h0 : TailBound (y 0) 0 T) (he : Cubic T g y) :
    ∀ k s, 0 < s → TailBound (y k) s T := by
  apply metricBernstein cl T g y hc hs hn h0
  intro k s hpos _ low
  obtain ⟨D,hD,hd⟩ := lower_bound hpos h0 k low
  let B := 1 + D
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨C,hC,h⟩ := he k
  refine ⟨C * B * B * (B + 1), by positivity, fun t ht x => ?_⟩
  have ht' : t ∈ Ioo 0 T := ⟨hpos.trans_lt ht.1,ht.2⟩
  obtain ⟨d,hd',a,b,c,habc,err⟩ := h t ht' x
  refine ⟨d,hd',?_⟩
  let z := fun i => Real.sqrt (y i t x)
  have hz : ∀ i, 0 ≤ z i := fun i => Real.sqrt_nonneg _
  have hy : ∀ i, 0 ≤ y i t x := fun i => hn i t ⟨ht'.1.le,ht'.2⟩ x
  have prod := product_bound z hz habc hB (fun i hi =>
    (root_bound (hy i)).trans (add_le_add_right (hd i hi t ⟨ht.1.le,ht.2⟩ x) 1))
  have hk : z k * (B + z k) ≤ (B + 1) * (1 + y k t x) := by
    have sq : z k ^ 2 = y k t x := Real.sq_sqrt (hy k)
    nlinarith [mul_le_mul_of_nonneg_left (root_bound (hy k)) hB]
  rw [le_sub_iff_add_le]
  calc
    _ ≤ _ := (le_abs_self _).trans err
    _ = C * z k * (z a * z b * z c) := by unfold z; ring
    _ ≤ C * z k * (B * B * (B + z k)) :=
      mul_le_mul_of_nonneg_left prod (mul_nonneg hC (hz k))
    _ = C * B * B * (z k * (B + z k)) := by ring
    _ ≤ C * B * B * ((B + 1) * (1 + y k t x)) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring

private lemma smoothPush {f : M → Ambient m} (hf : hypersurface f)
    {U : Set M} {X : TangentField M} (hX : VectorFieldOn M U X) :
    ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ (fun x => differential f x (X x)) U := by
  have h := hf.2.2.1.contMDiff_tangentMap (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace (Ambient m) 𝓘(ℝ, Ambient m)).comp_contMDiffOn
    (h.comp_contMDiffOn hX)

def sliceMetric {f : M → Ambient m} (hf : hypersurface f) : RiemannianMetric M where
  g x := (innerₗ (Ambient m)).compl₁₂ (mfderiv M.model 𝓘(ℝ, Ambient m) f x).toLinearMap
    (mfderiv M.model 𝓘(ℝ, Ambient m) f x).toLinearMap
  symm x u v := real_inner_comm (differential f x v) (differential f x u)
  positive x v hv := by
    change 0 < ⟪differential f x v, differential f x v⟫_ℝ
    exact real_inner_self_pos.mpr (fun he => hv (hf.2.2.2 x (he.trans (map_zero _).symm)))
  smooth U _ X Y hX hY := by
    have h : ContDiff ℝ ∞ (fun p : Ambient m × Ambient m => ⟪p.1,p.2⟫_ℝ) :=
      contDiff_fst.inner ℝ contDiff_snd
    exact (contMDiff_iff_contDiff.mpr h).comp_contMDiffOn
      ((smoothPush hf hX).prodMk_space (smoothPush hf hY))

theorem existsInduced {I : Set ℝ} {F : ℝ → M → Ambient m} (hf : smoothMCF I F) :
    ∃ g, Induced F I g := by
  classical
  obtain ⟨a,ha⟩ := hf.2.1.nonempty
  refine ⟨fun t => if h : t ∈ I then sliceMetric (hf.2.2.2 t h).1 else
    sliceMetric (hf.2.2.2 a ha).1, ?_⟩
  intro t ht x v w
  simp only [ht, ↓reduceDIte]
  rfl

theorem baseBound {T : ℝ} {F : ℝ → M → Ambient m} {g : ℝ → RiemannianMetric M}
    {y : ℕ → ℝ → M → ℝ} (hg : Induced F (Ico 0 T) g)
    (hy : ∀ t ∈ Ico 0 T, ∀ x, ∃ N : M → Ambient m, unitNormal (F t) x (N x) ∧
      y 0 t x = energy (g t) (F t) N 0 x)
    (h : BoundedForm F (Ico 0 T)) : TailBound (y 0) 0 T := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun t ht x => ?_⟩
  obtain ⟨N,hN,eq⟩ := hy t ht x
  have hG : gram (g t) x (basis x) = inducedGram (F t) x (basis x) := by
    ext i j
    exact hg t ht x _ _
  rw [eq]
  simp only [energy,pairing,traceMetric,hG,jet]
  exact hB t ht x (N x) hN

open private factor swapFactors from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Maximum

/-- Factor the full tensor contraction into a dot product, even for arrays
which have not yet been shown to be multilinear. -/
theorem pairingFactors (g : RiemannianMetric M) (x : M) (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ((Fin k → Tangent M x) → ℝ) → ι → ℝ),
      ∀ A B, pairing g x k A B = ∑ r, L A r * L B r := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,fun A _ => A Fin.elim0,fun A B => ?_⟩
    simp [pairing]
  | succ k ih =>
    obtain ⟨ι,fi,L,hL⟩ := ih
    obtain ⟨n,W,hW⟩ := factor (LocalMetric.pos g x).inv.posSemidef
    refine ⟨Fin n × ι,inferInstance,fun A r =>
      ∑ i, W r.1 i * L (fun V => A (Fin.cons (basis x i) V)) r.2,fun A B => ?_⟩
    rw [pairing,traceMetric,swapFactors hW,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hL,Finset.mul_sum,Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem energy_nonneg (g : RiemannianMetric M) (f N : M → Ambient m) (k : ℕ) (x : M) :
    0 ≤ energy g f N k x := by
  obtain ⟨ι,fi,L,h⟩ := pairingFactors g x (2+k)
  rw [energy,h]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem pairing_sq_le (g : RiemannianMetric M) (x : M) (k : ℕ)
    (A B : (Fin k → Tangent M x) → ℝ) :
    pairing g x k A B ^ 2 ≤ pairing g x k A A * pairing g x k B B := by
  obtain ⟨ι,fi,L,h⟩ := pairingFactors g x k
  rw [h,h,h]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (L A) (L B)

theorem boundsOfCubic {T : ℝ} {F : ℝ → M → Ambient m} {g : ℝ → RiemannianMetric M}
    {y : ℕ → ℝ → M → ℝ} (cl : Closed M) (hg : Induced F (Ico 0 T) g)
    (hy : ∀ t ∈ Ico 0 T, ∀ x, (∃ N, LocalNormal F (Ico 0 T) t x N) ∧
        ∀ N, LocalNormal F (Ico 0 T) t x N → ∀ k, y k t x = energy (g t) (F t) (N t) k x)
    (hc : ∀ k, ContinuousOn (Function.uncurry (y k)) (Ico 0 T ×ˢ univ))
    (hs : ∀ k t, t ∈ Ioo 0 T → ScalarOn M univ (y k t))
    (he : Cubic T g y) (hb : BoundedForm F (Ico 0 T)) :
    ∀ k s, 0 < s → TailBound (y k) s T := by
  refine derivativeBounds cl hc hs ?_ (baseBound hg ?_ hb) he
  · intro k t ht x
    obtain ⟨⟨N,hN⟩,eq⟩ := hy t ht x
    rw [eq N hN k]
    exact energy_nonneg _ _ _ _ _
  · intro t ht x
    obtain ⟨⟨N,hN⟩,eq⟩ := hy t ht x
    exact ⟨N t,hN.2.self_of_nhdsWithin ⟨ht,mem_univ x⟩,eq N hN 0⟩

section Trace
variable (g : RiemannianMetric M) (x : M)
local notation "b" => basis x
local notation "G" => gram g x (basis x)

theorem trace_pair (A : Tangent M x → Tangent M x → ℝ) :
    pairing g x 2 (fun V => A (V 0) (V 1)) (fun V => g.g x (V 0) (V 1)) =
      traceMetric g x A := by
  simp only [pairing,traceMetric,Fin.cons_zero,Fin.cons_one]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h := LocalMetric.dual g x (A (b i)) j
  simp only [sharp,map_sum,map_smul,smul_eq_mul] at h
  rw [Finset.sum_comm]
  simpa only [LocalMetric.sym g x, mul_assoc,mul_left_comm,mul_comm] using h

theorem trace_self : traceMetric g x (fun u v => g.g x u v) = M.dim := by
  have e := Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp
    (LocalMetric.pos g x).isUnit)
  have h := congrArg Matrix.trace e
  rw [Matrix.trace_one] at h
  unfold traceMetric
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,gram,Matrix.of_apply,
    g.symm x,Fintype.card_fin] using h

def twoSlots (A : Tangent M x → Tangent M x → ℝ) (V : Fin 2 → Tangent M x) :=
  A (V 0) (V 1)

def rankOne (v u w : Tangent M x) := g.g x v u * g.g x v w

lemma contract_eval (v : Tangent M x) (f : Tangent M x → ℝ)
    (hf : f v = ∑ i, ((basis x).repr v) i * f (b i)) :
    (∑ i, ∑ j, (G)⁻¹ i j * (f (b i) * g.g x v (b j))) = f v := by
  have h : g.g x v (sharp g x f) = f v := by
    conv_lhs => rw [← (basis x).sum_repr v]
    simp only [map_sum, LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,LocalMetric.dual]
    exact hf.symm
  simp only [sharp,map_sum,map_smul,smul_eq_mul] at h
  rw [Finset.sum_comm]
  simpa only [LocalMetric.sym g x, mul_assoc,mul_left_comm,mul_comm] using h

lemma rank_pair (v : Tangent M x) (A : Tangent M x → Tangent M x → ℝ)
    (h₁ : A v v = ∑ i, ((basis x).repr v) i * A (b i) v)
    (h₂ : ∀ u, A u v = ∑ i, ((basis x).repr v) i * A u (b i)) :
    pairing g x 2 (twoSlots x A) (twoSlots x (rankOne g x v)) = A v v := by
  simp only [pairing,twoSlots,rankOne,traceMetric,Fin.cons_zero,Fin.cons_one]
  refine Eq.trans ?_ (contract_eval g x v (fun u => A u v) h₁)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← contract_eval g x v (A (b i)) (h₂ _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

lemma rank_self (v : Tangent M x) :
    pairing g x 2 (twoSlots x (rankOne g x v)) (twoSlots x (rankOne g x v)) =
      g.g x v v ^ 2 := by
  have hv : g.g x v v = ∑ i, ((basis x).repr v) i * g.g x v (b i) := by
    conv_lhs => rhs; rw [← (basis x).sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [sq]
  refine rank_pair g x v (rankOne g x v) ?_ ?_
  · unfold rankOne
    conv_lhs => lhs; rw [hv]
    simp only [Finset.sum_mul,mul_assoc]
  · intro u
    unfold rankOne
    conv_lhs => rhs; rw [hv]
    simp only [Finset.mul_sum,mul_left_comm]
end Trace

open private formRep sliceRep normalEx rep pt meanEq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

section Variation
variable {I : Set ℝ} {F : ℝ → M → Ambient m} {t : ℝ}

lemma rank_form (hf : smoothMCF I F) (ht : t ∈ I) (g : RiemannianMetric M)
    (x : M) (n : Ambient m) (v : Tangent M x) :
    pairing g x 2 (twoSlots x (flowSecondForm (F t) x n)) (twoSlots x (rankOne g x v)) =
      flowSecondForm (F t) x n v v := by
  let D := fderiv ℝ (fderiv ℝ (rep (F t) x)) (pt x)
  let E := (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model x) x).toLinearMap
  let L := (innerₗ (Ambient m)).flip n
  have expand (l : Tangent M x →ₗ[ℝ] ℝ) :
      l v = ∑ i, ((basis x).repr v) i * l (basis x i) := by
    conv_lhs => rw [← (basis x).sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul]
  apply rank_pair
  · simp only [formRep (sliceRep hf ht x)]
    exact expand (L.comp ((D.flip (E v)).toLinearMap.comp E))
  · intro u
    simp only [formRep (sliceRep hf ht x)]
    exact expand (L.comp ((D (E u)).toLinearMap.comp E))

lemma variationBound (hf : smoothMCF I F) (hp : normalParametrization I F)
    (hb : BoundedForm F I) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ t ∈ I, ∀ x, ‖meanVector (F t) x‖ ≤ L ∧ ∀ v, ∃ d : ℝ,
      HasDerivWithinAt (fun s => ‖differential (F s) x v‖ ^ 2) d I t ∧
      |d| ≤ K * ‖differential (F t) x v‖ ^ 2 := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨g,hg⟩ := existsInduced hf
  let R := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  refine ⟨2 * Real.sqrt (R * M.dim) * Real.sqrt R, Real.sqrt (R*M.dim), by positivity, by positivity, fun t ht x => ?_⟩
  obtain ⟨n,hn⟩ := normalEx (hf.2.2.2 t ht).1 x
  let A := flowSecondForm (F t) x n
  let P := twoSlots x A
  let Q := twoSlots x (fun u w => (g t).g x u w)
  have hG : gram (g t) x (basis x) = inducedGram (F t) x (basis x) := by
    ext i j
    exact hg t ht x _ _
  have hA : pairing (g t) x 2 P P ≤ R := by
    apply le_trans _ (le_max_left B 0)
    simp only [P,twoSlots,pairing,traceMetric,hG]
    exact hB t ht x n hn
  have hH : |scalarMean (F t) x n| ≤ Real.sqrt (R * M.dim) := by
    have cs := pairing_sq_le (g t) x 2 P Q
    unfold P Q twoSlots at cs
    rw [trace_pair,trace_pair (g t) x (fun u w => (g t).g x u w),trace_self] at cs
    have e : traceMetric (g t) x A = scalarMean (F t) x n := by
      rw [traceMetric,hG]; rfl
    rw [e] at cs
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le
      (Real.sqrt_le_sqrt (cs.trans (mul_le_mul_of_nonneg_right hA (by positivity))))
  refine ⟨?_,fun v => ?_⟩
  · rw [meanEq hf hp ht hn,norm_smul,hn.1,mul_one,Real.norm_eq_abs]
    exact hH
  have hv : |A v v| ≤ Real.sqrt R * ‖differential (F t) x v‖ ^ 2 := by
    have cs := pairing_sq_le (g t) x 2 P (twoSlots x (rankOne (g t) x v))
    unfold P A at cs
    rw [rank_form hf ht,rank_self,hg t ht,real_inner_self_eq_norm_sq] at cs
    have h := Real.sqrt_le_sqrt (cs.trans (mul_le_mul_of_nonneg_right hA (sq_nonneg _)))
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul hR,Real.sqrt_sq (sq_nonneg _)] at h
    exact h
  have law := MeanVariation.metricLaw hf hp t ht x n hn v v
  simp only [real_inner_self_eq_norm_sq] at law
  refine ⟨_,law,?_⟩
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc _ (Real.sqrt R)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num)) hv (abs_nonneg _) (by positivity)

end Variation

private lemma expCompare {f : ℝ → ℝ} {K T t : ℝ} (ht : t ∈ Ico 0 T)
    (h : ∀ r ∈ Ico 0 T, ∃ d, HasDerivWithinAt f d (Ico 0 T) r ∧ 0 ≤ K * f r + d) :
    f 0 ≤ Real.exp (K * t) * f t := by
  let u := fun r => Real.exp (K * r) * f r
  have hu : ∀ r ∈ Ico 0 T, ∃ a, HasDerivWithinAt u a (Ico 0 T) r ∧ 0 ≤ a := by
    intro r hr
    obtain ⟨d,hd,hpos⟩ := h r hr
    have hw : HasDerivAt (fun s => K * s) K r := by
      simpa using (hasDerivAt_id' r).const_mul K
    refine ⟨_,hw.exp.hasDerivWithinAt.mul hd,?_⟩
    simpa only [mul_add,mul_assoc] using mul_nonneg (Real.exp_pos (K*r)).le hpos
  have mono : MonotoneOn u (Ico 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · intro r hr
      obtain ⟨a,ha,_⟩ := hu r hr
      exact ha.continuousWithinAt
    · intro r hr
      obtain ⟨a,ha,_⟩ := hu r (interior_subset hr)
      exact ha.differentiableWithinAt.mono interior_subset
    · intro r hr
      obtain ⟨a,ha,hpos⟩ := hu r (interior_subset hr)
      rwa [(ha.hasDerivAt (mem_interior_iff_mem_nhds.mp hr)).deriv]
  simpa [u] using mono (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,ht.1.trans_lt ht.2⟩) ht ht.1

theorem metricComparison {T : ℝ} {F : ℝ → M → Ambient m} (hf : smoothMCF (Ico 0 T) F)
    (hp : normalParametrization (Ico 0 T) F) (hb : BoundedForm F (Ico 0 T)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x v,
      ‖differential (F 0) x v‖ ≤ C * ‖differential (F t) x v‖ ∧
      ‖differential (F t) x v‖ ≤ C * ‖differential (F 0) x v‖ := by
  obtain ⟨K,_,hK,_,h⟩ := variationBound hf hp hb
  refine ⟨Real.sqrt (Real.exp (K*T)),by positivity,fun t ht x v => ?_⟩
  let f := fun r => ‖differential (F r) x v‖ ^ 2
  have lower : f 0 ≤ Real.exp (K*t) * f t := by
    apply expCompare ht
    intro r hr
    obtain ⟨d,hd,he⟩ := (h r hr x).2 v
    exact ⟨d,hd,by unfold f; linarith [(abs_le.mp he).1]⟩
  have upper : -f 0 ≤ Real.exp (-K*t) * -f t := by
    refine expCompare (f := fun r => -f r) ht ?_
    intro r hr
    obtain ⟨d,hd,he⟩ := (h r hr x).2 v
    exact ⟨-d,hd.neg,by unfold f; linarith [(abs_le.mp he).2]⟩
  rw [neg_mul,Real.exp_neg,mul_neg,neg_le_neg_iff,inv_mul_le_iff₀ (Real.exp_pos _)] at upper
  have bound (a b : ℝ) (e : f a ≤ Real.exp (K*t) * f b) :
      ‖differential (F a) x v‖ ≤ Real.sqrt (Real.exp (K*T)) * ‖differential (F b) x v‖ := by
    have l := Real.sqrt_le_sqrt (e.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hK)) (show 0 ≤ f b from sq_nonneg _)))
    simpa only [f,Real.sqrt_mul (Real.exp_pos _).le,Real.sqrt_sq (norm_nonneg _)] using l
  exact ⟨bound 0 t lower,bound t 0 upper⟩

open private firstRep invSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

theorem immersionOfLimit {T : ℝ} {F : ℝ → M → Ambient m} (hf : smoothMCF (Ico 0 T) F)
    (hp : normalParametrization (Ico 0 T) F) (hb : BoundedForm F (Ico 0 T))
    {f : M → Ambient m} (hs : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ f)
    (hl : ∀ x : M, let e := extChartAt M.model x
      TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ 1 (F t ∘ e.symm))
        (iteratedFDeriv ℝ 1 (f ∘ e.symm)) (𝓝[<] T) e.target) :
    hypersurface f := by
  obtain ⟨a,ha⟩ := hf.2.1.nonempty
  have hT := ha.1.trans_lt ha.2
  have h0 := (hf.2.2.2 0 ⟨le_rfl,hT⟩).1
  obtain ⟨C,_,hC⟩ := metricComparison hf hp hb
  refine ⟨h0.1,h0.2.1,hs,fun x u v huv => ?_⟩
  let w := u - v
  have hw : differential f x w = 0 := by
    unfold w differential
    rw [map_sub]
    exact sub_eq_zero.mpr huv
  have hch := mem_extChartAt_source (I := M.model) x
  have hrep : DifferentiableAt ℝ (rep f x) (pt x) :=
    (contMDiffAt_iff_contDiffAt.mp ((hs _).comp _ (invSmooth h0.2.1 x))).differentiableAt
      (by simp)
  have htend : Tendsto (fun t => differential (F t) x w) (𝓝[<] T) (𝓝 (differential f x w)) := by
    let V : Fin 1 → Model M := fun _ => components x x w
    have ht := (hl x).tendsto_at ((extChartAt M.model x).map_source hch)
    have hev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model M)
      (Ambient m) V).continuous.continuousAt.tendsto.comp ht
    simp only [Function.comp_def,ContinuousMultilinearMap.apply_apply,iteratedFDeriv_one_apply] at hev
    rw [firstRep hch hrep]
    apply hev.congr'
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact (firstRep hch ((sliceRep hf ht x).differentiableAt (by simp)) w).symm
  have le : ‖differential (F 0) x w‖ ≤ C * ‖differential f x w‖ :=
    ge_of_tendsto (htend.norm.const_mul C)
      (eventually_of_mem (Ico_mem_nhdsLT hT) fun t ht => (hC t ht x w).1)
  rw [hw,norm_zero,mul_zero] at le
  have hz := norm_le_zero_iff.mp le
  exact sub_eq_zero.mp (h0.2.2.2 x (hz.trans (map_zero _).symm))

theorem positionLimit {T : ℝ} {F : ℝ → M → Ambient m} (hf : smoothMCF (Ico 0 T) F)
    (hp : normalParametrization (Ico 0 T) F) (hb : BoundedForm F (Ico 0 T)) :
    ∃ (f : M → Ambient m) (L : ℝ), 0 ≤ L ∧
      (∀ x, Tendsto (fun t => F t x) (𝓝[<] T) (𝓝 (f x))) ∧
      ∀ t ∈ Ico 0 T, ∀ x, ‖f x - F t x‖ ≤ L * (T - t) := by
  obtain ⟨a,ha⟩ := hf.2.1.nonempty
  have hT := ha.1.trans_lt ha.2
  obtain ⟨_,L,_,hL,h⟩ := variationBound hf hp hb
  have hlim : ∀ x, ∃ z, Tendsto (fun t => F t x) (𝓝[<] T) (𝓝 z) := by
    intro x
    have lip : LipschitzOnWith ⟨L,hL⟩ (fun t => F t x) (Ico 0 T) :=
      (convex_Ico _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun t ht => hp t ht x) (fun t ht => (h t ht x).1)
    have hc : Cauchy (𝓝[<] T) := cauchy_nhds.mono nhdsWithin_le_nhds
    exact cauchy_iff_exists_le_nhds.mp (hc.map_of_le lip.uniformContinuousOn
      (le_principal_iff.mpr (Ico_mem_nhdsLT hT)))
  choose f hf' using hlim
  refine ⟨f,L,hL,hf',fun t ht x => ?_⟩
  have hsub : Tendsto (fun r => L * ‖r - t‖) (𝓝[<] T) (𝓝 (L * (T - t))) := by
    have hl : Tendsto (fun r : ℝ => r) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa only [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht.2)] using
      (hl.sub_const t).norm.const_mul L
  apply le_of_tendsto_of_tendsto ((hf' x).sub_const (F t x)).norm hsub
  filter_upwards [Ico_mem_nhdsLT hT] with r hr
  exact (convex_Ico _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => hp s hs x) (fun s hs => (h s hs x).1) ht hr

theorem uniformPositionLimit {T : ℝ} {F : ℝ → M → Ambient m} (hf : smoothMCF (Ico 0 T) F)
    (hp : normalParametrization (Ico 0 T) F) (hb : BoundedForm F (Ico 0 T)) :
    ∃ f, Continuous f ∧ TendstoUniformly F f (𝓝[<] T) := by
  obtain ⟨a,ha⟩ := hf.2.1.nonempty
  have hT := ha.1.trans_lt ha.2
  obtain ⟨f,L,_,_,he⟩ := positionLimit hf hp hb
  have hu : TendstoUniformly F f (𝓝[<] T) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hl : Tendsto (fun r : ℝ => r) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    have hzero : Tendsto (fun r => L * (T-r)) (𝓝[<] T) (𝓝 0) := by
      simpa using (hl.const_sub T).const_mul L
    filter_upwards [Ico_mem_nhdsLT hT,hzero.eventually (gt_mem_nhds hε)] with t ht heps x
    rw [dist_eq_norm]
    exact (he t ht x).trans_lt heps
  refine ⟨f,hu.continuous (Eventually.frequently ?_),hu⟩
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact (hf.2.2.2 t ht).1.2.2.1.continuous

section Endpoint
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
open Metric

private lemma derivative_small {u : E → G} {x : E} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hu : ∀ z ∈ closedBall x δ, DifferentiableAt ℝ u z)
    (hb : ∀ z ∈ closedBall x δ, ‖u z‖ ≤ ε * δ / 8)
    (hd : ∀ z ∈ closedBall x δ, ‖fderiv ℝ u z - fderiv ℝ u x‖ ≤ ε / 4) :
    ‖fderiv ℝ u x‖ < ε := by
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
  intro v hv
  let y := x + δ • v
  have hy : y - x = δ • v := add_sub_cancel_left _ _
  have hnorm : ‖y-x‖ = δ := by rw [hy,norm_smul,Real.norm_of_nonneg hδ.le,hv,mul_one]
  have hxy : y ∈ closedBall x δ := by rw [mem_closedBall,dist_eq_norm,hnorm]
  have hx := mem_closedBall_self (x := x) hδ.le
  have est := (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le' hu hd hx hxy
  have ht := norm_sub_le (u y - u x) (u y - u x - fderiv ℝ u x (y-x))
  rw [sub_sub_cancel] at ht
  rw [hnorm,hy,map_smul] at est
  rw [hy,map_smul,norm_smul,Real.norm_of_nonneg hδ.le] at ht
  apply le_of_mul_le_mul_left _ hδ
  linarith only [ht,est,hb x hx,hb y hxy,norm_sub_le (u y) (u x)]

variable {ι : Type} {l : Filter ι} {U : Set E} {u : ι → E → G} {v : E → G}

private lemma cauchyDerivative {a : E} {r B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (hu : UniformCauchySeqOn u l (closedBall a r))
    (hd : ∀ᶠ i in l, ∀ z ∈ closedBall a r, DifferentiableAt ℝ (u i) z ∧
      DifferentiableAt ℝ (fderiv ℝ (u i)) z ∧ ‖fderiv ℝ (fderiv ℝ (u i)) z‖ ≤ B) :
    UniformCauchySeqOn (fun i => fderiv ℝ (u i)) l (ball a (r/2)) := by
  intro S hS
  obtain ⟨ε,hε,h⟩ := mem_uniformity_dist.mp hS
  let δ := min (r/2) (ε / (8*B))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : B * δ ≤ ε / 8 := by
    have := (le_div_iff₀ (by positivity : 0 < 8*B)).mp (show δ ≤ ε / (8*B) from min_le_right _ _)
    linarith
  filter_upwards [hu _ (dist_mem_uniformity (by positivity : 0 < ε * δ / 8)),
    hd.prod_mk hd] with ij hs hdij x hx
  apply h
  rw [dist_eq_norm]
  have sub : closedBall x δ ⊆ closedBall a r := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    rw [mem_ball] at hx
    linarith [dist_triangle z x a,show δ ≤ r/2 from min_le_left _ _]
  have hx' := sub (mem_closedBall_self hδ.le)
  obtain ⟨hi,hj⟩ := hdij
  rw [← fderiv_sub (hi x hx').1 (hj x hx').1]
  refine derivative_small hδ hε (fun z hz => (hi z (sub hz)).1.sub (hj z (sub hz)).1) ?_ ?_
  · intro z hz
    have hdist : dist (u ij.1 z) (u ij.2 z) < ε * δ / 8 := hs z (sub hz)
    rw [dist_eq_norm] at hdist
    exact hdist.le
  · intro z hz
    rw [fderiv_sub (hi z (sub hz)).1 (hj z (sub hz)).1,
      fderiv_sub (hi x hx').1 (hj x hx').1, sub_sub_sub_comm]
    have hi' := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => (hi p hp).2.1) (fun p hp => (hi p hp).2.2) hx' (sub hz)
    have hj' := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => (hj p hp).2.1) (fun p hp => (hj p hp).2.2) hx' (sub hz)
    rw [mem_closedBall,dist_eq_norm] at hz
    exact (norm_sub_le _ _).trans (by linarith only [hi',hj',he,mul_le_mul_of_nonneg_left hz hB.le])

variable [ProperSpace E] [CompleteSpace G] [NeBot l]

private def ChartBounds (u : ι → E → G) (l : Filter ι) (U : Set E) :=
  ∀ K ⊆ U, IsCompact K → ∀ k : ℕ, ∃ B : ℝ,
    ∀ᶠ i in l, ∀ z ∈ K, ‖iteratedFDeriv ℝ k (u i) z‖ ≤ B

private lemma derivativeLimit (ho : IsOpen U)
    (hs : ∀ᶠ i in l, ContDiffOn ℝ ∞ (u i) U)
    (hb : ChartBounds u l U) (hl : TendstoLocallyUniformlyOn u v l U) :
    DifferentiableOn ℝ v U ∧
    TendstoLocallyUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ v) l U := by
  let D := fun x => limUnder l (fun i => fderiv ℝ (u i) x)
  have hD : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (u i)) D l U := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro a ha
    obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
    obtain ⟨B,hB⟩ := hb _ hsub (isCompact_closedBall _ _) 2
    have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hl _
      hsub (isCompact_closedBall _ _)
    have hc : UniformCauchySeqOn (fun i => fderiv ℝ (u i)) l (ball a (r/2)) := by
      apply cauchyDerivative hr (B := max 1 B) (by positivity) hconv.uniformCauchySeqOn
      filter_upwards [hs,hB] with i hi hbi z hz
      have smooth := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hi
      refine ⟨(smooth.1 z (hsub hz)).differentiableAt (ho.mem_nhds (hsub hz)),
        ((smooth.2.differentiableOn (by simp)) z (hsub hz)).differentiableAt
          (ho.mem_nhds (hsub hz)),?_⟩
      have h := hbi z hz
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
      exact h.trans (le_max_right _ _)
    exact ⟨_,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),
      hc.tendstoUniformlyOn_of_tendsto fun x hx =>
        tendsto_nhds_limUnder (cauchy_iff_exists_le_nhds.mp (hc.cauchy_map hx))⟩
  have der (x : E) (hx : x ∈ U) : HasFDerivAt v (D x) x := by
    have h := tendstoLocallyUniformlyOn_iff_filter.mp hD x hx
    rw [ho.nhdsWithin_eq hx] at h
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := u) h ?_
      (eventually_of_mem (ho.mem_nhds hx) fun z hz => hl.tendsto_at hz)
    filter_upwards [hs.prod_mk (eventually_mem_set.mpr (ho.mem_nhds hx))] with p hp
    exact ((hp.1.differentiableOn (by simp) _ hp.2).differentiableAt
      (ho.mem_nhds hp.2)).hasFDerivAt
  exact ⟨fun x hx => (der x hx).differentiableAt.differentiableWithinAt,
    hD.congr_right fun x hx => (der x hx).fderiv.symm⟩

private lemma chartLimit (ho : IsOpen U)
    (hs : ∀ᶠ i in l, ContDiffOn ℝ ∞ (u i) U)
    (hb : ChartBounds u l U) (hl : TendstoLocallyUniformlyOn u v l U) (k : ℕ) :
    ContDiffOn ℝ k v U ∧
    TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ k (u i)) (iteratedFDeriv ℝ k v) l U := by
  induction k generalizing G with
  | zero =>
    have hd := (derivativeLimit ho hs hb hl).1
    refine ⟨by simpa only [Nat.cast_zero,contDiffOn_zero] using hd.continuousOn,?_⟩
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn hl
  | succ k ih =>
    obtain ⟨hd,hder⟩ := derivativeLimit ho hs hb hl
    have hs' : ∀ᶠ i in l, ContDiffOn ℝ ∞ (fderiv ℝ (u i)) U :=
      hs.mono fun _ hi => ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hi).2
    have hb' : ChartBounds (fun i => fderiv ℝ (u i)) l U := by
      intro K hK hc j
      simp only [norm_iteratedFDeriv_fderiv]
      exact hb K hK hc (j+1)
    obtain ⟨hc,hc'⟩ := ih hs' hb' hder
    constructor
    · rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
      exact ⟨hd,by simp,hc⟩
    · have eq (w : E → G) : iteratedFDeriv ℝ (k+1) w =
          (continuousMultilinearCurryRightEquiv' ℝ k E G).symm ∘ iteratedFDeriv ℝ k (fderiv ℝ w) :=
        funext fun _ => iteratedFDeriv_succ_eq_comp_right
      simp_rw [eq]
      exact (continuousMultilinearCurryRightEquiv' ℝ k E G).symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn hc'
end Endpoint

theorem smoothLimitOfFixed {T : ℝ} {F : ℝ → M → Ambient m} (hf : smoothMCF (Ico 0 T) F)
    (hp : normalParametrization (Ico 0 T) F) (hb : BoundedForm F (Ico 0 T))
    (hfix : FixedBounds F T) : SmoothLimit F T := by
  obtain ⟨b,hb'⟩ := hf.2.1.nonempty
  have hT := hb'.1.trans_lt hb'.2
  obtain ⟨f,_,hlim⟩ := uniformPositionLimit hf hp hb
  have ho := MeanFixedChartBounds.targetOpen (hf.2.2.2 b hb').1.2.1
  have hchart (a : M) (k : ℕ) :
      let e := extChartAt M.model a
      ContDiffOn ℝ k (f ∘ e.symm) e.target ∧
      TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (F t ∘ e.symm))
        (iteratedFDeriv ℝ k (f ∘ e.symm)) (𝓝[<] T) e.target := by
    let e := extChartAt M.model a
    refine chartLimit (u := fun t => F t ∘ e.symm) (ho a) ?_ ?_
      (hlim.comp e.symm).tendstoUniformlyOn.tendstoLocallyUniformlyOn k
    · filter_upwards [Ico_mem_nhdsLT hT] with t ht
      exact contMDiffOn_iff_contDiffOn.mp
        ((hf.2.2.2 t ht).1.2.2.1.comp_contMDiffOn (contMDiffOn_extChartAt_symm a))
    · intro K hK hc j
      obtain ⟨B,hB⟩ := hfix (T/2) (half_pos hT) a K hc hK j
      exact ⟨B,eventually_of_mem (Ico_mem_nhdsLT (half_lt_self hT))
        fun t ht z hz => (hB t ht z hz).1⟩
  refine ⟨f, immersionOfLimit hf hp hb ?_ (fun a => (hchart a 1).2),fun a k => (hchart a k).2⟩
  intro a
  let e := extChartAt M.model a
  have he : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    contDiffOn_infty.mpr fun k => (hchart a k).1
  have h : ContMDiffAt 𝓘(ℝ, Model M) 𝓘(ℝ, Ambient m) ∞ (f ∘ e.symm) (e a) :=
    contMDiffAt_iff_contDiffAt.mpr (he.contDiffAt ((ho a).mem_nhds (mem_extChartAt_target a)))
  apply (h.comp a (contMDiffAt_extChartAt (I := M.model) (x := a))).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := M.model) a).mem_nhds
    (mem_extChartAt_source a)] with y hy
  exact congrArg f (e.left_inv hy).symm

open private intNE from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
open MeanJetRegularity (parallelNormal jet_congr jet_neg pairing_neg scalarChartDeriv
  acceleration gaussAcceleration regPull chartDiff)

section Frame
variable {d : ℕ}
private abbrev CoordSpace (d : ℕ) := Fin d → ℝ
private def normalRows : (CoordSpace d →L[ℝ] Ambient m) →L[ℝ]
    (Ambient m →L[ℝ] CoordSpace d × ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun J => (ContinuousLinearMap.pi fun i =>
      innerSL ℝ (J (Pi.basisFun ℝ (Fin d) i))).prod 0
    map_add' := by
      intro J K
      ext v i
      · exact inner_add_left (𝕜 := ℝ) (J (Pi.basisFun ℝ (Fin d) i)) (K (Pi.basisFun ℝ (Fin d) i)) v
      · simp
    map_smul' := by
      intro r J
      ext v i
      · exact real_inner_smul_left (J (Pi.basisFun ℝ (Fin d) i)) v r
      · simp }

private def normalSystem (n : Ambient m) (J : CoordSpace d →L[ℝ] Ambient m) :=
  normalRows J + (0 : Ambient m →L[ℝ] CoordSpace d).prod (innerSL ℝ n)

private lemma normalSystem_apply (n : Ambient m) (J : CoordSpace d →L[ℝ] Ambient m)
    (w : Ambient m) :
    normalSystem n J w = (fun i => ⟪J (Pi.basisFun ℝ (Fin d) i),w⟫_ℝ,⟪n,w⟫_ℝ) := by
  change ((fun i => ⟪J (Pi.basisFun ℝ (Fin d) i),w⟫_ℝ), (0:ℝ)) +
    ((0 : CoordSpace d),⟪n,w⟫_ℝ) = _
  exact Prod.ext (add_zero _) (zero_add _)

private lemma normalSystem_orthogonal {n w : Ambient m} {J : CoordSpace d →L[ℝ] Ambient m}
    (h : (normalSystem n J w).1 = 0) (v : CoordSpace d) : ⟪J v,w⟫_ℝ = 0 := by
  rw [normalSystem_apply] at h
  have hi (i : Fin d) : ⟪J (Pi.basisFun ℝ (Fin d) i),w⟫_ℝ = 0 := congrFun h i
  rw [← (Pi.basisFun ℝ (Fin d)).sum_repr v]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,hi,mul_zero,Finset.sum_const_zero]

private lemma systemInvertible {f : M → Ambient m} (hf : hypersurface f)
    {x : M} {n : Ambient m} (hn : unitNormal f x n)
    (hs : DifferentiableAt ℝ (rep f x) (pt x)) :
    (normalSystem n (fderiv ℝ (rep f x) (pt x))).IsInvertible := by
  let A := (normalSystem n (fderiv ℝ (rep f x) (pt x))).toLinearMap
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have h : normalSystem n (fderiv ℝ (rep f x) (pt x)) w = 0 := hw
    have h1 := normalSystem_orthogonal (congrArg Prod.fst h)
    rw [normalSystem_apply] at h
    have h2 : ⟪n,w⟫_ℝ = 0 := congrArg Prod.snd h
    have h3 (v : Tangent M x) : ⟪differential f x v,w⟫_ℝ = 0 := by
      rw [firstRep (mem_extChartAt_source x) hs]
      exact h1 _
    rw [parallelNormal hf hn w h3,h2,zero_smul]
  have hd : Module.finrank ℝ (Ambient m) = Module.finrank ℝ (CoordSpace M.dim × ℝ) := by
    simp [Ambient,CoordSpace,Module.finrank_prod,hf.1]
  have hbij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := A)).mp hi
  exact ⟨(LinearEquiv.ofBijective A ⟨hi,hbij⟩).toContinuousLinearEquiv,rfl⟩

private def solveNormal (n : Ambient m) (J : CoordSpace d →L[ℝ] Ambient m) :=
  (normalSystem n J).inverse (0,1)

private def normalized (n : Ambient m) (J : CoordSpace d →L[ℝ] Ambient m) :=
  ‖solveNormal n J‖⁻¹ • solveNormal n J

private lemma normal_solution {n : Ambient m} {J : CoordSpace d →L[ℝ] Ambient m}
    (h : (normalSystem n J).IsInvertible) : normalSystem n J (solveNormal n J) = (0,1) :=
  (h.inverse_apply_eq.mp rfl).symm

private lemma solution_ne_zero {n : Ambient m} {J : CoordSpace d →L[ℝ] Ambient m}
    (h : (normalSystem n J).IsInvertible) : solveNormal n J ≠ 0 := by
  intro he
  have h' := normal_solution h
  rw [he,map_zero] at h'
  exact zero_ne_one (congrArg Prod.snd h')

private lemma normalized_normal {n : Ambient m} {J : CoordSpace d →L[ℝ] Ambient m}
    (h : (normalSystem n J).IsInvertible) :
    ‖normalized n J‖ = 1 ∧ ∀ v, ⟪J v,normalized n J⟫_ℝ = 0 := by
  refine ⟨norm_smul_inv_norm (solution_ne_zero h),fun v => ?_⟩
  rw [normalized,real_inner_smul_right,
    normalSystem_orthogonal (congrArg Prod.fst (normal_solution h)),mul_zero]

private lemma system_smooth (n : Ambient m) :
    ContDiff ℝ ∞ (normalSystem (d := d) n) :=
  normalRows.contDiff.add contDiff_const

private lemma normalized_smooth {n : Ambient m} {J : CoordSpace d →L[ℝ] Ambient m}
    (h : (normalSystem n J).IsInvertible) : ContDiffAt ℝ ∞ (normalized n) J := by
  have he : ContDiffAt ℝ ∞ (solveNormal n) J :=
    (h.contDiffAt_map_inverse.comp J (system_smooth n).contDiffAt).clm_apply contDiffAt_const
  exact ((he.norm ℝ (solution_ne_zero h)).inv
    (norm_ne_zero_iff.mpr (solution_ne_zero h))).smul he
end Frame

section NormalField
variable {I : Set ℝ} {F : ℝ → M → Ambient m} {t : ℝ}

open MeanJetRegularity (part regBack chartMap chartSmooth smoothSpatialDerivative nearDiff)

/-- Choose a smooth spacetime normal locally by solving for a perpendicular
vector with unit pairing against a fixed reference normal, then normalizing. -/
theorem existsLocalNormal (hf : smoothMCF I F) (ht : t ∈ I) (x : M) :
    ∃ N, LocalNormal F I t x N := by
  let e := extChartAt M.model x
  let J := part x F
  let c := chartMap x
  let S := I ×ˢ (univ : Set (Model M))
  let R := I ×ˢ (univ : Set M)
  have hslice := (hf.2.2.2 t ht).1
  obtain ⟨n,hn⟩ := normalEx hslice x
  have h0 : (normalSystem n (J (t,pt x))).IsInvertible :=
    systemInvertible hslice hn ((sliceRep hf ht x).differentiableAt (by simp))
  have hu := uniqueDiffOn_convex hf.1.convex (intNE hf.1 hf.2.1)
  have hF := regPull (A := F) hslice.2.1 (hf.2.2.1 (t,x) ⟨ht,trivial⟩)
  have hj : ContDiffWithinAt ℝ ∞ J S (t,pt x) := smoothSpatialDerivative ht hu hF
  have hc := chartSmooth t x
  have hmap : MapsTo c R S := fun _ h => ⟨h.1,trivial⟩
  let N := fun t y => normalized n (J (t,e y))
  refine ⟨N,?_,?_⟩
  · exact regBack ((normalized_smooth h0).comp_contDiffWithinAt _ hj)
  · have hct : Tendsto c (𝓝[R] (t,x)) (𝓝[S] (t,pt x)) :=
      hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin hmap
    have hjt : Tendsto J (𝓝[S] (t,pt x)) (𝓝 (J (t,pt x))) := hj.continuousWithinAt
    have hsys := (((system_smooth (d := M.dim) n).continuous.tendsto (J (t,pt x))).comp
      (hjt.comp hct)).eventually h0.eventually_nhds
    have he : ∀ᶠ q in 𝓝[R] (t,x), q.2 ∈ e.source :=
      (continuousAt_snd.continuousWithinAt.eventually
        ((isOpen_extChartAt_source (I := M.model) x).eventually_mem (mem_extChartAt_source x)))
    filter_upwards [hsys,he,nearDiff ht hF] with q hq hsrc hdiff
    obtain ⟨hnorm,hort⟩ := normalized_normal hq
    refine ⟨hnorm,fun v => ?_⟩
    unfold differential
    rw [chartDiff hsrc hdiff]
    exact hort _
end NormalField

section Independence
variable {I : Set ℝ} {F : ℝ → M → Ambient m} {t : ℝ} {x : M}
    {N P : ℝ → M → Ambient m}

lemma normal_germ_sign (hf : smoothMCF I F) (ht : t ∈ I)
    (hn : LocalNormal F I t x N) (hp : LocalNormal F I t x P) :
    P t =ᶠ[𝓝 x] N t ∨ P t =ᶠ[𝓝 x] -N t := by
  have htx : Tendsto (fun y => (t,y)) (𝓝 x) (𝓝[I ×ˢ univ] (t,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨ht,trivial⟩⟩
  have hN : ContinuousAt (N t) x :=
    (show Tendsto (Function.uncurry N) _ _ from hn.1.continuousWithinAt).comp htx
  exact MeanJetRegularity.germSign hf ht (N := N) (htx.eventually hn.2) hN hp

lemma energy_independent (hf : smoothMCF I F) (ht : t ∈ I)
    (hn : LocalNormal F I t x N) (hp : LocalNormal F I t x P)
    (g : RiemannianMetric M) (k : ℕ) :
    energy g (F t) (P t) k x = energy g (F t) (N t) k x := by
  unfold energy
  rcases normal_germ_sign hf ht hn hp with h|h
  · rw [jet_congr _ _ k h]
  · rw [jet_congr _ _ k h,jet_neg,pairing_neg]

theorem existsEnergies (hf : smoothMCF I F) (g : ℝ → RiemannianMetric M) :
    ∃ y : ℕ → ℝ → M → ℝ, ∀ t ∈ I, ∀ x, (∃ N, LocalNormal F I t x N) ∧
      ∀ N, LocalNormal F I t x N → ∀ k, y k t x = energy (g t) (F t) (N t) k x := by
  classical
  let N := fun t x => if ht : t ∈ I then (existsLocalNormal hf ht x).choose else 0
  refine ⟨fun k t x => energy (g t) (F t) (N t x t) k x,
    fun t ht x => ⟨existsLocalNormal hf ht x,fun P hp k => ?_⟩⟩
  apply energy_independent hf ht hp (P := N t x)
  simp only [N,ht,↓reduceDIte]
  exact (existsLocalNormal hf ht x).choose_spec

end Independence
open scoped Matrix.Norms.Operator
section Raising
variable {I : Set ℝ} {t : ℝ} {x : M} {g : ℝ → RiemannianMetric M}

private lemma ext_metric (g : RiemannianMetric M) (x : M) (v w : Tangent M x)
    (h : ∀ i, g.g x (basis x i) v = g.g x (basis x i) w) : v = w := by
  by_contra e
  have h0 := g.positive x (v-w) (sub_ne_zero.mpr e)
  have hz (u : Tangent M x) : g.g x u (v-w) = 0 := by
    rw [← (basis x).sum_repr u]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      map_sub,h,sub_self]
  exact h0.ne (hz _).symm

private lemma raiseIndex (hu : UniqueDiffWithinAt ℝ I t)
    (D : Tangent M x → Tangent M x → ℝ)
    (hd : ∀ u v, HasDerivWithinAt (fun s => (g s).g x u v) (D u v) I t)
    (α : ℝ → Tangent M x → ℝ) (w : Tangent M x)
    (ha : ∀ i, HasDerivWithinAt (fun s => α s (basis x i))
      (D (basis x i) (sharp (g t) x (α t)) + (g t).g x (basis x i) w) I t) :
    HasDerivWithinAt (fun s => sharp (g s) x (α s)) w I t := by
  let : NormedAddCommGroup (Tangent M x) := inferInstanceAs (NormedAddCommGroup (Model M))
  let : NormedSpace ℝ (Tangent M x) := inferInstanceAs (NormedSpace ℝ (Model M))
  let G := fun s => gram (g s) x (basis x)
  let A := fun s => sharp (g s) x (α s)
  have hg : DifferentiableWithinAt ℝ G I t := by
    have hp : DifferentiableWithinAt ℝ (fun s i j => G s i j) I t :=
      differentiableWithinAt_pi.mpr fun i => differentiableWithinAt_pi.mpr fun j =>
        (hd (basis x i) (basis x j)).differentiableWithinAt
    exact (Matrix.ofLinearEquiv (m := Fin M.dim) (n := Fin M.dim) (α := ℝ)
      ℝ).toContinuousLinearEquiv.differentiableAt.comp_differentiableWithinAt _ hp
  have hinv := hg.inverse (LocalMetric.pos (g t) x).isUnit
  simp_rw [← Matrix.nonsing_inv_eq_ringInverse] at hinv
  have hA : DifferentiableWithinAt ℝ A I t := by
    unfold A sharp
    refine DifferentiableWithinAt.fun_sum fun i _ => DifferentiableWithinAt.fun_sum fun j _ => ?_
    have hij : DifferentiableWithinAt ℝ (fun s => (G s)⁻¹ i j) I t :=
      (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.differentiableAt.comp_differentiableWithinAt _ hinv
    exact (hij.mul (ha j).differentiableWithinAt).smul_const _
  have he : derivWithin A I t = w := by
    apply ext_metric (g t) x
    intro i
    let R := fun s => ((g s).g x (basis x i)).toContinuousLinearMap
    have hr : DifferentiableWithinAt ℝ R I t := by
      have eq : R = fun s => ∑ j, G s i j • ((basis x).coord j).toContinuousLinearMap := by
        funext s
        apply ContinuousLinearMap.ext
        intro u
        change (g s).g x (basis x i) u = _
        conv_lhs => rw [← (basis x).sum_repr u]
        simp only [map_sum,map_smul,smul_eq_mul,sum_apply,
          smul_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm (((basis x).repr u) j) (G s i j)
      rw [eq]
      exact DifferentiableWithinAt.fun_sum fun j _ =>
        (hd (basis x i) (basis x j)).differentiableWithinAt.smul_const _
    have eq1 := (hr.hasDerivWithinAt.clm_apply hA.hasDerivWithinAt).derivWithin hu
    have eq2 := (hr.hasDerivWithinAt.clm_apply (hasDerivWithinAt_const t I (A t))).derivWithin hu
    have e : (fun s => R s (A s)) = fun s => α s (basis x i) :=
      funext fun s => LocalMetric.dual (g s) x (α s) i
    rw [e,(ha i).derivWithin hu] at eq1
    rw [map_zero,add_zero] at eq2
    have e2 : D (basis x i) (A t) = derivWithin R I t (A t) :=
      ((hd (basis x i) (A t)).derivWithin hu).symm.trans eq2
    rw [← e2] at eq1
    exact (add_left_cancel eq1).symm
  exact he ▸ hA.hasDerivWithinAt

variable {F : ℝ → M → Ambient m}
theorem shape_push (hf : smoothMCF I F) (ht : t ∈ I) (hg : Induced F I g)
    {n : Ambient m} (hn : unitNormal (F t) x n) (v : Tangent M x)
    {U : Ambient m} (hU : ⟪U,n⟫_ℝ = 0)
    (hA : ∀ w, ⟪U,differential (F t) x w⟫_ℝ = flowSecondForm (F t) x n v w) :
    differential (F t) x (sharp (g t) x fun w => flowSecondForm (F t) x n w v) = U := by
  let A := sharp (g t) x fun w => flowSecondForm (F t) x n w v
  let Z := differential (F t) x A - U
  have hz : ⟪n,Z⟫_ℝ = 0 := by
    unfold Z; rw [real_inner_comm,inner_sub_left,hn.2,hU,sub_zero]
  have he (i : Fin M.dim) : ⟪differential (F t) x (basis x i),Z⟫_ℝ = 0 := by
    unfold Z A; rw [inner_sub_right,← hg t ht,real_inner_comm U,hA,LocalMetric.dual]
    have hs := sliceRep hf ht x
    rw [formRep hs,formRep hs,hs.isSymmSndFDerivAt (by simp)
      (components x x (basis x i)) (components x x v),sub_self]
  have hall (w : Tangent M x) : ⟪differential (F t) x w,Z⟫_ℝ = 0 := by
    let l := (innerₗ (Ambient m)).flip Z
    let a := l.comp (mfderiv M.model 𝓘(ℝ, Ambient m) (F t) x).toLinearMap
    change a w = 0
    have h : ∀ i, a (basis x i) = 0 := he
    rw [← (basis x).sum_repr w]
    simp only [map_sum,map_smul,h,smul_zero,Finset.sum_const_zero]
  have h := parallelNormal (hf.2.2.2 t ht).1 hn Z hall
  rw [hz,zero_smul] at h
  exact sub_eq_zero.mp h

/-- The purely spatial identity needed for raising the variation equation.
The ambient vector G represents the gradient of H in the tangent plane. -/
def SimonsAt (f n : M → Ambient m) (g : RiemannianMetric M) (x : M) :=
  let e := extChartAt M.model x
  let p := e x
  let r := f ∘ e.symm
  let H := fun z => scalarMean f (e.symm z) (n (e.symm z))
  let h := flowSecondForm f x (n x)
  ∀ G : Ambient m, ⟪G,n x⟫_ℝ = 0 →
    (∀ w, ⟪G,fderiv ℝ r p w⟫_ℝ = fderiv ℝ H p w) →
    ∀ w v : Tangent M x,
    let a := components x x w
    let b := components x x v
    traceMetric g x (fun i j => jet g f n 2 x ![i,j,w,v]) =
      (fderiv ℝ (fderiv ℝ H) p a b - ⟪G,fderiv ℝ (fderiv ℝ r) p a b⟫_ℝ) +
      H p * h w (sharp g x (fun u => h u v)) - energy g f n 0 x * h w v

private lemma localNormal_chart {N : ℝ → M → Ambient m} (hf : smoothMCF I F) (ht : t ∈ I)
    (hn : LocalNormal F I t x N) :
    let e := extChartAt M.model x
    let c := fun q : ℝ × Model M => (q.1,e.symm q.2)
    ContDiffWithinAt ℝ ∞ (Function.uncurry N ∘ c) (I ×ˢ univ) (t,e x) ∧
    ∀ᶠ q in 𝓝[I ×ˢ univ] (t,e x), unitNormal (F q.1) (e.symm q.2) (N q.1 (e.symm q.2)) := by
  intro e c
  have hi := invSmooth (hf.2.2.2 t ht).1.2.1 x
  have hc : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model M)) (𝓘(ℝ,ℝ).prod M.model) ∞ c (t,e x) :=
    contMDiffAt_fst.prodMk (hi.comp (f := Prod.snd) (t,e x) contMDiffAt_snd)
  have hmap : MapsTo c (I ×ˢ univ) (I ×ˢ univ) := fun _ h => ⟨h.1,trivial⟩
  have he : c (t,e x) = (t,x) := Prod.ext rfl (e.left_inv (mem_extChartAt_source x))
  constructor
  · exact regPull (A := N) (hf.2.2.2 t ht).1.2.1 hn.1
  · have hct := hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin hmap
    rw [he] at hct
    exact hct.eventually hn.2

set_option maxHeartbeats 800000 in
theorem evolutionOfSimons (hf : smoothMCF I F) (hp : normalParametrization I F)
    (hg : Induced F I g)
    (hs : ∀ t ∈ I, ∀ x N, LocalNormal F I t x N → SimonsAt (F t) (N t) (g t) x) :
    Evolution F I g := by
  intro t ht x N hn v
  let e := extChartAt M.model x
  let p := e x
  let n := N t x
  let h := fun s => flowSecondForm (F s) x (N s x)
  let D := fun w u => -2 * scalarMean (F t) x n * h t w u
  have hnx : unitNormal (F t) x n := hn.2.self_of_nhdsWithin ⟨ht,trivial⟩
  have hd (u w : Tangent M x) : HasDerivWithinAt (fun s => (g s).g x u w) (D u w) I t := by
    apply (MeanVariation.metricLaw hf hp t ht x n hnx u w).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with s hs'
      exact hg s hs' x u w
    exact hg t ht x u w
  have hu := uniqueDiffOn_convex hf.1.convex (intNE hf.1 hf.2.1) t ht
  apply raiseIndex hu D hd (fun s w => h s w v)
  intro i
  obtain ⟨hc,hunit⟩ := localNormal_chart hf ht hn
  have form := MeanVariation.normalAndForm hf hp t ht x (fun s z => N s (e.symm z)) hc hunit
  have he : e.symm p = x := e.left_inv (mem_extChartAt_source x)
  change (extChartAt M.model x).symm (extChartAt M.model x x) = x at he
  dsimp only at form
  simp only [e,he] at form
  obtain ⟨G,hGn,hG,_,hform⟩ := form
  let A := fun w : Tangent M x =>
    -(fderiv ℝ (fun z => N t (e.symm z)) p (components x x w))
  have hshape : differential (F t) x (sharp (g t) x (fun w => h t w v)) = A v :=
    shape_push hf ht hg hnx v (hform v v).1 (fun w => (hform v w).2.1)
  have hc' : h t (basis x i) (sharp (g t) x (fun w => h t w v)) =
      ⟪A (basis x i),A v⟫_ℝ := by
    rw [← hshape]
    exact (hform (basis x i) _).2.1.symm
  have hsim := hs t ht x N hn G hGn hG (basis x i) v
  dsimp only at hsim
  have law := (hform (basis x i) v).2.2
  rw [map_add,map_smul,smul_eq_mul,LocalMetric.dual,LocalMetric.dual,hsim]
  unfold D
  unfold h at hc' ⊢
  rw [hc']
  convert law using 1
  simp only [n,he,A,e,p]
  ring

end Raising
section SimonsTrace
variable (g : RiemannianMetric M) (x : M)
local notation "V" => Tangent M x
local notation "b" => basis x
local notation "G" => (gram g x (basis x))⁻¹
variable (h : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ)

def raisedForm (v : V) := sharp g x fun w => h w v

private lemma contract_raise (hs : ∀ u v, h u v = h v u) (u v : V) :
    traceMetric g x (fun i j => h u j * h i (raisedForm g x h v)) =
      h (raisedForm g x h u) (raisedForm g x h v) := by
  unfold traceMetric
  let w := raisedForm g x h v
  change (∑ i, ∑ j, G i j * (h u (b j) * h (b i) w)) =
    h (∑ i, ∑ j, (G i j * h (b j) u) • b i) w
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs u (b j),mul_assoc]

private lemma contract_square (hs : ∀ u v, h u v = h v u) :
    traceMetric g x (fun i j => h j (raisedForm g x h i)) =
      pairing g x 2 (twoSlots x (fun u v => h u v)) (twoSlots x (fun u v => h u v)) := by
  simp only [traceMetric,raisedForm,sharp,map_sum,map_smul,smul_eq_mul,pairing,twoSlots,
    Fin.cons_zero,Fin.cons_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [LocalMetric.sym g x j i]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hs (b l) (b j)]
  ring

theorem simonsTrace (hs : ∀ u v, h u v = h v u)
    (P : V → V → V → V → ℝ)
    (hc : ∀ i j u v, P i j u v = P i u j v)
    (hc' : ∀ i j u v, P i j u v = P i v j u)
    (hr : ∀ i u j v,
      P i u j v - P u i j v =
        -(h u j * h i (raisedForm g x h v)) + h i j * h u (raisedForm g x h v) -
          h u v * h j (raisedForm g x h i) + h i v * h j (raisedForm g x h u))
    (u v : V) :
    traceMetric g x (fun i j => P i j u v) = traceMetric g x (fun i j => P u v i j) +
      traceMetric g x (fun i j => h i j) * h u (raisedForm g x h v) -
      pairing g x 2 (twoSlots x (fun i j => h i j)) (twoSlots x (fun i j => h i j)) * h u v := by
  have hcancel : traceMetric g x (fun i j => h i v * h j (raisedForm g x h u)) =
      traceMetric g x (fun i j => h u j * h i (raisedForm g x h v)) := by
    rw [contract_raise g x h hs, hs (raisedForm g x h u), ← contract_raise g x h hs]
    unfold traceMetric
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [LocalMetric.sym g x j i,hs (b j) v]
  rw [← contract_square g x h hs]
  apply sub_eq_zero.mp
  conv_lhs => rw [← sub_zero (_ - _), ← sub_self (traceMetric g x
    (fun i j => h u j * h i (raisedForm g x h v)))]
  conv_lhs => rhs; lhs; rw [← hcancel]
  simp only [traceMetric,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [hc (b i) (b j) u v]
  have he := hr (b i) u (b j) v
  rw [hc' u (b i) (b j) v] at he
  linear_combination G i j * he
end SimonsTrace

section FormLinear
variable {f : M → Ambient m} {x : M}

def formLinear (f : M → Ambient m) (x : M) (n : Ambient m) :
    Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ :=
  let D := fderiv ℝ (fderiv ℝ (rep f x)) (pt x)
  let E : Tangent M x →ₗ[ℝ] Model M := (mfderiv M.model 𝓘(ℝ,Model M) (extChartAt M.model x) x).toLinearMap
  let L := (innerₗ (Ambient m)).flip n
  { toFun := fun u => L.comp ((D (E u)).toLinearMap.comp E)
    map_add' := by
      intro u v
      apply LinearMap.ext
      intro w
      change ⟪D (E (u+v)) (E w),n⟫_ℝ = ⟪D (E u) (E w),n⟫_ℝ + ⟪D (E v) (E w),n⟫_ℝ
      rw [map_add,map_add,add_apply,inner_add_left]
    map_smul' := by
      intro c u
      apply LinearMap.ext
      intro w
      change ⟪D (E (c • u)) (E w),n⟫_ℝ = c * ⟪D (E u) (E w),n⟫_ℝ
      rw [map_smul,map_smul,smul_apply,real_inner_smul_left] }

lemma formLinear_eq (hf : ContDiffAt ℝ 2 (rep f x) (pt x)) (n : Ambient m)
    (u v : Tangent M x) :
    formLinear f x n u v = flowSecondForm f x n u v := (formRep hf n u v).symm

lemma formLinear_symm (hf : ContDiffAt ℝ 2 (rep f x) (pt x)) (n : Ambient m)
    (u v : Tangent M x) : formLinear f x n u v = formLinear f x n v u := by
  rw [formLinear_eq hf,formLinear_eq hf,formRep hf,formRep hf,
    hf.isSymmSndFDerivAt (by simp) (components x x u) (components x x v)]

theorem traceSecondForm (hf : ContDiffAt ℝ 2 (rep f x) (pt x))
    (g : RiemannianMetric M) (hg : ∀ u v, g.g x u v = ⟪differential f x u,differential f x v⟫_ℝ)
    (n : Ambient m) :
    traceMetric g x (fun u v => formLinear f x n u v) = scalarMean f x n := by
  have hG : gram g x (basis x) = inducedGram f x (basis x) := by
    ext i j
    exact hg _ _
  simp only [traceMetric,hG,formLinear_eq hf,scalarMean]

end FormLinear
open private evalD from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
section Gauss
variable {f : M → Ambient m} {g : RiemannianMetric M} {x : M}

def scalarHessian (g : RiemannianMetric M) (H : M → ℝ) (x : M) (u v : Tangent M x) :=
  d (fun y => d H y (extend x v y)) x u - d H x (leviCivita g (extend x v) x u)

private lemma scalarChartFirst (H : M → ℝ) (x : M) {y : M}
    (hy : y ∈ (extChartAt M.model x).source)
    (hr : DifferentiableAt ℝ (H ∘ (extChartAt M.model x).symm) (extChartAt M.model x y))
    (u : Tangent M y) :
    d H y u = fderiv ℝ (H ∘ (extChartAt M.model x).symm)
      (extChartAt M.model x y) (components x y u) :=
  chartDiff (A := fun _ => H) (s := 0) hy hr u

theorem hessian_chart (H : M → ℝ)
    (hs : ContDiffAt ℝ 2 (H ∘ (extChartAt M.model x).symm) (pt x)) (u v : Tangent M x) :
    scalarHessian g H x u v =
      fderiv ℝ (fderiv ℝ (H ∘ (extChartAt M.model x).symm)) (pt x)
        (components x x u) (components x x v) -
      d H x (leviCivita g (extend x v) x u) := by
  let e := extChartAt M.model x
  let J := fun z => fderiv ℝ (H ∘ e.symm) z (components x x v)
  have he : (fun y => d H y (extend x v y)) =ᶠ[𝓝 x] J ∘ e := by
    have hc : ContinuousAt e x := continuousAt_extChartAt x
    filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x),
      hc.eventually (hs.eventually (by simp))] with y hy hs'
    rw [scalarChartFirst H x hy (hs'.differentiableAt (by simp))]
    have eq : components x y (extend x v y) = components x x v :=
      ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
    rw [eq]; rfl
  have hj : DifferentiableAt ℝ J (pt x) :=
    ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  rw [scalarHessian,scalarChartDeriv he hj]
  unfold J e
  rw [evalD hs]

theorem simonsOfIntrinsic
    (h : hypersurface f) (hf : ContDiffAt ℝ 2 (rep f x) (pt x))
    (hg : ∀ y u v, g.g y u v = ⟪differential f y u,differential f y v⟫_ℝ)
    (n : M → Ambient m) (hn : unitNormal f x (n x))
    (hs : ContDiffAt ℝ 2 ((fun y => scalarMean f y (n y)) ∘ (extChartAt M.model x).symm) (pt x))
    (hi : ∀ u v : Tangent M x,
      traceMetric g x (fun i j => jet g f n 2 x ![i,j,u,v]) =
        scalarHessian g (fun y => scalarMean f y (n y)) x u v +
        scalarMean f x (n x) * flowSecondForm f x (n x) u
          (sharp g x (fun w => flowSecondForm f x (n x) w v)) -
          energy g f n 0 x * flowSecondForm f x (n x) u v) :
    SimonsAt f n g x := by
  unfold SimonsAt
  intro e p r H A G hGn hG u v a b
  have eq : H p = scalarMean f x (n x) := by
    unfold H p
    rw [e.left_inv (mem_extChartAt_source x)]
  have hacc : ⟪G,acceleration f x u v⟫_ℝ =
      d (fun y => scalarMean f y (n y)) x (leviCivita g (extend x v) x u) := by
    rw [gaussAcceleration h hf hg hn,inner_add_right,real_inner_smul_right,hGn,mul_zero,
      add_zero,firstRep (mem_extChartAt_source x) (hf.differentiableAt (by simp)),
      scalarChartFirst _ x (mem_extChartAt_source x) (hs.differentiableAt (by simp))]
    exact hG _
  rw [hi,hessian_chart _ hs,← hacc,eq]
  rfl
end Gauss

open private mixed smoothRep slice from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

lemma meanChartRegular {F : ℝ → M → Ambient m} {I : Set ℝ}
    (hf : smoothMCF I F) (hp : normalParametrization I F)
    {t : ℝ} (ht : t ∈ I) {x : M} {N : ℝ → M → Ambient m} (hn : LocalNormal F I t x N) :
    ContDiffAt ℝ 2 ((fun y => scalarMean (F t) y (N t y)) ∘ (extChartAt M.model x).symm) (pt x) := by
  let e := extChartAt M.model x
  let V := meanVector (F t) ∘ e.symm
  let n := N t ∘ e.symm
  have hv : ContDiffAt ℝ 2 V (pt x) :=
    (mixed hf.1 hf.2.1 ht (smoothRep hf ht x) V (fun z => hp _ ht (e.symm z))).1
  obtain ⟨hc,hunit⟩ := localNormal_chart hf ht hn
  have hnc : ContDiffAt ℝ 2 n (pt x) := (slice ht hc).of_le (by simp)
  have hz : Tendsto (fun z => (t,z)) (𝓝 (pt x)) (𝓝[I ×ˢ univ] (t,pt x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨ht,trivial⟩⟩
  apply (hv.inner ℝ hnc).congr_of_eventuallyEq
  filter_upwards [hz.eventually hunit] with z hu
  have h : unitNormal (F t) (e.symm z) (n z) := hu
  change scalarMean (F t) (e.symm z) (n z) = ⟪meanVector (F t) (e.symm z),n z⟫_ℝ
  rw [meanEq hf hp ht h,real_inner_smul_left,real_inner_self_eq_norm_sq,h.1,one_pow,mul_one]

theorem evolutionOfIntrinsic
    {F : ℝ → M → Ambient m} {I : Set ℝ} {g : ℝ → RiemannianMetric M}
    (hf : smoothMCF I F) (hp : normalParametrization I F) (hg : Induced F I g)
    (hs : ∀ t ∈ I, ∀ x N, LocalNormal F I t x N → ∀ u v : Tangent M x,
      let h := flowSecondForm (F t) x (N t x)
      let H := fun y => scalarMean (F t) y (N t y)
      traceMetric (g t) x (fun i j => jet (g t) (F t) (N t) 2 x ![i,j,u,v]) =
        scalarHessian (g t) H x u v + H x * h u (sharp (g t) x (fun w => h w v)) -
          energy (g t) (F t) (N t) 0 x * h u v) :
    Evolution F I g := by
  apply evolutionOfSimons hf hp hg
  intro t ht x N hn
  exact simonsOfIntrinsic (hf.2.2.2 t ht).1
    (sliceRep hf ht x) (hg t ht) (N t)
    (hn.2.self_of_nhdsWithin ⟨ht,trivial⟩) (meanChartRegular hf hp ht hn) (hs t ht x N hn)

/-- D04.05. Tracing the Gauss–Codazzi commutator gives the spatial
identity for the lowered form. Raising one index in the variation cancels
both copies of the quadratic shape term. -/
theorem evolution : Specs.IndexGeometry.GEO12.MeanBounds.evolution := by
  intro M m I F hf hp
  obtain ⟨g,hg⟩ := existsInduced hf
  refine ⟨g,hg,evolutionOfIntrinsic hf hp hg ?_⟩
  intro t ht x N hn u v
  obtain ⟨hc,hc',hr,htr⟩ := MeanSpatialCommutation.spatial hf hp hg t ht x N hn
  have h₂ := sliceRep hf ht x
  let P := fun i j a b => jet (g t) (F t) (N t) 2 x ![i,j,a,b]
  have he := simonsTrace (g t) x (formLinear (F t) x (N t x)) (formLinear_symm h₂ _)
    P hc hc' (by simp only [raisedForm,formLinear_eq h₂]; exact hr) u v
  have hH : traceMetric (g t) x (P u v) =
      scalarHessian (g t) (fun y => scalarMean (F t) y (N t y)) x u v := htr u v
  rw [hH,traceSecondForm h₂ _ (hg t ht x)] at he
  simp only [raisedForm,formLinear_eq h₂] at he
  exact he

/-- The squared energies are independent of local normal choices. Their
cubic error estimate gives Bernstein bounds on every positive-time tail. -/
theorem estimates : Specs.IndexGeometry.GEO12.MeanBounds.estimates := by
  intro M m T F hf hp
  obtain ⟨g,hg,hev⟩ := evolution hf.2 hp
  obtain ⟨y,hy⟩ := existsEnergies hf.2 g
  obtain ⟨hc,hs⟩ := MeanJetRegularity.regularity hf hp hg hy
  have he := MeanCubicEstimate.cubic hf hp hg hy hev
  exact ⟨g,y,hg,hy,he,boundsOfCubic hf.1 hg hy hc hs he⟩

/-- Uniform metric comparison and all-order chart bounds yield a smooth
limiting immersion, with convergence on compact subsets of each chart. -/
theorem continuation : Specs.IndexGeometry.GEO12.MeanBounds.continuation := by
  intro M m T F hf hp hb
  obtain ⟨g,y,hg,hy,_,htail⟩ := estimates hf hp
  have hm := metricComparison hf.2 hp hb
  have hfix := MeanFixedChartBounds.fixedBounds hf hp hg hy hb (htail hb) hm
  exact ⟨hm,hfix,smoothLimitOfFixed hf.2 hp hb hfix⟩

end IndexGeometry.GEO12.MeanBounds
