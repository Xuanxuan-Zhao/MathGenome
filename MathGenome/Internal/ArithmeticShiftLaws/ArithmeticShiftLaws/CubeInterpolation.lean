import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CubeInterpolation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CubeDifferences
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.SymmDiff
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open Finset Function
open private polyFun polynomialTaylor taylorForm from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CubeDifferences

namespace ArithmeticShiftLaws

private abbrev Point (d : ℕ) := Fin d → ℝ
private abbrev EuclideanPoint (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma det_replace {d : ℕ} (e b : Module.Basis (Fin d) ℝ (Point d))
    (q : Fin d) (v : Point d) :
    e.det (Function.update (⇑b) q v) = e.det b * b.repr v q := by
  have h : e.det.toMultilinearMap.toLinearMap b q = e.det b • b.coord q := by
    apply b.ext
    intro i
    simp only [MultilinearMap.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hi : i = q
    · subst i
      simp [Function.update_eq_self]
    · rw [ite_eq_right hi, mul_zero]
      exact e.det.map_eq_zero_of_eq _ (by simp [hi]) hi
  exact LinearMap.congr_fun h v

private lemma maximalBasis {d k : ℕ} (w : Fin k → Point d)
    (hLI : ∀ a : Fin d ↪ Fin k, LinearIndependent ℝ (fun i => w (a i)))
    (S : Finset (Fin k)) (hS : d ≤ S.card) :
    ∃ (a : Fin d ↪ Fin k) (b : Module.Basis (Fin d) ℝ (Point d)),
      (∀ i, a i ∈ S) ∧ (∀ i, b i = w (a i)) ∧
      ∀ p ∈ S, ∀ q, |b.repr (w p) q| ≤ 1 := by
  classical
  let e := Pi.basisFun ℝ (Fin d)
  have hc : Fintype.card (Fin d) ≤ Fintype.card ↥S := by simpa using hS
  obtain ⟨a₀⟩ := Function.Embedding.nonempty_of_card_le hc
  let v (a : Fin d → ↥S) : Fin d → Point d := fun i => w (a i)
  let a₀' : Fin d ↪ Fin k :=
    ⟨fun i => (a₀ i).val, fun _ _ h => a₀.injective (Subtype.ext h)⟩
  have h₀ : IsUnit (e.det (v a₀)) := by
    have hl := hLI a₀'
    exact e.is_basis_iff_det.mp
      ⟨hl, hl.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_fintype_fun_eq_card])⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin d → ↥S)) (fun a => |e.det (v a)|) ⟨a₀, mem_univ _⟩
  have hpos : 0 < |e.det (v a)| := (abs_pos.mpr h₀.ne_zero).trans_le (ha a₀ (mem_univ _))
  have hn : e.det (v a) ≠ 0 := abs_pos.mp hpos
  have hinj : Injective (fun i => (a i).val) := by
    intro i j hij
    by_contra hne
    exact hn (e.det.map_eq_zero_of_eq _ (congrArg w hij) hne)
  obtain ⟨hl, hspan⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hn)
  let b := Module.Basis.mk hl hspan.ge
  have hb : (⇑b : Fin d → Point d) = v a := Module.Basis.coe_mk _ _
  refine ⟨⟨fun i => (a i).val, hinj⟩, b, fun i => (a i).property,
    fun i => congrFun hb i, fun p hp q => ?_⟩
  have hup : v (Function.update a q ⟨p, hp⟩) = Function.update (⇑b) q (w p) := by
    rw [hb]
    ext i j
    by_cases hi : i = q
    · subst i
      simp [v]
    · simp [v, hi]
  have hm := ha (Function.update a q ⟨p, hp⟩) (mem_univ _)
  rw [hup, det_replace, abs_mul] at hm
  exact (mul_le_mul_iff_right₀ (hb ▸ hpos)).mp (by simpa only [hb, mul_one] using hm)

private lemma orderedBases {d k : ℕ} (w : Fin k → Point d)
    (hLI : ∀ a : Fin d ↪ Fin k, LinearIndependent ℝ (fun i => w (a i)))
    (n : ℕ) (S : Finset (Fin k)) (hS : d * n ≤ S.card) :
    ∃ (idx : Fin n → Fin d → Fin k) (b : Fin n → Module.Basis (Fin d) ℝ (Point d)),
      Injective (uncurry idx) ∧ (∀ a i, idx a i ∈ S) ∧
      (∀ a i, b a i = w (idx a i)) ∧
      ∀ a c : Fin n, a < c → ∀ i q, |(b a).repr (b c i) q| ≤ 1 := by
  classical
  induction n generalizing S with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun a => a.1.elim0, fun a => a.elim0,
      fun a => a.elim0, fun a => a.elim0⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb, hm⟩ := maximalBasis w hLI S (by rw [Nat.mul_succ] at hS; omega)
    let A := (univ : Finset (Fin d)).map a
    have hAS : A ⊆ S := fun p hp => by
      obtain ⟨i, -, rfl⟩ := mem_map.mp hp
      exact ha i
    have hA : A.card = d := by simp [A]
    have hrest : d * n ≤ (S \ A).card := by
      rw [card_sdiff_of_subset hAS, hA]
      rw [Nat.mul_succ] at hS
      omega
    obtain ⟨idx, basis, hinj, hmem, hedge, hbound⟩ := ih (S \ A) hrest
    refine ⟨Fin.cases a idx, Fin.cases b basis, ?_, ?_, ?_, ?_⟩
    · rintro ⟨p,i⟩ ⟨q,j⟩ h
      refine Fin.cases ?_ (fun p => ?_) p h <;>
        refine Fin.cases ?_ (fun q => ?_) q <;> intro h
      · simpa using a.injective h
      · have he : a i = idx q j := by simpa using h
        exact ((mem_sdiff.mp (hmem q j)).2 (mem_map.mpr ⟨i, mem_univ _, he⟩)).elim
      · have he : a j = idx p i := by simpa using h.symm
        exact ((mem_sdiff.mp (hmem p i)).2 (mem_map.mpr ⟨j, mem_univ _, he⟩)).elim
      · have hp : (p,i) = (q,j) := hinj (by simpa only [uncurry_apply_pair, Fin.cases_succ] using h)
        exact congrArg (fun z : Fin n × Fin d => (z.1.succ, z.2)) hp
    · intro p
      exact Fin.cases ha (fun p i => (mem_sdiff.mp (hmem p i)).1) p
    · intro p
      exact Fin.cases hb hedge p
    · intro p q
      refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
      · simp
      · intro _ i j
        simpa [hedge q i] using hm (idx q i) (mem_sdiff.mp (hmem q i)).1 j
      · simp
      · intro h
        exact hbound p q (Fin.succ_lt_succ_iff.mp h)

/-- The coordinate one-norm of a basis is at most one on its symmetric convex hull. -/
private lemma sum_abs_repr_le_one {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanPoint d))
    {y : EuclideanPoint d}
    (hy : y ∈ convexHull ℝ (Set.range (⇑b) ∪ Set.range (fun i => -b i))) :
    ∑ q, |b.repr y q| ≤ 1 := by
  classical
  let T : Set (EuclideanPoint d) := {z | ∑ q, |b.repr z q| ≤ 1}
  have hT : Convex ℝ T := by
    rw [convex_iff_add_mem]
    intro x hx y hy a c ha hc hac
    change ∑ q, |b.repr x q| ≤ 1 at hx
    change ∑ q, |b.repr y q| ≤ 1 at hy
    change ∑ q, |b.repr (a • x + c • y) q| ≤ 1
    calc
      _ ≤ ∑ q, (a * |b.repr x q| + c * |b.repr y q|) := by
        apply sum_le_sum
        intro q _
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hc] using
          abs_add_le (a * b.repr x q) (c * b.repr y q)
      _ = a * (∑ q, |b.repr x q|) + c * (∑ q, |b.repr y q|) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ a * 1 + c * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hc)
      _ = 1 := by simpa using hac
  refine convexHull_min (t := T) ?_ hT hy
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
    simp [T, Module.Basis.repr_self, Finsupp.single_apply, apply_ite abs]

private lemma sum_abs_repr_le {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanPoint d))
    {s : ℝ} (hs : 0 < s)
    (hb : Metric.closedBall 0 s ⊆ convexHull ℝ (Set.range (⇑b) ∪ Set.range (fun i => -b i)))
    (y : EuclideanPoint d) : ∑ q, |b.repr y q| ≤ s⁻¹ * ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hmem : (s / ‖y‖) • y ∈ Metric.closedBall 0 s := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ s / ‖y‖), div_mul_cancel₀ _ hp.ne']
  have h := sum_abs_repr_le_one b (hb hmem)
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ s / ‖y‖), ← mul_sum] at h
  have h' : (∑ q, |b.repr y q|) ≤ 1 / (s / ‖y‖) :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  simpa [one_div_div, div_eq_inv_mul] using h'

private lemma norm_le_of_basis_values {d j : ℕ} (A : (EuclideanPoint d) [×j]→L[ℝ] ℂ)
    (b : Fin j → Module.Basis (Fin d) ℝ (EuclideanPoint d))
    {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (hb : ∀ i, Metric.closedBall 0 s ⊆
      convexHull ℝ (Set.range (⇑(b i)) ∪ Set.range (fun q => -b i q)))
    (hA : ∀ u : Fin j → Fin d, ‖A (fun i => b i (u i))‖ ≤ K) :
    ‖A‖ ≤ K * s⁻¹ ^ j := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro y
  let c i q := (b i).repr (y i) q
  have hy : y = fun i => ∑ q, c i q • b i q := funext fun i => ((b i).sum_repr (y i)).symm
  calc
    ‖A y‖ = ‖∑ u : Fin j → Fin d, (∏ i, c i (u i)) • A (fun i => b i (u i))‖ := by
      rw [hy, A.map_sum]
      simp only [A.map_smul_univ]
    _ ≤ ∑ u : Fin j → Fin d, (∏ i, |c i (u i)|) * K := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
      rw [norm_smul, norm_prod]
      exact mul_le_mul_of_nonneg_left (hA u) (by positivity)
    _ = (∏ i, ∑ q, |c i q|) * K := by rw [← sum_mul, Fintype.prod_sum]
    _ ≤ (∏ i, s⁻¹ * ‖y i‖) * K :=
      mul_le_mul_of_nonneg_right
        (prod_le_prod₀ (fun i _ => sum_nonneg fun q _ => abs_nonneg (c i q))
          fun i _ => sum_abs_repr_le (b i) hs (hb i) (y i)) hK
    _ = K * s⁻¹ ^ j * ∏ i, ‖y i‖ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      ring

private def outwardEdge {d k : ℕ} (edge : Fin k → EuclideanPoint d)
    (t : Finset (Fin k)) (i : Fin k) : EuclideanPoint d :=
  if i ∈ t then -edge i else edge i

open scoped symmDiff in
private lemma outwardVertices {d k : ℕ} (edge : Fin k → EuclideanPoint d)
    (t u : Finset (Fin k)) :
    (∑ i ∈ t, edge i) + ∑ i ∈ u, outwardEdge edge t i = ∑ i ∈ t ∆ u, edge i := by
  classical
  have h (v : Finset (Fin k)) (g : Fin k → EuclideanPoint d) :
      (∑ i ∈ v, g i) = ∑ i : Fin k, if i ∈ v then g i else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  rw [h t, h u, h (t ∆ u), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases ht : i ∈ t <;> by_cases hu : i ∈ u <;>
    simp [outwardEdge, mem_symmDiff, ht, hu]

private lemma outwardIndependent {d k : ℕ} (edge : Fin k → EuclideanPoint d)
    (t : Finset (Fin k)) (idx : Fin d ↪ Fin k)
    (h : LinearIndependent ℝ (fun i => edge (idx i))) :
    LinearIndependent ℝ (fun i => outwardEdge edge t (idx i)) := by
  let u : Fin d → ℝˣ := fun i => if idx i ∈ t then -1 else 1
  convert h.units_smul u using 1
  funext i
  by_cases hi : idx i ∈ t <;> simp [u, outwardEdge, hi, Pi.smul_apply']

private lemma outwardHull {d k : ℕ} (edge : Fin k → EuclideanPoint d)
    (t : Finset (Fin k)) (idx : Fin d ↪ Fin k) :
    Set.range (fun i => outwardEdge edge t (idx i)) ∪
        Set.range (fun i => -outwardEdge edge t (idx i)) =
      Set.range (fun i => edge (idx i)) ∪ Set.range (fun i => -edge (idx i)) := by
  ext x
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · by_cases hi : idx i ∈ t
      · exact Or.inr ⟨i, by simp [outwardEdge, hi]⟩
      · exact Or.inl ⟨i, by simp [outwardEdge, hi]⟩
    · by_cases hi : idx i ∈ t
      · exact Or.inl ⟨i, by simp [outwardEdge, hi]⟩
      · exact Or.inr ⟨i, by simp [outwardEdge, hi]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · by_cases hi : idx i ∈ t
      · exact Or.inr ⟨i, by simp [outwardEdge, hi]⟩
      · exact Or.inl ⟨i, by simp [outwardEdge, hi]⟩
    · by_cases hi : idx i ∈ t
      · exact Or.inl ⟨i, by simp [outwardEdge, hi]⟩
      · exact Or.inr ⟨i, by simp [outwardEdge, hi]⟩

private lemma zero_of_polynomial_derivatives {d D : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (hP : P.totalDegree ≤ D) (x : Point d) (h₀ : polyFun P x = 0)
    (h : ∀ j, 0 < j → j ≤ D → iteratedFDeriv ℝ j (polyFun P) x = 0) :
    P = 0 := by
  have heval (z : Point d) : polyFun P z = 0 := by
    rw [show z = x + (z - x) by abel, (polynomialTaylor P hP x).2]
    apply sum_eq_zero
    intro n hn
    by_cases hn₀ : n = 0
    · subst n
      simp [taylorForm, h₀]
    · rw [taylorForm, h n (Nat.pos_of_ne_zero hn₀) (by
        have := mem_range.mp hn
        omega)]
      simp
  apply MvPolynomial.funext_set (fun _ => Set.range (Complex.ofReal : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro y hy
  choose z hz using fun i => hy i (Set.mem_univ i)
  have hzy : (fun i => (z i : ℂ)) = y := funext hz
  simpa [polyFun, hzy] using heval z

open scoped symmDiff in
/-- On a cube with uniformly spanning edges, vertex values bound the real
derivatives of a polynomial in Euclidean operator norm. -/
theorem cubeInterpolation : Specs.cubeInterpolation := by
  classical
  intro d D hd hD
  obtain ⟨C, hC, hdiff⟩ := cubeDifferences d D hd hD
  refine ⟨C, hC, ?_⟩
  intro s hs x₀ edge hedge P hP
  dsimp only
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let f := fun y : EuclideanPoint d => polyFun P (e y)
  let vertex := fun t : Finset (Fin (d * (D + 1))) => x₀ + ∑ i ∈ t, edge i
  let all := (univ : Finset (Fin (d * (D + 1)))).powerset
  let M := all.sup' (by simp [all]) (fun t => ‖f (vertex t)‖)
  change (∀ t j, 0 < j → j ≤ D →
    ‖iteratedFDeriv ℝ j f (vertex t)‖ ≤ C * s⁻¹ ^ j * M) ∧ (M = 0 → P = 0)
  have htop : ∀ t, ‖f (vertex t)‖ ≤ M := fun t =>
    le_sup' (f := fun t => ‖f (vertex t)‖) (mem_powerset.mpr (subset_univ t))
  have hM : 0 ≤ M := (norm_nonneg _).trans (htop ∅)
  have hcd : ContDiff ℝ (⊤ : WithTop ℕ∞) (polyFun P) :=
    contDiff_iff_contDiffAt.mpr fun x => (polynomialTaylor P hP x).1
  have hchain (x : EuclideanPoint d) (j : ℕ) (y : Fin j → EuclideanPoint d) :
      iteratedFDeriv ℝ j f x y = iteratedFDeriv ℝ j (polyFun P) (e x) (fun i => e (y i)) := by
    change iteratedFDeriv ℝ j (polyFun P ∘ e.toContinuousLinearMap) x y = _
    rw [e.toContinuousLinearMap.iteratedFDeriv_comp_right hcd x (by simp)]
    rfl
  have hest (t : Finset (Fin (d * (D + 1)))) (j : ℕ) (hj₀ : 0 < j) (hj : j ≤ D) :
      ‖iteratedFDeriv ℝ j f (vertex t)‖ ≤ C * s⁻¹ ^ j * M := by
    let w := fun i => e (outwardEdge edge t i)
    have hw (a : Fin d ↪ Fin (d * (D + 1))) :
        LinearIndependent ℝ (fun i => w (a i)) :=
      (outwardIndependent edge t a (hedge a).1).map' e.toLinearEquiv.toLinearMap
        (LinearMap.ker_eq_bot.mpr e.injective)
    obtain ⟨idx, b, hinj, -, hb, horder⟩ := orderedBases w hw D univ
      (by simp [Nat.mul_succ])
    let x := vertex t
    let Mout := all.sup' (by simp [all]) (fun u => ‖polyFun P (e x + ∑ i ∈ u, w i)‖)
    have hMout : Mout ≤ M := by
      apply sup'_le
      intro u _
      have hvertex : e x + ∑ i ∈ u, w i = e (vertex (t ∆ u)) := by
        change e (vertex t) + (∑ i ∈ u, e (outwardEdge edge t i)) = _
        rw [← map_sum, ← map_add]
        simp only [vertex, add_assoc, outwardVertices]
      rw [hvertex]
      exact htop (t ∆ u)
    let last (i : Fin j) : Fin D := ⟨D - j + i.val, by omega⟩
    let B (i : Fin j) := (b (last i)).map e.symm.toLinearEquiv
    have hB (i : Fin j) (q : Fin d) :
        B i q = outwardEdge edge t (idx (last i) q) := by
      simp [B, hb, w]
    have hhull (i : Fin j) : Metric.closedBall 0 s ⊆
        convexHull ℝ (Set.range (⇑(B i)) ∪ Set.range (fun q => -B i q)) := by
      let a : Fin d ↪ Fin (d * (D + 1)) :=
        ⟨idx (last i), fun q r h => congrArg Prod.snd
          (hinj h : (last i, q) = (last i, r))⟩
      have heq : ⇑(B i) = fun q => outwardEdge edge t (a q) := funext (hB i)
      simp only [heq, outwardHull]
      rw [← closure_ball _ hs.ne']
      exact closure_minimal (hedge a).2
        (((Set.finite_range _).union (Set.finite_range _)).isClosed_convexHull ℝ)
    have hval (u : Fin j → Fin d) :
        ‖iteratedFDeriv ℝ j f x (fun i => B i (u i))‖ ≤ C * M := by
      rw [hchain]
      have heq (i : Fin j) : e (B i (u i)) = b (last i) (u i) := by
        simp [B]
      simp only [heq]
      exact (hdiff (e x) w b idx hinj hb horder P hP j hj₀ hj u).trans
        (mul_le_mul_of_nonneg_left hMout hC.le)
    exact (norm_le_of_basis_values _ B hs (mul_nonneg hC.le hM) hhull hval).trans_eq (by ring)
  refine ⟨hest, fun hzero => ?_⟩
  have hz₀ : polyFun P (e (vertex ∅)) = 0 :=
    norm_eq_zero.mp (le_antisymm ((htop ∅).trans_eq hzero) (norm_nonneg _))
  apply zero_of_polynomial_derivatives P hP (e (vertex ∅)) hz₀
  intro j hj₀ hj
  have hz : iteratedFDeriv ℝ j f (vertex ∅) = 0 := by
    apply norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    simpa [hzero] using hest ∅ j hj₀ hj
  ext y
  have h := hchain (vertex ∅) j (fun i => e.symm (y i))
  simpa [hz] using h.symm

end ArithmeticShiftLaws
