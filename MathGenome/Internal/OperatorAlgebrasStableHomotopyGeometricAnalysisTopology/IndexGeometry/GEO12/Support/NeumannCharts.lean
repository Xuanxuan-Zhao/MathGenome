import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
noncomputable section
open MeasureTheory Set ExpandedFA.Sobolev
open scoped ENNReal NNReal
namespace IndexGeometry.GEO12.Neumann.Upgrade.Bulk
open IndexGeometry.GEO12.InteriorLp

variable {lam K : ℝ} {g : Cometric}

def matrixAt (g : Cometric) (x : X) : SymbolMatrix 4 := fun i j => g i j x
def matrices (lam K : ℝ) := symbols 4 lam K ∩ {m | ∀ i j, m i j = m j i}

theorem compact_matrices (lam K : ℝ) : IsCompact (matrices lam K) := by
  apply (compactSymbols 4 lam K).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (by fun_prop) (by fun_prop)

theorem matrix_mem (hg : MetricBounds g lam K) {x : X} (hx : x ∈ closedBall) :
    matrixAt g x ∈ matrices lam K := by
  obtain ⟨hs,hq,hb⟩ := hg.2 x hx
  refine ⟨⟨fun i j => ?_,hq⟩,hs⟩
  simpa only [matrixAt,norm_iteratedFDeriv_zero] using hb i j 0 (by decide)

theorem det_pos (hl : 0 < lam) {m : SymbolMatrix 4} (hm : m ∈ matrices lam K) :
    0 < (Matrix.of m).det := by
  have hpos : (Matrix.of m).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      simpa using hm.2 j i
    intro v hv
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    have hs : 0 < ∑ j, (v j)^2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
    apply (mul_pos hl hs).trans_le
    convert hm.1.2 v using 1
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Matrix.of_apply,
      Finset.mul_sum,mul_left_comm,mul_comm]
  exact hpos.det_pos

def weight (m : SymbolMatrix 4) := (Real.sqrt (Matrix.of m).det)⁻¹

theorem weight_reg (hl : 0 < lam) {m : SymbolMatrix 4} (hm : m ∈ matrices lam K) :
    ContDiffAt ℝ 1 weight m := by
  have h : ContDiffAt ℝ 1 (fun n : SymbolMatrix 4 => (Matrix.of n).det) m := by
    simp only [Matrix.det_apply',Matrix.of_apply]
    fun_prop
  have hd := det_pos hl hm
  exact (h.sqrt hd.ne').inv (Real.sqrt_pos.mpr hd).ne'

theorem matrix_reg (hg : MetricBounds g lam K) {x : X} (hx : x ∈ closedBall) :
    ContDiffAt ℝ 1 (matrixAt g) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (hg.1 i j x hx).of_le (by simp)

theorem matrix_bound (hg : MetricBounds g lam K) (hk : 0 ≤ K) {x : X}
    (hx : x ∈ closedBall) : ‖fderiv ℝ (matrixAt g) x‖ ≤ K := by
  have ha (i j) := (hg.1 i j x hx).differentiableAt (by simp)
  have hb i := differentiableAt_pi.mpr (ha i)
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro v
  unfold matrixAt
  rw [fderiv_pi hb]
  have hv := mul_nonneg hk (norm_nonneg v)
  apply (pi_norm_le_iff_of_nonneg hv).mpr
  intro i
  change ‖fderiv ℝ (fun y j => g i j y) x v‖ ≤ _
  rw [fderiv_pi (ha i)]
  apply (pi_norm_le_iff_of_nonneg hv).mpr
  intro j
  exact (fderiv ℝ (g i j) x).le_of_opNorm_le
    (by simpa only [norm_iteratedFDeriv_one] using (hg.2 x hx).2.2 i j 1 (by decide)) v

end IndexGeometry.GEO12.Neumann.Upgrade.Bulk
open MeasureTheory Set ExpandedFA.Sobolev
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open scoped ENNReal NNReal ContDiff
namespace IndexGeometry.GEO12.Neumann.Upgrade.Chart
open InteriorLp Bulk

abbrev Mat := SymbolMatrix 4
variable {lam K : ℝ} {m : Mat}
def form (m : Mat) (x y : X) := ∑ i, ∑ j, m i j * x i * y j

theorem form_symm (hm : m ∈ matrices lam K) (x y : X) : form m x y = form m y x := by
  unfold form
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [hm.2 i j]; ring

theorem form_pos (hl : 0 < lam) (hm : m ∈ matrices lam K) {x : X} (hx : x ≠ 0) :
    0 < form m x x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (mul_pos hl (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩)).trans_le (hm.1.2 x)

theorem form_sub (m : Mat) (x y z : X) (b : ℝ) :
    form m (x - b • y) z = form m x z - b * form m y z := by
  simp only [form,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem form_scale (m : Mat) (x y : X) (b c : ℝ) :
    form m (b • x) (c • y) = b * c * form m x y := by
  simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def Normal (m : Mat) (L : I → X) :=
  ∀ i j, weight m * form m (L i) (L j) = if i = j then 1 else 0

theorem normalize (hl : 0 < lam) (hm : m ∈ matrices lam K) : ∃ L, Normal m L := by
  obtain ⟨S,hS⟩ := Frame.normalize hl hm.1
  let r : I → X := Frame.entry S.symm
  have he (i j : I) : form m (r i) (r j) = if i = j then 1 else 0 := by
    refine Eq.trans ?_ (hS i j)
    unfold form
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      simp only [Frame.sym,Matrix.of_apply,hm.2 l k,r]; ring
  have hw : 0 < weight m := inv_pos.mpr (Real.sqrt_pos.mpr (det_pos hl hm))
  refine ⟨fun i => (Real.sqrt (weight m))⁻¹ • r i,fun i j => ?_⟩
  rw [form_scale,he,← mul_assoc,← mul_inv,Real.mul_self_sqrt hw.le,mul_inv_cancel₀ hw.ne',one_mul]

theorem align (hl : 0 < lam) (hm : m ∈ matrices lam K) (n : I) (a : X) (ha : a ≠ 0) :
    ∃ (L : I → X) (c : ℝ), 0 < c ∧ Normal m L ∧ L n = (-c) • a := by
  obtain ⟨R,hR⟩ := normalize hl hm
  have hw : 0 < weight m := inv_pos.mpr (Real.sqrt_pos.mpr (det_pos hl hm))
  let c := (Real.sqrt (weight m * form m a a))⁻¹
  have hp := mul_pos hw (form_pos hl hm ha)
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  let b := (-c) • a
  have hb : weight m * form m b b = 1 := by
    unfold b c
    rw [form_scale,neg_mul_neg,← mul_inv,Real.mul_self_sqrt hp.le]
    have := form_pos hl hm ha
    field_simp
  by_cases e : R n = b
  · exact ⟨R,c,hc,hR,e⟩
  let v := R n - b
  have hv := (form_pos hl hm (sub_ne_zero.mpr e)).ne'
  change form m v v ≠ 0 at hv
  have he : form m (R n) (R n) = form m b b :=
    mul_left_cancel₀ hw.ne' (by rw [hb,hR]; simp)
  have hsub (x y z : X) : form m (x-y) z = form m x z - form m y z := by
    simpa using form_sub m x y z 1
  have he' : form m v v = 2 * form m (R n) v := by
    unfold v
    rw [hsub,form_symm hm (R n),form_symm hm b,hsub,hsub,he,form_symm hm b (R n)]
    ring
  let d := fun x => 2 * form m x v / form m v v
  refine ⟨fun i => R i - d (R i) • v,c,hc,?_,?_⟩
  · intro i j
    dsimp only
    rw [← hR,form_sub,form_symm hm (R i),form_sub,form_symm hm v (R j - _),form_sub m (R j) v v,
      form_symm hm (R j) (R i),form_symm hm v (R i)]
    unfold d
    field_simp
    ring
  · have hd : d (R n) = 1 := by unfold d; rw [← he',div_self hv]
    dsimp only
    rw [hd,one_smul]
    exact sub_sub_cancel _ _

open ExpandedFA.Distributions
def rows (F : X →L[ℝ] X) (i : I) : X := fun j => F (coordinateVector j) i

theorem equiv {L : I → X} (h : Normal m L) :
    ∃ A : X ≃L[ℝ] X, rows A = L := by
  let B : Matrix I I ℝ := Matrix.of L
  let C : Matrix I I ℝ := weight m • (Matrix.of m * B.transpose)
  have he : B * C = 1 := by
    ext i j
    rw [Matrix.one_apply,← h]
    simp only [B,C,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,Matrix.smul_apply,
      smul_eq_mul,form,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hu : IsUnit B.det := IsUnit.of_mul_eq_one C.det (by rw [← Matrix.det_mul,he,Matrix.det_one])
  let hb := ((Matrix.isUnit_iff_isUnit_det B).mpr hu).invertible
  refine ⟨(B.toLinearEquiv' hb).toContinuousLinearEquiv,?_⟩
  funext i j
  change B.mulVec (Pi.single j 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

def sq (x : X) := ∑ i, (x i)^2
def radial (x : X) := (Real.sqrt (sq x))⁻¹ • x
def rho (c : ℝ) (x : X) := (c/2) * (1 - sq x)
def beta (L : I → X) (c : ℝ) (i : I) (x : X) (M : Mat) :=
  form M (L i) x / (c * form M x x)
def flatten (n : I) (L : I → X) (a : X) (c : ℝ) (x : X) (M : Mat) : X :=
  fun i => if i = n then rho c x else
    (∑ j, L i j * x j) - (∑ j, L i j * a j) + rho c x * beta L c i x M
def chart (n : I) (L : I → X) (a : X) (c : ℝ) (g : Cometric) (x : X) :=
  flatten n L a c x (matrixAt g (radial x))

variable {n : I} {L : I → X} {a x : X} {c : ℝ} {g : Cometric}
theorem sq_ne (hx : 0 < sq x) : x ≠ 0 := by
  rintro rfl
  simp [sq] at hx

theorem radial_unit (hx : 0 < sq x) : sq (radial x) = 1 := by
  simp only [radial,sq,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  change (Real.sqrt (sq x))⁻¹ ^ 2 * sq x = 1
  rw [inv_pow,Real.sq_sqrt hx.le,inv_mul_cancel₀ hx.ne']

theorem closed_iff : x ∈ closedBall ↔ sq x ≤ 1 := by
  have e : (ball : Set X) = {y | sq y < 1} := by
    ext y
    simp [ball, Specs.IndexGeometry.GEO12.Trace.ball,sq]
  unfold closedBall
  rw [e]
  constructor
  · exact fun h => closure_minimal (fun _ hy => le_of_lt hy)
      (isClosed_le (show Continuous sq by unfold sq; fun_prop) (continuous_const (y := (1:ℝ)))) h
  intro h
  have hs : MapsTo (fun t : ℝ => t • x) (Ioo 0 1) {y | sq y < 1} := by
    intro t ht
    change sq (t • x) < 1
    simp only [sq,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    exact (mul_le_of_le_one_right (sq_nonneg t) h).trans_lt (by nlinarith [ht.1,ht.2])
  have he := hs.closure (by fun_prop) (show (1:ℝ) ∈ closure (Ioo 0 1) by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; simp)
  simpa using he

theorem radial_reg (hx : 0 < sq x) : ContDiffAt ℝ ∞ radial x := by
  have hs : ContDiffAt ℝ ∞ sq x := by unfold sq; fun_prop
  exact ((hs.sqrt hx.ne').inv (Real.sqrt_pos.mpr hx).ne').smul contDiffAt_id

theorem radial_metric (hg : MetricBounds g lam K) (hx : 0 < sq x) :
    matrixAt g (radial x) ∈ matrices lam K :=
  matrix_mem hg (closed_iff.mpr (radial_unit hx).le)

theorem beta_reg (hl : 0 < lam) (hc : 0 < c) (hm : m ∈ matrices lam K)
    (hx : 0 < sq x) (L : I → X) (i : I) :
    ContDiffAt ℝ ∞ (fun z : X × Mat => beta L c i z.1 z.2) (x,m) := by
  unfold beta
  apply ContDiffAt.div
  · unfold form; fun_prop
  · unfold form; fun_prop
  · exact (mul_pos hc (form_pos hl hm (sq_ne hx))).ne'

theorem flatten_reg (hl : 0 < lam) (hc : 0 < c) (hm : m ∈ matrices lam K)
    (hx : 0 < sq x) (n : I) (L : I → X) (a : X) :
    ContDiffAt ℝ ∞ (fun z : X × Mat => flatten n L a c z.1 z.2) (x,m) := by
  apply contDiffAt_pi.mpr
  intro i
  unfold flatten
  by_cases hi : i = n
  · simp only [hi,↓reduceIte]; unfold rho sq; fun_prop
  simp only [hi,↓reduceIte]
  exact ContDiffAt.add (by fun_prop) (ContDiffAt.mul (by unfold rho sq; fun_prop)
    (beta_reg hl hc hm hx L i))

theorem data_reg (hg : MetricBounds g lam K) (hx : 0 < sq x) :
    ContDiffAt ℝ ∞ (fun y => (y,matrixAt g (radial y))) x := by
  have h : ContDiffAt ℝ ∞ (matrixAt g) (radial x) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      hg.1 i j _ (closed_iff.mpr (radial_unit hx).le)
  exact contDiffAt_id.prodMk (h.comp x (radial_reg hx))

theorem chart_reg (hl : 0 < lam) (hc : 0 < c) (hg : MetricBounds g lam K)
    (hx : 0 < sq x) (n : I) (L : I → X) (a : X) :
    ContDiffAt ℝ ∞ (chart n L a c g) x :=
  (flatten_reg hl hc (radial_metric hg hx) hx n L a).comp (g := fun z : X × Mat => flatten n L a c z.1 z.2) x (data_reg hg hx)

theorem rho_deriv (c : ℝ) (x : X) (j : I) :
    fderiv ℝ (rho c) x (coordinateVector j) = -c * x j := by
  have h (i : I) := (hasFDerivAt_apply (𝕜 := ℝ) i x).pow 2
  have h' := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i))).const_mul (c/2)
  rw [show fderiv ℝ (rho c) x = _ from h'.fderiv]
  simp [sum_apply,coordinateVector,Pi.single_apply]
  ring

theorem chart_rows (hl : 0 < lam) (hc : 0 < c) (hg : MetricBounds g lam K)
    (hx : sq x = 1) (n : I) (L : I → X) (a : X) (i : I) :
    rows (fderiv ℝ (chart n L a c g) x) i =
      if i = n then (-c) • x else L i - (c * beta L c i x (matrixAt g x)) • x := by
  have hp : 0 < sq x := hx.symm ▸ one_pos
  have hr := (chart_reg hl hc hg hp n L a).differentiableAt (by simp)
  have ht : radial x = x := by simp [radial,hx]
  funext j
  change (fderiv ℝ (chart n L a c g) x (coordinateVector j)) i = _
  rw [← show fderiv ℝ (fun y => chart n L a c g y i) x (coordinateVector j) = (fderiv ℝ (chart n L a c g) x (coordinateVector j)) i
    from DFunLike.congr_fun (fderiv_apply hr i) (coordinateVector j)]
  unfold chart flatten
  by_cases hi : i = n
  · simp only [hi,↓reduceIte,rho_deriv,Pi.smul_apply,smul_eq_mul]
  simp only [hi,↓reduceIte]
  have h (k : I) := (hasFDerivAt_apply (𝕜 := ℝ) k x).const_mul (L i k)
  have h' := (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => h k)).sub_const (∑ k, L i k * a k)
  have hb : DifferentiableAt ℝ (fun y => beta L c i y (matrixAt g (radial y))) x :=
    ((beta_reg hl hc (radial_metric hg hp) hp L i).comp
      (g := fun z : X × Mat => beta L c i z.1 z.2) x (data_reg hg hp)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (rho c) x := by unfold rho sq; fun_prop
  have hz : rho c x = 0 := by simp [rho,hx]
  rw [fderiv_fun_add h'.differentiableAt (hd.fun_mul hb),h'.fderiv,fderiv_fun_mul hd hb,hz,ht]
  simp only [add_apply,smul_apply,smul_eq_mul,rho_deriv]
  simp [sum_apply,Pi.single_apply,coordinateVector]
  ring

def faceRows (n : I) (L : I → X) (c : ℝ) (x : X) (m : Mat) : I → X :=
  fun i => if i = n then (-c) • x else L i - (c * beta L c i x m) • x

theorem face_normal (hl : 0 < lam) (hc : 0 < c) (hm : m ∈ matrices lam K)
    (hx : 0 < sq x) (n : I) (L : I → X) (i : I) :
    form m (faceRows n L c x m i) x = if i = n then -c * form m x x else 0 := by
  unfold faceRows
  split
  · simpa using form_scale m x x (-c) 1
  rw [form_sub]
  have hp := form_pos hl hm (sq_ne hx)
  unfold beta
  field_simp
  ring

theorem face_center (hl : 0 < lam) (hm : m ∈ matrices lam K)
    (hL : Normal m L) (hn : L n = (-c) • a) (hc : 0 < c) :
    faceRows n L c a m = L := by
  funext i
  unfold faceRows
  by_cases hi : i = n
  · simp [hi,hn]
  have he := hL i n
  have hw : 0 < weight m := inv_pos.mpr (Real.sqrt_pos.mpr (det_pos hl hm))
  have ht : form m (L i) ((-c) • a) = -c * form m (L i) a := by
    simpa using form_scale m (L i) a 1 (-c)
  rw [hn,ht,ite_eq_right hi] at he
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hw.ne')).resolve_left
    (neg_ne_zero.mpr hc.ne')
  simp [hi,beta,hz]

theorem chart_center (ha : sq a = 1) (n : I) (L : I → X) (c : ℝ) (g : Cometric) :
    chart n L a c g a = 0 := by
  funext i
  simp [chart,flatten,rho,ha]

theorem chart_side (hc : 0 < c) (n : I) (L : I → X) (a : X) (g : Cometric) (x : X) :
    0 < chart n L a c g x n ↔ x ∈ (ball : Set X) := by
  simp [chart,flatten,rho,mul_pos_iff_of_pos_left (half_pos hc),sub_pos,
    ball,Specs.IndexGeometry.GEO12.Trace.ball,sq]

end IndexGeometry.GEO12.Neumann.Upgrade.Chart

open MeasureTheory Set ExpandedFA.Sobolev
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open scoped ENNReal NNReal ContDiff Topology
namespace IndexGeometry.GEO12.Neumann.Upgrade.Chart
open InteriorLp Bulk ExpandedFA.Distributions
section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Jets (f : E → F) (x : E) (B : ℝ) :=
  ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f x‖ ≤ B

theorem compact_jets {s : Set E} (hs : IsCompact s) {f : E → F}
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ s, Jets f x B := by
  have h (i : Fin 3) := hs.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ i.val f) (fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  choose B hB using h
  refine ⟨1 + ∑ i, |B i|, le_add_of_nonneg_right (by positivity), ?_⟩
  intro x hx i hi
  let j : Fin 3 := ⟨i,by omega⟩
  exact (hB j x hx).trans ((le_abs_self _).trans ((Finset.single_le_sum
    (f := fun k => |B k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left one_pos.le)))

theorem Jets.comp {f : E → F} {g : F → G} {x : E} {B C : ℝ}
    (hg : Jets g (f x) C) (hf : Jets f x B) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hr : ContDiffAt ℝ ∞ g (f x)) (hs : ContDiffAt ℝ ∞ f x) :
    Jets (g ∘ f) x (2*C*B^2) := by
  obtain ⟨t,ht,hg'⟩ := hr.contDiffOn (m := 2) (by simp) (by simp)
  obtain ⟨s,hs',hf'⟩ := hs.contDiffOn (m := 2) (by simp) (by simp)
  let u := interior s ∩ f ⁻¹' interior t
  have ht' := mem_interior_iff_mem_nhds.mpr ht
  obtain ⟨v,hv,hvo,hx⟩ := mem_nhds_iff.mp (show u ∈ 𝓝 x from
    Filter.inter_mem (interior_mem_nhds.mpr hs') (hs.continuousAt (interior_mem_nhds.mpr ht)))
  intro i hi
  have hB' := zero_le_one.trans hB
  have h1 : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
  have h2 : (i.factorial : ℝ) ≤ 2 := by interval_cases i <;> norm_num [Nat.factorial]
  rw [← iteratedFDerivWithin_of_isOpen i hvo hx]
  refine le_trans (b := (i.factorial : ℝ) * C * B^i) ?_
    (mul_le_mul (mul_le_mul_of_nonneg_right h2 hC) (pow_le_pow_right₀ hB hi)
      (by positivity) (by positivity))
  apply norm_iteratedFDerivWithin_comp_le (hg'.mono interior_subset)
    (hf'.mono (fun y hy => interior_subset (hv hy).1)) h1 isOpen_interior.uniqueDiffOn
    hvo.uniqueDiffOn (fun y hy => (hv hy).2) hx
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen j isOpen_interior ht']
    exact hg j (hj.trans hi)
  intro j hj hj'
  rw [iteratedFDerivWithin_of_isOpen j hvo hx]
  exact (hf j (hj'.trans hi)).trans (by simpa using pow_le_pow_right₀ hB hj)

theorem Jets.projections {f : E → X × Mat} {x : E} {B : ℝ}
    (hr : ContDiffAt ℝ ∞ f x) (hB : 0 ≤ B)
    (h₁ : Jets (fun y => (f y).1) x B)
    (h₂ : ∀ i j, Jets (fun y => (f y).2 i j) x B) : Jets f x B := by
  intro k hk
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  have h (P : X × Mat →L[ℝ] ℝ) (hp : Jets (P ∘ f) x B) :
      ‖P (iteratedFDeriv ℝ k f x v)‖ ≤ B * ∏ i, ‖v i‖ := by
    have h := hp k hk
    rw [P.iteratedFDeriv_comp_left hr (by simp)] at h
    exact ContinuousMultilinearMap.le_of_opNorm_le h v
  have hb : 0 ≤ B * ∏ i, ‖v i‖ := by positivity
  rw [Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg hb).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hb).mpr fun j => ?_)
  · let P : X × Mat →L[ℝ] X := ContinuousLinearMap.fst _ _ _
    have hh : Jets (P ∘ f) x B := h₁
    have ht := hh k hk
    rw [P.iteratedFDeriv_comp_left hr (by simp)] at ht
    exact ContinuousMultilinearMap.le_of_opNorm_le ht v
  exact h ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ X Mat))) (h₂ i j)
end

variable {lam K c : ℝ} {n : I} {a : X} {m : Mat} {L : I → X} {g : Cometric}

theorem chart_jets (hl : 0 < lam) (hk : 0 < K) (hc : 0 < c)
    (ha : sq a = 1) (n : I) (L : I → X) :
    ∃ r B : ℝ, 0 < r ∧ 1 ≤ B ∧ ∀ x ∈ Metric.closedBall a r,
      0 < sq x ∧ ∀ g, MetricBounds g lam K → Jets (chart n L a c g) x B := by
  have hs : Continuous sq := by unfold sq; fun_prop
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hs).mem_nhds (show 0 < sq a by rw [ha]; norm_num))
  let U := Metric.closedBall a (r/2)
  have hp (x) (hx : x ∈ U) : 0 < sq x :=
    hr' (Metric.closedBall_subset_ball (half_lt_self hr) hx)
  have hu : IsCompact U := isCompact_closedBall _ _
  obtain ⟨A,hA,h1⟩ := compact_jets hu (fun x hx => radial_reg (hp x hx))
  obtain ⟨D,hD,h2⟩ := compact_jets hu (f := id) (fun _ _ => contDiffAt_id)
  obtain ⟨E,hE,h3⟩ := compact_jets (hu.prod (compact_matrices lam K))
    (f := fun z : X × Mat => flatten n L a c z.1 z.2)
    (fun z hz => flatten_reg hl hc hz.2 (hp z.1 hz.1) n L a)
  let B := max D (2*K*A^2)
  have hB : 1 ≤ B := hD.trans (le_max_left _ _)
  refine ⟨r/2,2*E*B^2,half_pos hr,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hE) (one_le_pow₀ hB),?_⟩
  intro x hx
  have hx' := hp x hx
  refine ⟨hx',fun g hg => ?_⟩
  have hm := radial_metric hg hx'
  let f := fun y => (y,matrixAt g (radial y))
  have hj : Jets f x B := by
    apply Jets.projections (data_reg hg hx') (zero_le_one.trans hB)
    · exact fun i hi => (h2 x hx i hi).trans (le_max_left _ _)
    intro i j
    have hm' := closed_iff.mpr (radial_unit hx').le
    have h4 : Jets (g i j) (radial x) K := (hg.2 _ hm').2.2 i j
    have h5 := h4.comp (h1 x hx) hA hk.le (hg.1 i j _ hm') (radial_reg hx')
    exact fun k h => (h5 k h).trans (le_max_right _ _)
  exact Jets.comp (f := f) (h3 (f x) ⟨hx,hm⟩) hj hB (zero_le_one.trans hE)
    (flatten_reg hl hc hm hx' n L a) (data_reg hg hx')

end IndexGeometry.GEO12.Neumann.Upgrade.Chart
open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology
namespace IndexGeometry.GEO12.Neumann.Upgrade.Chart
open InteriorLp Bulk ExpandedFA.Distributions

variable {lam K c : ℝ} {n : I} {a : X} {m : Mat} {L : I → X} {g : Cometric}

def buildRows : Mat →ₗ[ℝ] (X →L[ℝ] X) where
  toFun M := (Matrix.toLin' (Matrix.of M)).toContinuousLinearMap
  map_add' A B := by ext x i; simp [Matrix.mulVec, dotProduct, add_mul,Finset.sum_add_distrib]
  map_smul' r A := by ext x i; simp [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem build_rows (A : X →L[ℝ] X) : buildRows (rows A) = A := by
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℝ I).ext
  intro i
  rw [Pi.basisFun_apply]
  change (Matrix.of (rows A)).mulVec (Pi.single i 1) = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem closed_convex : Convex ℝ closedBall := by
  intro x hx y hy s t hs ht hst
  rw [closed_iff] at hx hy ⊢
  refine le_trans (b := s * sq x + t * sq y) ?_
    ((add_le_add (mul_le_of_le_one_right hs hx) (mul_le_of_le_one_right ht hy)).trans hst.le)
  simp only [sq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he : (s*x i+t*y i)^2 + s*t*(x i-y i)^2 = (s+t)*(s*x i^2+t*y i^2) := by ring
  rw [hst,one_mul] at he
  rw [← he]; exact le_add_of_nonneg_right (by positivity)

theorem face_cont (hl : 0 < lam) (hm : m ∈ matrices lam K)
    (ha : sq a = 1) (hc : 0 < c) (n : I) (L : I → X) :
    ContinuousAt (fun M => buildRows (faceRows n L c a M)) m := by
  apply buildRows.continuous_of_finiteDimensional.continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  unfold faceRows
  by_cases hi : i = n
  · simp only [hi,↓reduceIte]; exact continuousAt_const
  simp only [hi,↓reduceIte]
  have hb : ContinuousAt (fun M => beta L c i a M) m := by
    have h := beta_reg hl hc hm (show 0 < sq a by rw [ha]; norm_num) L i
    exact h.continuousAt.comp (f := fun M : Mat => (a,M))
      (g := fun z : X × Mat => beta L c i z.1 z.2) (by fun_prop)
  exact continuousAt_const.sub ((continuousAt_const.mul hb).smul continuousAt_const)

def err (A : X →L[ℝ] X) (M : Mat) : Mat :=
  fun i j => weight M * form M (rows A i) (rows A j) - if i = j then 1 else 0

theorem err_small (hl : 0 < lam) (hm : m ∈ matrices lam K) {A : X ≃L[ℝ] X}
    (h : Normal m (rows A)) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (B : X →L[ℝ] X) (M : Mat),
      ‖B - (A : X →L[ℝ] X)‖ < ε → ‖M - m‖ < ε → ‖err B M‖ < δ := by
  have he : err A m = 0 := by ext i j; exact sub_eq_zero.mpr (h i j)
  have hc : ContinuousAt (fun z : (X →L[ℝ] X) × Mat => err z.1 z.2) (↑A,m) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have hw : ContinuousAt (fun z : (X →L[ℝ] X) × Mat => weight z.2) (↑A,m) :=
      (weight_reg hl hm).continuousAt.comp (f := fun z : (X →L[ℝ] X) × Mat => z.2) (x := (↑A,m)) (by fun_prop)
    exact (hw.mul (by unfold form rows; fun_prop)).sub continuousAt_const
  obtain ⟨ε,hε,hb⟩ := Metric.continuousAt_iff.mp hc δ hd
  refine ⟨ε,hε,fun B M hB hM => ?_⟩
  have ht := hb (x := (B,M)) (by rw [dist_eq_norm,Prod.norm_def]; exact max_lt hB hM)
  simpa only [he,dist_zero_right] using ht

end IndexGeometry.GEO12.Neumann.Upgrade.Chart

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology
namespace IndexGeometry.GEO12.Neumann.Upgrade.Chart
open InteriorLp Bulk ExpandedFA.Distributions IndexGeometry.GEO12.Neumann.Localization
variable {lam K c : ℝ} {a : X} {m : Mat} {L : I → X} {g : Cometric}

abbrev Op := X →L[ℝ] X

theorem second_norm (f : X → X) (x : X) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

theorem inverse_control (A : X ≃L[ℝ] X) (D : ℝ) (hD : 0 ≤ D) :
    ∃ ε C : ℝ, 0 < ε ∧ ∀ Φ : OpenPartialHomeomorph X X,
      (∀ x ∈ Φ.source, ContDiffAt ℝ ∞ Φ x ∧ Jets Φ x D ∧
        ‖fderiv ℝ Φ x - (A : Op)‖ < ε) →
      ∀ y ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm y ∧
        ‖fderiv ℝ Φ.symm y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 Φ.symm y‖ ≤ C := by
  obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp A.nhds
  let s := Metric.closedBall (A : Op) (ε/2)
  have hv (P : Op) (hp : P ∈ s) : ∃ e : X ≃L[ℝ] X, (e : Op) = P :=
    hs (Metric.closedBall_subset_ball (half_lt_self he) hp)
  let J : Op → Op := ContinuousLinearMap.inverse
  have hj (P : Op) (hp : P ∈ s) : ContDiffAt ℝ ∞ J P := by
    obtain ⟨e,rfl⟩ := hv P hp
    exact contDiffAt_map_inverse e
  obtain ⟨B,hB,hb⟩ := compact_jets (isCompact_closedBall _ _) hj
  refine ⟨ε/2,max B (B*(D*B)),half_pos he,?_⟩
  intro Φ hΦ
  have hm (y) (hy : y ∈ Φ.target) : fderiv ℝ Φ (Φ.symm y) ∈ s := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (hΦ _ (Φ.map_target hy)).2.2.le
  have hi (y) (hy : y ∈ Φ.target) : ContDiffAt ℝ ∞ Φ.symm y ∧
      fderiv ℝ Φ.symm y = J (fderiv ℝ Φ (Φ.symm y)) := by
    obtain ⟨e,heq⟩ := hv _ (hm y hy)
    have hr := (hΦ _ (Φ.map_target hy)).1
    have h : HasFDerivAt Φ (e : Op) (Φ.symm y) := heq.symm ▸
      (hr.differentiableAt (by simp)).hasFDerivAt
    refine ⟨Φ.contDiffAt_symm hy h hr,?_⟩
    rw [(Φ.hasFDerivAt_symm hy h).fderiv,← heq]
    exact (ContinuousLinearMap.inverse_equiv e).symm
  intro y hy
  have ht := hb _ (hm y hy)
  have h1 : ‖fderiv ℝ Φ.symm y‖ ≤ B := by
    rw [(hi y hy).2]
    simpa only [norm_iteratedFDeriv_zero] using ht 0 (by decide)
  refine ⟨(hi y hy).1,h1.trans (le_max_left _ _),le_trans ?_ (le_max_right _ _)⟩
  have heq : fderiv ℝ Φ.symm =ᶠ[𝓝 y] J ∘ fderiv ℝ Φ ∘ Φ.symm :=
    (Φ.open_target.eventually_mem hy).mono fun t h => (hi t h).2
  have hd := ((hΦ _ (Φ.map_target hy)).1.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hd' := (hi y hy).1.differentiableAt (by simp)
  rw [second_norm, heq.fderiv_eq, fderiv_comp y
    ((hj _ (hm y hy)).differentiableAt (by simp)) (hd.comp y hd'),
    fderiv_comp y hd hd']
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul _ _ (norm_nonneg _) (zero_le_one.trans hB)
  · simpa only [norm_iteratedFDeriv_one,Function.comp_apply] using ht 1 (by decide)
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul _ h1 (norm_nonneg _) hD
  rw [← second_norm]
  exact (hΦ _ (Φ.map_target hy)).2.1 2 le_rfl

theorem cutoff {r : ℝ} (hr : 0 < r) :
    ∃ (χ : X → ℝ) (t : ℝ), 0 < t ∧ (∀ y ∈ Metric.ball (0 : X) t, χ y = 1) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Metric.closedBall 0 r ∧
      ∀ y : X, y n = 0 → fderiv ℝ χ y (coordinateVector n) = 0 := by
  let f := fun u : ℝ => Real.smoothTransition ((r^2-u)/(r^2/2))
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun u : ℝ => (r^2-u)/(r^2/2)) by fun_prop)
  have hs : ContDiff ℝ ∞ sq := by unfold sq; fun_prop
  have hsub : tsupport (f ∘ sq) ⊆ Metric.closedBall 0 r := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    have h : sq x < r^2 := by
      by_contra! ht
      exact hx (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ht) (by positivity)))
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro i
    have hi : (x i)^2 ≤ sq x :=
      Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  obtain ⟨t,ht,hu⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hs.continuous
    (continuous_const (y := r^2/2))).mem_nhds (show sq 0 < r^2/2 by simp [sq]; positivity))
  refine ⟨f ∘ sq,t,ht,?_,hf.comp hs,(isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hsub,hsub,?_⟩
  · intro y hy
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by positivity)]
    have : sq y < r^2/2 := hu hy
    linarith
  intro y hy
  rw [fderiv_comp y (hf.differentiable (by simp) _) (hs.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply]
  have h (i : I) := (hasFDerivAt_apply (𝕜 := ℝ) i y).pow 2
  have h' := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  rw [show fderiv ℝ sq y = _ from h'.fderiv]
  simp [sum_apply,coordinateVector,Pi.single_apply,hy]

theorem geometry (A : X ≃L[ℝ] X) (a : X) {D : ℝ} (hD : 1 ≤ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r →
      ∃ (U : Set X) (B : ℝ) (χ : X → ℝ), IsOpen U ∧ a ∈ U ∧ D ≤ B ∧
      ∀ f : X → X, f a = 0 →
        (∀ x ∈ Metric.ball a r, ContDiffAt ℝ ∞ f x ∧ Jets f x D ∧
          ‖fderiv ℝ f x - (A : Op)‖ < ε) →
        ∃ Φ : OpenPartialHomeomorph X X, (Φ : X → X) = f ∧ Φ.source = Metric.ball a r ∧
          Bounds Φ Φ.source B ∧ Bounds Φ.symm Φ.target B ∧ U ⊆ Φ.source ∧
          (∀ x ∈ U, χ (Φ x) = 1) ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
          tsupport χ ⊆ Φ.target ∧
          ∀ y : X, y n = 0 → fderiv ℝ χ y (coordinateVector n) = 0 := by
  have hd := zero_lt_one.trans_le hD
  obtain ⟨ε,C,he,hi⟩ := inverse_control A D hd.le
  let N := ‖(A.symm : Op)‖₊
  have hn : 0 < N⁻¹ := inv_pos.mpr (show 0 < N from A.symm.norm_pos)
  obtain ⟨k,hk,hk'⟩ := exists_between hn
  have hk0 : 0 < (k : ℝ) := hk
  refine ⟨min ε k,lt_min he hk0,?_⟩
  intro r hr
  have hnk : (k : ℝ) < (↑(N⁻¹) : ℝ) := hk'
  obtain ⟨χ,t,ht,hχ,hs,hcomp,hsupp,hder⟩ :=
    cutoff (mul_pos (sub_pos.mpr hnk) (half_pos hr))
  let R := min r (t/D)
  have hR := lt_min hr (div_pos ht hd)
  let J := N + N * (N⁻¹-k)⁻¹ * k
  let B := max D (max C (J : ℝ))
  have hB : D ≤ B := le_max_left _ _
  have hc : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have liftB {j : ℝ≥0} (h : (j : ℝ) ≤ B) : j ≤ B.toNNReal := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal]; exact h; exact hd.le.trans hB
  have hj : J ≤ B.toNNReal := liftB
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨Metric.ball a R,B,χ,Metric.isOpen_ball,Metric.mem_ball_self hR,hB,?_⟩
  intro f hfa hf
  have hdif x hx := (hf x hx).1.differentiableAt (by simp)
  have hfirst (x) (hx : x ∈ Metric.ball a r) : ‖fderiv ℝ f x‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_one] using (hf x hx).2.1 1 (by decide)
  have hap : ApproximatesLinearOn f (A : Op) (Metric.ball a r) k :=
    fun x hx y hy => (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le'
      hdif (fun z hz => (lt_min_iff.mp (hf z hz).2.2).2.le) hy hx
  let Φ := hap.toOpenPartialHomeomorph f _ (.inr hk') Metric.isOpen_ball
  have hin := hi Φ (fun x hx => ⟨(hf x hx).1,(hf x hx).2.1,(lt_min_iff.mp (hf x hx).2.2).1⟩)
  have hlip : LipschitzOnWith J Φ.symm Φ.target :=
    lipschitzOnWith_iff_restrict.mpr (hap.to_inv (.inr hk')).lipschitzWith
  have hsub : Metric.ball a R ⊆ Metric.ball a r := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨Φ,rfl,rfl,⟨Metric.isBounded_ball,fun x hx =>
    ((hf x hx).1.of_le (by simp)).contDiffWithinAt,?_,fun x hx => (hfirst x hx).trans hB,
    fun x hx => ((hf x hx).2.1 2 le_rfl).trans hB⟩,
    ⟨?_,fun y hy => ((hin y hy).1.of_le (by simp)).contDiffWithinAt,hlip.weaken hj,
      fun y hy => (hin y hy).2.1.trans hc,fun y hy => (hin y hy).2.2.trans hc⟩,
    hsub,?_,hs,hcomp,hsupp.trans ?_,hder⟩
  · apply (convex_ball a r).lipschitzOnWith_of_nnnorm_fderiv_le hdif
    exact fun x hx => liftB ((hfirst x hx).trans hB)
  · apply (Metric.isBounded_closedBall (x := (0 : X)) (r := D)).subset
    rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa only [norm_iteratedFDeriv_zero] using (hf x hx).2.1 0 (by decide)
  · intro x hx
    apply hχ
    rw [Metric.mem_ball,dist_zero_right]
    change ‖f x‖ < t
    have h := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le hdif hfirst
      (Metric.mem_ball_self hr) (hsub hx)
    rw [hfa,sub_zero] at h
    apply h.trans_lt
    rw [mul_comm,← lt_div_iff₀ hd,← dist_eq_norm]
    exact (lt_min_iff.mp (Metric.mem_ball.mp hx)).2
  have h := hap.closedBall_subset_target (.inr hk') Metric.isOpen_ball (half_pos hr).le
    (Metric.closedBall_subset_ball (x := a) (half_lt_self hr))
  rw [hfa] at h
  exact h

def Ready (b : Bool) (lam K : ℝ) (a : X) (m : Mat) :=
  ∃ (A : X ≃L[ℝ] X) (P : Mat → Op) (r D : ℝ),
    Normal m (rows A) ∧ ContinuousAt P m ∧ P m = A ∧ 0 < r ∧ 1 ≤ D ∧
    ∀ g, MetricBounds g lam K → ∃ (f : X → X) (d : I → X → ℝ),
      f a = 0 ∧ fderiv ℝ f a = P (matrixAt g a) ∧
      ∀ x ∈ Metric.ball a r, ContDiffAt ℝ ∞ f x ∧ Jets f x D ∧
        (x ∈ (ball : Set X) ↔ f x ∈ Ω b) ∧
        (b = true → ∀ i, ContDiffAt ℝ ∞ (d i) x ∧ Jets (d i) x D ∧
          (x ∈ frontier (ball : Set X) → ∀ k, d i x * pairing g x (row f x k) x =
            if k = n then x i else 0))

theorem interior_ready (hl : 0 < lam) (hm : m ∈ matrices lam K)
    (ha : a ∈ (ball : Set X)) : Ready false lam K a m := by
  obtain ⟨L,hL⟩ := normalize hl hm
  obtain ⟨A,rfl⟩ := equiv hL
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ball.isOpen.mem_nhds ha)
  let f := fun x => A (x - a)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  obtain ⟨D,hD,hj⟩ := compact_jets (isCompact_closedBall a r) (f := f)
    (fun _ _ => hf.contDiffAt)
  refine ⟨A,fun _ => A,r,D,hL,continuousAt_const,rfl,hr,hD,fun _ _ =>
    ⟨f,0,by simp [f],?_,fun x hx => ⟨hf.contDiffAt,hj x (Metric.ball_subset_closedBall hx),
      ⟨fun _ => trivial,fun _ => hs hx⟩,by simp⟩⟩⟩
  simpa [f, Function.comp_def] using (A.hasFDerivAt.comp a ((hasFDerivAt_id (𝕜 := ℝ) a).sub_const a)).fderiv

theorem on_sphere {x : X} (h : x ∈ closedBall) (hx : x ∉ (ball : Set X)) : sq x = 1 := by
  apply (closed_iff.mp h).antisymm
  by_contra! ht
  exact hx (by simpa [ball,Specs.IndexGeometry.GEO12.Trace.ball,sq] using ht)

def factor (c : ℝ) (i : I) (z : X × Mat) :=
  -(z.1 i) / (c * weight z.2 * form z.2 z.1 z.1)

theorem factor_reg (hl : 0 < lam) (hc : 0 < c) (hm : m ∈ matrices lam K)
    {x : X} (hx : 0 < sq x) (i : I) : ContDiffAt ℝ ∞ (factor c i) (x,m) := by
  have hw : ContDiffAt ℝ ∞ weight m := by
    have h : ContDiffAt ℝ ∞ (fun M : Mat => (Matrix.of M).det) m := by
      simp only [Matrix.det_apply',Matrix.of_apply]
      fun_prop
    have hd := det_pos hl hm
    exact (h.sqrt hd.ne').inv (Real.sqrt_pos.mpr hd).ne'
  have hw' : ContDiffAt ℝ ∞ (fun z : X × Mat => weight z.2) (x,m) :=
    hw.comp (x,m) (f := Prod.snd) (by fun_prop)
  exact ContDiffAt.div (by fun_prop)
    ((contDiffAt_const.mul hw').mul (by unfold form; fun_prop))
    (mul_pos (mul_pos hc (inv_pos.mpr (Real.sqrt_pos.mpr (det_pos hl hm))))
      (form_pos hl hm (sq_ne hx))).ne'

theorem factor_jets (hl : 0 < lam) (hk : 0 < K) (hc : 0 < c)
    {r : ℝ} (hp : ∀ x ∈ Metric.closedBall a r, 0 < sq x) :
    ∃ D : ℝ, ∀ x ∈ Metric.closedBall a r, ∀ g, MetricBounds g lam K →
      ∀ i, Jets (fun y => factor c i (y,matrixAt g (radial y))) x D := by
  let U := Metric.closedBall a r
  have hu : IsCompact U := isCompact_closedBall _ _
  obtain ⟨A,hA,h1⟩ := compact_jets hu (fun x hx => radial_reg (hp x hx))
  obtain ⟨D,hD,h2⟩ := compact_jets hu (f := id) (fun _ _ => contDiffAt_id)
  have he (i : I) := compact_jets (hu.prod (compact_matrices lam K))
    (f := factor c i) (fun z hz => factor_reg hl hc hz.2 (hp z.1 hz.1) i)
  choose E hE h3 using he
  let B := max D (2*K*A^2)
  have hB : 1 ≤ B := hD.trans (le_max_left _ _)
  refine ⟨∑ i, 2*E i*B^2,?_⟩
  intro x hx g hg i
  have hx' := hp x hx
  have hm := radial_metric hg hx'
  let f := fun y => (y,matrixAt g (radial y))
  have hj : Jets f x B := by
    apply Jets.projections (data_reg hg hx') (zero_le_one.trans hB)
    · exact fun i hi => (h2 x hx i hi).trans (le_max_left _ _)
    intro i j
    have hm' := closed_iff.mpr (radial_unit hx').le
    have h4 : Jets (g i j) (radial x) K := (hg.2 _ hm').2.2 i j
    have h5 := h4.comp (h1 x hx) hA hk.le (hg.1 i j _ hm') (radial_reg hx')
    exact fun k h => (h5 k h).trans (le_max_right _ _)
  intro k hk'
  apply (Jets.comp (f := f) (h3 i (f x) ⟨hx,hm⟩) hj hB (zero_le_one.trans (hE i))
    (factor_reg hl hc hm hx' i) (data_reg hg hx') k hk').trans
  exact Finset.single_le_sum (f := fun j => 2*E j*B^2)
    (fun j _ => by have := hE j; positivity) (Finset.mem_univ i)

theorem boundary_ready (hl : 0 < lam) (hk : 0 < K) (hm : m ∈ matrices lam K)
    (ha : sq a = 1) : Ready true lam K a m := by
  obtain ⟨L,c,hc,hL,hn⟩ := align hl hm n a (sq_ne (ha.symm ▸ one_pos))
  obtain ⟨A,hA⟩ := equiv hL
  obtain ⟨r,B,hr,hB,hj⟩ := chart_jets hl hk hc ha n L
  obtain ⟨D,hd⟩ := factor_jets hl hk hc (a := a) (r := r) (fun x hx => (hj x hx).1)
  refine ⟨A,fun M => buildRows (faceRows n L c a M),r,max B D,by rwa [hA],
    face_cont hl hm ha hc n L,?_,hr,hB.trans (le_max_left _ _),?_⟩
  · dsimp only; rw [face_center hl hm hL hn hc,← hA,build_rows]
  intro g hg
  let f := chart n L a c g
  let d := fun i y => factor c i (y,matrixAt g (radial y))
  have rows_eq {x : X} (hx : sq x = 1) :
      rows (fderiv ℝ f x) = faceRows n L c x (matrixAt g x) :=
    funext (chart_rows hl hc hg hx n L a)
  refine ⟨f,d,chart_center ha n L c g,by dsimp only; rw [← rows_eq ha,build_rows],?_⟩
  intro x hx
  have hx' := Metric.ball_subset_closedBall hx
  obtain ⟨hp,hj'⟩ := hj x hx'
  refine ⟨chart_reg hl hc hg hp n L a,fun k h => (hj' g hg k h).trans (le_max_left _ _),
    (chart_side hc n L a g x).symm,fun _ i => ⟨?_,fun k h =>
      (hd x hx' g hg i k h).trans (le_max_right _ _),?_⟩⟩
  · exact (factor_reg hl hc (radial_metric hg hp) hp i).comp x (data_reg hg hp)
  intro h k
  have hu := on_sphere (x := x) h.1 (by simpa only [ball.isOpen.interior_eq] using h.2)
  have hm' := matrix_mem hg (show x ∈ closedBall from h.1)
  have hw : 0 < weight (matrixAt g x) := inv_pos.mpr (Real.sqrt_pos.mpr (det_pos hl hm'))
  have hq := form_pos hl hm' (sq_ne hp)
  change factor c i (x,matrixAt g (radial x)) * (weight (matrixAt g x) *
    form (matrixAt g x) (rows (fderiv ℝ f x) k) x) = _
  rw [rows_eq hu,face_normal hl hc hm' hp,show radial x = x by simp [radial,hu]]
  unfold factor
  by_cases he : k = n
  · simp only [he,↓reduceIte]
    field_simp
  simp [he]

theorem nearby {E : Type} [NormedAddCommGroup E] {u v w : E} {D t : ℝ} {x : X}
    (hD : 0 < D) (hx : dist x a < t/2/D) (h : ‖u-v‖ ≤ D*‖x-a‖)
    (h' : dist v w < t/2) : ‖u-w‖ < t := by
  rw [lt_div_iff₀ hD,dist_eq_norm,mul_comm] at hx
  rw [dist_eq_norm] at h'
  have hh := dist_triangle u v w
  simp only [dist_eq_norm] at hh
  exact hh.trans_lt (by linarith)

theorem buildCharts : UniformCharts := by
  intro lam K δ hl hk hδ a ha m hsym hbound hpos b hb
  have hm : m ∈ matrices lam K := ⟨⟨fun i j => by
    simpa only [Real.norm_eq_abs] using hbound i j,hpos⟩,hsym⟩
  have ready : Ready b lam K a m := by
    cases b
    · exact interior_ready hl hm (by by_contra h; cases hb.mpr h)
    exact boundary_ready hl hk hm (on_sphere ha (hb.mp rfl))
  obtain ⟨A,P,r,D,hA,hP,hPm,hr,hD,hready⟩ := ready
  obtain ⟨C,hC⟩ := (compact_matrices lam K).exists_bound_of_continuousOn
    (f := fun M => weight M • M) (fun M hM =>
      ((weight_reg hl hM).continuousAt.smul continuousAt_id).continuousWithinAt)
  let H := max D (max C K)
  have hDH : D ≤ H := le_max_left _ _
  have hCH : C ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hKH : K ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hH := hD.trans hDH
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨ε,he,herr⟩ := err_small hl hm hA hδ
  obtain ⟨η,hη,hgeo⟩ := geometry A a hH
  let t := min ε η
  have ht : 0 < t := lt_min he hη
  obtain ⟨s,hs,hPs⟩ := Metric.continuousAt_iff.mp hP (t/2) (half_pos ht)
  let R := min r (t/2/H)
  have hR : 0 < R := lt_min hr (div_pos (half_pos ht) hH')
  obtain ⟨U,B,χ,hU,haU,hB,hφ⟩ := hgeo R hR
  refine ⟨Metric.ball m (min s (t/2)),U,B,χ,Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hs (half_pos ht)),hU,haU,hH.trans hB,?_⟩
  intro g hg hgO
  change dist (matrixAt g a) m < min s (t/2) at hgO
  obtain ⟨f,d,hfa,hdf,hf⟩ := hready g hg
  have sub : Metric.ball a R ⊆ Metric.ball a r := Metric.ball_subset_ball (min_le_left _ _)
  have hdiff : ∀ x ∈ Metric.ball a R, DifferentiableAt ℝ (fderiv ℝ f) x :=
    fun x hx => ((hf x (sub hx)).1.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hsecond : ∀ x ∈ Metric.ball a R, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H := by
    intro x hx
    rw [← second_norm]
    exact ((hf x (sub hx)).2.1 2 le_rfl).trans hDH
  have hclose (x) (hx : x ∈ Metric.ball a R) : ‖fderiv ℝ f x - (A : Op)‖ < t := by
    apply nearby hH' (lt_min_iff.mp (Metric.mem_ball.mp hx)).2
      ((convex_ball a R).norm_image_sub_le_of_norm_fderiv_le hdiff hsecond
        (Metric.mem_ball_self hR) hx)
    rw [hdf,← hPm]
    exact hPs (lt_min_iff.mp hgO).1
  obtain ⟨Φ,heq,hsrc,hfor,hin,hsub,hcut,hsm,hcomp,hsupp,hder⟩ :=
    hφ f hfa (fun x hx => ⟨(hf x (sub hx)).1,
      fun k h => ((hf x (sub hx)).2.1 k h).trans hDH,(lt_min_iff.mp (hclose x hx)).2⟩)
  have src (x) (hx : x ∈ Φ.source) : x ∈ Metric.ball a R := hsrc ▸ hx
  refine ⟨Φ,hH.trans hB,hfor,hin,?_,hU,hsub,hcut,hsm,hcomp,hsupp,hder,?_,?_,?_⟩
  · intro x hx
    rw [heq]
    exact (hf x (sub (src x hx))).2.2.1
  · intro x hx i j
    have h := hC _ (matrix_mem hg (subset_closure hx.2))
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((weight (matrixAt g x) • matrixAt g x) i) j).trans
      ((norm_le_pi_norm _ i).trans (h.trans (hCH.trans hB)))
  · intro x hx i j
    have hx' := src x hx.1
    have hM : ‖matrixAt g x - m‖ < t := by
      apply nearby hH' (lt_min_iff.mp (Metric.mem_ball.mp hx')).2 _ (lt_min_iff.mp hgO).2
      exact closed_convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (matrix_reg hg hz).differentiableAt (by simp))
        (fun z hz => (matrix_bound hg hk.le hz).trans hKH) ha (subset_closure hx.2)
    have h := herr _ _ (lt_min_iff.mp (hclose x hx')).1 (lt_min_iff.mp hM).1
    rw [heq,← Real.norm_eq_abs]
    exact (norm_le_pi_norm (err (fderiv ℝ f x) (matrixAt g x) i) j).trans
      ((norm_le_pi_norm _ i).trans h.le)
  intro hb'
  have hd (i) (x) (hx : x ∈ Φ.source) := (hf x (sub (src x hx))).2.2.2 hb' i
  refine ⟨d,fun i x hx => ((hd i x hx).1.of_le (by simp)).contDiffWithinAt,?_,?_⟩
  · intro i x hx
    have h := hd i x hx
    constructor
    · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
        (h.2.1 0 (by decide)).trans (hDH.trans hB)
    simpa only [norm_iteratedFDeriv_one] using (h.2.1 1 (by decide)).trans (hDH.trans hB)
  intro x hx i k
  rw [heq]
  exact (hd i x hx.1).2.2 hx.2 k

end IndexGeometry.GEO12.Neumann.Upgrade.Chart

namespace IndexGeometry.GEO12.Neumann.Localization
theorem uniformCharts : UniformCharts := Upgrade.Chart.buildCharts
end IndexGeometry.GEO12.Neumann.Localization
