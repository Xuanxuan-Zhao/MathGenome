import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.IntegrableOn
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_01
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Filter Set Manifold
namespace IndexGeometry.GEO12.YM
open Gauge Geometry C601
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {B : AtlasData M r} {A a : Fields M r 1}

lemma affine (h : Connection B A) (k : Variation B a) (t : ℝ) :
    Connection B (A + t • a) := by
  constructor
  · intro i
    constructor
    · intro V o s X e j l
      apply ContMDiffOn.add ((h.1 i).1 V o s X e j l)
      exact (contMDiffOn_const (c := t) (I' := 𝓘(ℝ, ℝ))).smul ((k.1 i).1 V o s X e j l)
    · intro x hx v
      change (A i x v + t • a i x v)ᴴ = -(A i x v + t • a i x v)
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        (h.1 i).2 x hx, (k.1 i).2 x hx, smul_neg, neg_add]
  · intro i j x hx v
    change part (A j) x v + t • a j x (fun _ => v) =
      (B.t i j x)ᴴ * (part (A i) x v + t • a i x (fun _ => v)) * B.t i j x + _
    rw [h.2 i j x hx, k.2 i j x hx]
    unfold transform
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    abel

lemma field_curv (h : Connection B A) (i : M) :
    Curvature (B.patch i) (A i) (field B A i) := by
  obtain ⟨F,hF,_⟩ := curvatureCovarianceBianchi (B.opened i) (A i) (h.1 i)
  have ex : ∃ F, Curvature (B.patch i) (A i) F := ⟨F,hF⟩
  unfold field
  rw [dite_eq_left ex]
  exact ex.choose_spec

lemma field_formula (h : Connection B A) (i x : M) (hx : x ∈ B.patch i)
    (v : Fin 2 → Tangent M x) :
    field B A i x v = exteriorD (A i) x v + wedge (A i) (A i) x v := by
  obtain ⟨F,hF,e,_⟩ := curvatureCovarianceBianchi (B.opened i) (A i) (h.1 i)
  rw [← e x hx, hF.2 x hx, (field_curv h i).2 x hx]

variable {x : M} {U : Set M} {b c : Form M r 1}
lemma dir_affine (o : IsOpen U) (hb : SmoothOnForm U b) (hc : SmoothOnForm U c)
    (hx : x ∈ U) (t : ℝ) (u v : Tangent M x) :
    dir (extend x u) (ev (b + t • c) (extend x v)) x =
      dir (extend x u) (ev b (extend x v)) x + t • dir (extend x u) (ev c (extend x v)) x := by
  have d := (evS o hb hx (extVF v)).md
  have e := (evS o hc hx (extVF v)).md
  have f : D x ((fun _ : M => t) • ev c (extend x v)) :=
    fun i j => mdifferentiableAt_const.smul (e i j)
  change dir _ (ev b (extend x v) + (fun _ : M => t) • ev c (extend x v)) x = _
  rw [dir_add d f, dir_smul mdifferentiableAt_const e, mvfderiv_const]
  simp

lemma ext_one (b : Form M r 1) (v : Fin 2 → Tangent M x) :
    exteriorD b x v =
      dir (extend x (v 0)) (ev b (extend x (v 1))) x -
      dir (extend x (v 1)) (ev b (extend x (v 0))) x := by
  rw [exteriorD, Fin.sum_univ_two]
  simp only [alt1, dir, ext_self]
  simp [sub_eq_add_neg]
  rfl

lemma wedge_one (b c : Form M r 1) (v : Fin 2 → Tangent M x) :
    wedge b c x v = part b x (v 0) * part c x (v 1) - part b x (v 1) * part c x (v 0) := by
  rw [wedge, perms2]
  simp only [alt1]
  simp

lemma expansion (h : Connection B A) (k : Variation B a) (t : ℝ)
    (i x : M) (hx : x ∈ B.patch i) (v : Fin 2 → Tangent M x) :
    field B (A + t • a) i x v = field B A i x v +
      t • dA (A i) (a i) x v + t^2 • wedge (a i) (a i) x v := by
  rw [field_formula (affine h k t) i x hx, field_formula h i x hx]
  change exteriorD (A i + t • a i) x v + wedge (A i + t • a i) (A i + t • a i) x v = _
  have hp (u : Tangent M x) : part (A i + t • a i) x u =
      part (A i) x u + t • part (a i) x u := rfl
  have hd : dA (A i) (a i) x v =
      exteriorD (a i) x v + (wedge (A i) (a i) x v + wedge (a i) (A i) x v) := by
    unfold dA gradedBracket
    simp
  rw [hd]
  simp only [ext_one, dir_affine (B.opened i) (h.1 i).1 (k.1 i).1 hx, wedge_one, hp,
    add_mul, mul_add, mul_smul_comm, smul_mul_assoc]
  module

abbrev Raw (M : Manifold) (r : ℕ) := ∀ x : M, (Fin 2 → Tangent M x) → Mat r
def base (B : AtlasData M r) (A : Fields M r 1) : Raw M r :=
  fun x v => field B A x x v
def linear (A a : Fields M r 1) : Raw M r := fun x => dA (A x) (a x) x
def quadratic (a : Fields M r 1) : Raw M r := fun x => wedge (a x) (a x) x

variable (g : RiemannianMetric M) (P : ChartPartition M)
def contract (f b : Raw M r) (x : M) : ℝ :=
  let e := basis x
  let G := (gram g x e)⁻¹
  (Nat.factorial 2 : ℝ)⁻¹ *
    ∑ I : Fin 2 → Fin M.dim, ∑ J : Fin 2 → Fin M.dim,
      (∏ k, G (I k) (J k)) * tracePair (f x (fun k => e (I k))) (b x (fun k => e (J k)))

lemma symmetric (f b : Raw M r) : contract g f b = contract g b f := by
  funext x
  have ht : (gram g x (basis x))ᵀ = gram g x (basis x) := by
    ext i j
    exact g.symm x _ _
  have hs (i j) : (gram g x (basis x))⁻¹ i j = (gram g x (basis x))⁻¹ j i := by
    change _ = ((gram g x (basis x))⁻¹)ᵀ i j
    rw [Matrix.transpose_nonsing_inv, ht]
  unfold contract
  dsimp only
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold tracePair
  rw [Matrix.trace_mul_comm]
  congr 1
  exact Finset.prod_congr rfl (fun _ _ => hs _ _)

lemma contract_add (f b c : Raw M r) :
    contract g (f + b) c = contract g f c + contract g b c := by
  funext x
  simp only [contract, Pi.add_apply, tracePair, add_mul, Matrix.trace_add, Complex.add_re,
    neg_add, mul_add, Finset.sum_add_distrib]

lemma contract_smul (t : ℝ) (b c : Raw M r) :
    contract g (t • b) c = t • contract g b c := by
  funext x
  simp only [contract, Pi.smul_apply, tracePair, smul_mul_assoc, Matrix.trace_smul,
    Complex.smul_re, ← smul_neg, mul_smul_comm, ← Finset.smul_sum]

def density (B : AtlasData M r) (A : Fields M r 1) : M → ℝ :=
  fun x => formPair g tracePair (field B A x) (field B A x) x

lemma poly (h : Connection B A) (k : Variation B a) (t : ℝ) :
    let f := base B A
    let b := linear A a
    let c := quadratic a
    density g B (A + t • a) = contract g f f + (2*t) • contract g f b +
      t^2 • (contract g b b + (2:ℝ) • contract g f c) +
      (2*t^3) • contract g b c + t^4 • contract g c c := by
  intro f b c
  have e : base B (A + t • a) = f + t • b + t^2 • c :=
    funext fun x => funext fun v => expansion h k t x x (B.covers x) v
  change contract g (base B (A + t • a)) (base B (A + t • a)) = _
  rw [e]
  have addR (u v w : Raw M r) :
      contract g u (v+w) = contract g u v + contract g u w := by
    rw [symmetric, contract_add, symmetric g v, symmetric g w]
  have smulR (s : ℝ) (u v : Raw M r) : contract g u (s • v) = s • contract g u v := by
    rw [symmetric, contract_smul, symmetric]
  simp only [contract_add, contract_smul, addR, smulR]
  rw [symmetric g b f, symmetric g c f, symmetric g c b]
  module

open MeasureTheory
def region (i : P.indices) :=
  extChartAt M.model (P.center i) '' P.piece i

def localDensity (u : M → ℝ) (i : P.indices) (z : Model M) :=
  let a := P.center i
  let x := (extChartAt M.model a).symm z
  u x * Real.sqrt (Matrix.of (fun j k => g.g x (chartFrame a x j) (chartFrame a x k))).det

def term (u : M → ℝ) (i : P.indices) := ∫ z in region P i, localDensity g P u i z

def Regular (u : M → ℝ) :=
  (∀ i, IntegrableOn (localDensity g P u i) (region P i)) ∧ Summable (term g P u)

variable {g P} {u v : M → ℝ}

lemma sum_step (hu : Regular g P u) (hv : Regular g P v) :
    Regular g P (u+v) ∧ integral g P (u+v) = integral g P u + integral g P v := by
  have e (i : P.indices) : localDensity g P (u+v) i =
      localDensity g P u i + localDensity g P v i := by
    funext z
    simp only [localDensity, Pi.add_apply, add_mul]
  have d : term g P (u+v) = term g P u + term g P v := by
    funext i
    unfold term
    rw [e]
    exact integral_add (hu.1 i) (hv.1 i)
  refine ⟨⟨fun i => ?_, d.symm ▸ hu.2.add hv.2⟩, ?_⟩
  · rw [e]
    exact (hu.1 i).add (hv.1 i)
  · change ∑' i, term g P (u+v) i = _
    rw [d]
    exact hu.2.tsum_add hv.2

lemma scale_step (hu : Regular g P u) (t : ℝ) :
    Regular g P (t • u) ∧ integral g P (t • u) = t * integral g P u := by
  have e (i : P.indices) : localDensity g P (t • u) i =
      fun z => t * localDensity g P u i z := by
    funext z
    simp only [localDensity, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have d : term g P (t • u) = fun i => t * term g P u i := by
    funext i
    unfold term
    rw [e, integral_const_mul]
  refine ⟨⟨fun i => ?_, d.symm ▸ hu.2.mul_left t⟩, ?_⟩
  · rw [e]
    exact (hu.1 i).const_mul t
  · change ∑' i, term g P (t • u) i = _
    rw [d, tsum_mul_left]
    rfl

lemma polynomial_derivative {w y z : M → ℝ}
    (hu : Regular g P u) (hv : Regular g P v) (hw : Regular g P w)
    (hy : Regular g P y) (hz : Regular g P z) :
    HasDerivAt (fun t : ℝ => (2 : ℝ)⁻¹ * integral g P
      (u + (2*t) • v + t^2 • w + (2*t^3) • y + t^4 • z)) (integral g P v) 0 := by
  have e (t : ℝ) : integral g P (u + (2*t) • v + t^2 • w + (2*t^3) • y + t^4 • z) =
      integral g P u + 2*t*integral g P v + t^2*integral g P w +
      2*t^3*integral g P y + t^4*integral g P z := by
    have b := scale_step hv (2*t)
    have c := scale_step hw (t^2)
    have d := scale_step hy (2*t^3)
    have f := scale_step hz (t^4)
    have i := sum_step hu b.1
    have j := sum_step i.1 c.1
    have k := sum_step j.1 d.1
    rw [(sum_step k.1 f.1).2, k.2, j.2, i.2, b.2, c.2, d.2, f.2]
  simp_rw [e]
  have dt := hasDerivAt_id' (0 : ℝ)
  have h := hasDerivAt_const (0 : ℝ) (integral g P u)
  have h1 := h.add ((dt.const_mul 2).mul_const (integral g P v))
  have h2 := h1.add ((dt.pow 2).mul_const (integral g P w))
  have h3 := h2.add (((dt.pow 3).const_mul 2).mul_const (integral g P y))
  have h4 := h3.add ((dt.pow 4).mul_const (integral g P z))
  convert h4.const_mul (2 : ℝ)⁻¹ using 1
  norm_num
  ring

lemma Regular.add (hu : Regular g P u) (hv : Regular g P v) : Regular g P (u+v) :=
  (sum_step hu hv).1

lemma Regular.scale (hu : Regular g P u) (t : ℝ) : Regular g P (t • u) :=
  (scale_step hu t).1

lemma Regular.sub (hu : Regular g P u) (hv : Regular g P v) : Regular g P (u-v) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hu.add (hv.scale (-1))

lemma interpolate {w y z : M → ℝ}
    (h : ∀ t : ℝ, Regular g P (u + (2*t) • v + t^2 • w + (2*t^3) • y + t^4 • z)) :
    Regular g P u ∧ Regular g P v ∧ Regular g P w ∧ Regular g P y ∧ Regular g P z := by
  have hu : Regular g P u := by simpa using h 0
  have odd (t : ℝ) : Regular g P ((4*t) • v + (4*t^3) • y) := by
    convert (h t).sub (h (-t)) using 1
    module
  have even (t : ℝ) : Regular g P ((2*t^2) • w + (2*t^4) • z) := by
    convert ((h t).add (h (-t))).sub (hu.scale 2) using 1
    module
  have hy : Regular g P y := by
    convert ((odd 2).sub ((odd 1).scale 2)).scale (1/24) using 1
    module
  have hz : Regular g P z := by
    convert ((even 2).sub ((even 1).scale 4)).scale (1/24) using 1
    module
  refine ⟨hu, ?_, ?_, hy, hz⟩
  · convert ((odd 1).sub (hy.scale 4)).scale (1/4) using 1
    module
  · convert ((even 1).sub (hz.scale 2)).scale (1/2) using 1
    module

lemma derivative_before_parts (h : Connection B A) (k : Variation B a)
    (reg : ∀ C, Connection B C → Regular g P (density g B C)) :
    HasDerivAt (fun t : ℝ => functional B g P (A + t • a))
      (integral g P (contract g (base B A) (linear A a))) 0 := by
  have R (t : ℝ) := reg _ (affine h k t)
  simp_rw [poly g h k] at R
  obtain ⟨hu,hv,hw,hy,hz⟩ := interpolate R
  change HasDerivAt (fun t : ℝ => (2 : ℝ)⁻¹ * integral g P (density g B (A + t • a))) _ 0
  simp_rw [poly g h k]
  exact polynomial_derivative hu hv hw hy hz

lemma critical_criterion {J : Fields M r 1} (hj : Variation B J)
    (rep : ∀ i x, x ∈ B.patch i → ∀ w, part (J i) x w = adjoint B g A i x w)
    (pos : pairing g P J J = 0 → ∀ i x, x ∈ B.patch i → ∀ w, part (J i) x w = 0)
    (der : ∀ a, Variation B a →
        HasDerivAt (fun t : ℝ => functional B g P (A + t • a)) (pairing g P J a) 0) :
    critical B g P A ↔ ∀ i x, x ∈ B.patch i → ∀ w, adjoint B g A i x w = 0 := by
  constructor
  · intro hc i x hx w
    rw [← rep i x hx w]
    exact pos ((der J hj).unique (hc J hj)) i x hx w
  · intro he a ha
    have van (x : M) (v : Fin 1 → Tangent M x) : J x x v = 0 := by
      rw [alt1, rep x x (B.covers x), he x x (B.covers x)]
    have zero : pairing g P J a = 0 := by
      simp [pairing, Gauge.integral, formPair, tracePair, van]
    simpa only [zero] using der a ha

def Convergence (B : AtlasData M r) (g : RiemannianMetric M) (P : ChartPartition M) :=
  ∀ C, Connection B C → Regular g P (density g B C)

def Definiteness (B : AtlasData M r) (g : RiemannianMetric M) (P : ChartPartition M) :=
  ∀ J, Variation B J → pairing g P J J = 0 →
    ∀ i x, x ∈ B.patch i → ∀ w, part (J i) x w = 0

def Parts (B : AtlasData M r) (g : RiemannianMetric M) (P : ChartPartition M)
    (A : Fields M r 1) :=
  ∃ J, Variation B J ∧
    (∀ i x, x ∈ B.patch i → ∀ w, part (J i) x w = adjoint B g A i x w) ∧
    ∀ a, Variation B a →
      integral g P (contract g (base B A) (linear A a)) = pairing g P J a

theorem reduction
    (reg : ∀ {M : Manifold} {r : ℕ}, Closed M → ∀ (B : AtlasData M r) g P, Convergence B g P)
    (pos : ∀ {M : Manifold} {r : ℕ}, Closed M → ∀ (B : AtlasData M r) g P, Definiteness B g P)
    (ibp : ∀ {M : Manifold} {r : ℕ}, Closed M → ∀ (B : AtlasData M r) g P A,
      Connection B A → Parts B g P A) :
    Specs.IndexGeometry.GEO12.firstVariation := by
  intro M r hm B g P A h
  obtain ⟨J,hj,rep,e⟩ := ibp hm B g P A h
  have der (a) (ha : Variation B a) :
      HasDerivAt (fun t : ℝ => functional B g P (A + t • a)) (pairing g P J a) 0 := by
    rw [← e a ha]
    exact derivative_before_parts h ha (reg hm B g P)
  exact ⟨⟨J,hj,rep,der⟩, critical_criterion hj rep (pos hm B g P J hj) der⟩
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry SmoothManifolds
open scoped CompactlySupported
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {B : AtlasData M r} {g : RiemannianMetric M}
  {P : ChartPartition M}

open Support.Integration in
open private volumeSeries from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration in
lemma regular_continuous (hm : Closed M)
    (G : P202.MetricData.RiemannianMetric M.presentation) (h : Integration.SameMetric g G)
    (f : M → ℝ) (hf : Continuous f) : Regular g P f := by
  let := hm.1
  let u : C_c(M, ℝ) := ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace f⟩
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hs := volumeSeries G K P u (fun a x => f x * Integration.weight g a x) (by
    intro a x hx
    unfold Integration.weight P202.VolumeData.gramMatrix
    unfold Integration.SameMetric at h
    simp only [frameCoords, h]
    rfl)
  exact ⟨hs.1,hs.2.summable⟩

lemma trace_self (b c : Mat r) (hc : cᴴ = -c) :
    tracePair b c = ∑ i, ∑ j, ((b i j).re * (c i j).re + (b i j).im * (c i j).im) := by
  have e : tracePair b c = (b * cᴴ).trace.re := by
    simp [tracePair, hc]
  rw [e]
  simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]

open Matrix in
lemma gram_bound {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hd : D.PosDef)
    (b : Fin n → Mat r) (hb : ∀ i, (b i)ᴴ = - b i) :
    let z := ∑ i, ∑ j, D i j * tracePair (b i) (b j)
    0 ≤ z ∧ (z = 0 → ∀ i, b i = 0) := by
  let Q := fun v : Fin n → ℝ => star v ⬝ᵥ (D *ᵥ v)
  let R := fun k l i => (b i k l).re
  let I := fun k l i => (b i k l).im
  have hn (v) : 0 ≤ Q v := hd.posSemidef.dotProduct_mulVec_nonneg v
  have hz (v) (hv : Q v = 0) : v = 0 := by
    by_contra hh
    exact (hd.dotProduct_mulVec_pos hh).ne' hv
  have e : (∑ i, ∑ j, D i j * tracePair (b i) (b j)) =
      ∑ k, ∑ l, (Q (R k l) + Q (I k l)) := by
    simp_rw [fun i j => trace_self (b i) (b j) (hb j), Finset.mul_sum]
    conv_lhs =>
      arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    conv_lhs =>
      arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Q, R, I, dotProduct, mulVec, Pi.star_apply, star_trivial,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  dsimp only
  rw [e]
  have hp (k l) : 0 ≤ Q (R k l) + Q (I k l) := add_nonneg (hn _) (hn _)
  have hq (k) := Finset.sum_nonneg (s := Finset.univ) (fun l _ => hp k l)
  refine ⟨Finset.sum_nonneg (fun k _ => hq k), ?_⟩
  intro h i
  ext k l
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hq k)).mp h k (Finset.mem_univ _)
  have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hp k l)).mp hk l (Finset.mem_univ _)
  have p := (add_eq_zero_iff_of_nonneg (hn _) (hn _)).mp hl
  exact Complex.ext (congrFun (hz _ p.1) i) (congrFun (hz _ p.2) i)

lemma one_point (A : Form M r 1) (x : M) (sk : ∀ v, (A x v)ᴴ = -A x v) :
    0 ≤ formPair g tracePair A A x ∧
    (formPair g tracePair A A x = 0 → ∀ w, part A x w = 0) := by
  let b := basis x
  let D := (gram g x b)⁻¹
  let c := fun i => part A x (b i)
  have pd : (gram g x b).PosDef :=
    MetricVolumeResults.bilinear_gram_posDef (g.g x) (g.symm x) (g.positive x) b
  have e : formPair g tracePair A A x = ∑ i, ∑ j, D i j * tracePair (c i) (c j) := by
    unfold formPair
    dsimp only
    rw [Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    let E := (Equiv.funUnique (Fin 1) (Fin M.dim)).symm
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.prod_univ_one]
    rfl
  rw [e]
  obtain ⟨hp,hz⟩ := gram_bound D pd.inv c (fun i => sk _)
  refine ⟨hp, fun h w => ?_⟩
  change C601.L A x w = 0
  rw [← b.sum_repr w, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, show C601.L A x (b i) = 0 from hz h i, smul_zero]

def square (g : RiemannianMetric M) (J : Fields M r 1) (x : M) :=
  formPair g tracePair (J x) (J x) x

lemma definite_of_pointwise {J : Fields M r 1} (h : Variation B J)
    (hz : ∀ x, square g J x = 0) :
    ∀ i x, x ∈ B.patch i → ∀ w, part (J i) x w = 0 := by
  intro i x hx w
  have e := (one_point (g := g) (J x) x ((h.1 x).2 x (B.covers x))).2 (hz x) w
  unfold part at *
  rw [h.2 x i x ⟨B.covers x,hx⟩, e, mul_zero, zero_mul]

end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry SmoothManifolds MeasureTheory Atlas
open P202.Geometry.RiemannianVolume
open scoped CompactlySupported ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {B : AtlasData M r} {g : RiemannianMetric M}
  {P : ChartPartition M}
open private chartEmbedding chartWeight measure_chart_local chartWeight_continuous
  chartEmbedding_measurableEmbedding from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

lemma volume_support (hm : Closed M) (G : P202.MetricData.RiemannianMetric M.presentation)
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.Regular]
    (he : ∀ f : C_c(M, ℝ), (∫ x, f x ∂μ) = P202.VolumeData.integral G f) :
    μ.IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨x,hx⟩ hz
  let c := chart M x
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hc := M.compatible (chart_mem_atlas _ x)
  let V : Set c.source := Subtype.val ⁻¹' U
  have hv : (μ.comap (Subtype.val : c.source → M)) V = 0 := by
    rw [(MeasurableEmbedding.subtype_coe c.open_source.measurableSet).comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hz
  rw [measure_chart_local G μ he K c hc,
    withDensity_apply_eq_zero (chartWeight_continuous G K c hc).measurable.ennreal_ofReal,
    (chartEmbedding_measurableEmbedding c).comap_apply] at hv
  have hi : M.model.IsInteriorPoint x := by
    apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ M.model.boundary M
    simp [hm.2]
  have hn := extChartAt_image_nhds_mem_nhds_of_mem_interior_range
    (mem_extChartAt_source (I := M.model) x) hi
    (inter_mem (ho.mem_nhds hx) (c.open_source.mem_nhds (mem_chart_source _ x)))
  refine (Measure.measure_pos_of_mem_nhds volume hn).ne' (measure_mono_null ?_ hv)
  rintro z ⟨y,⟨hy,hyc⟩,rfl⟩
  refine ⟨⟨y,hyc⟩,⟨?_,hy⟩,(Support.AtlasComparison.extValue M x y).symm⟩
  apply ENNReal.ofReal_ne_zero_iff.mpr
  unfold chartWeight
  rw [(density_coordinates G K c hc _).1]
  exact (density_coordinates G K c hc _).2

lemma definite_continuous (hm : Closed M) (G : P202.MetricData.RiemannianMetric M.presentation)
    (hg : Integration.SameMetric g G)
    (hc : ∀ J, Variation B J → Continuous (square g J)) : Definiteness B g P := by
  intro J hj hz
  let := hm.1
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ,hr,fin,he,_⟩ := measure_chart_exists G
  let : μ.Regular := hr
  let : IsFiniteMeasureOnCompacts μ := ⟨fin⟩
  let := volume_support hm G μ he
  let f : C_c(M, ℝ) := ⟨⟨square g J,hc J hj⟩,HasCompactSupport.of_compactSpace _⟩
  have hi : Integrable f μ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hn : 0 ≤ᵐ[μ] (f : M → ℝ) := Filter.Eventually.of_forall fun x =>
    (one_point (g := g) (J x) x ((hj.1 x).2 x (B.covers x))).1
  have heq : ∫ x, f x ∂μ = 0 := by
    rw [he, Support.Integration.volumeComparison M g G hg P f]
    exact hz
  have ae := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp heq
  apply definite_of_pointwise (g := g) hj
  exact congrFun (Measure.eq_of_ae_eq ae f.continuous continuous_zero)
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {B : AtlasData M r} {A : Fields M r 1}

lemma curvature_local {U : Set M} (o : IsOpen U) (b c : Form M r 1)
    (e : ∀ y ∈ U, ∀ v, part b y v = part c y v)
    (x : M) (hx : x ∈ U) (v w : Tangent M x) :
    curvatureAt b x v w = curvatureAt c x v w := by
  have eq (X : TangentField M) : ev b X =ᶠ[𝓝 x] ev c X := by
    filter_upwards [o.mem_nhds hx] with y hy
    exact e y hy _
  rw [curv, curv, Rext, Rext, dir_congr (eq _), dir_congr (eq _),
    (eq _).self_of_nhds, (eq _).self_of_nhds]

lemma overlap (h : Connection B A) (i j x : M) (hx : x ∈ B.patch i ∩ B.patch j)
    (v : Fin 2 → Tangent M x) :
    field B A j x v = (B.t i j x)ᴴ * field B A i x v * B.t i j x := by
  let U := B.patch i ∩ B.patch j
  have o : IsOpen U := (B.opened i).inter (B.opened j)
  have pot : Potential U (A i) :=
    ⟨fun V op s => (h.1 i).1 V op (fun _ hy => (s hy).1), fun y hy => (h.1 i).2 y hy.1⟩
  obtain ⟨F,hF,_,covar,_⟩ := curvatureCovarianceBianchi o (A i) pot
  obtain ⟨c,e,covc⟩ := covar (B.t i j) (B.change i j)
  have ee : ∀ y ∈ U, ∀ w, part (A j) y w = part c y w :=
    fun y hy w => (h.2 i j y hy w).trans (e y hy w).symm
  rw [(field_curv h j).2 x hx.2, curvature_local o _ _ ee x hx, covc x hx,
    hF.2 x hx, (field_curv h i).2 x hx.1]
  rfl

lemma conjugation (u b c : Mat r) (hu : Gauge.Unitary u) :
    tracePair (uᴴ * b * u) (uᴴ * c * u) = tracePair b c := by
  unfold tracePair
  rw [← mul_assoc, ← mul_assoc, mul_assoc (uᴴ * b) u, hu.2, mul_one,
    Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hu.2, one_mul]

lemma invariant (g : RiemannianMetric M) {q : ℕ} (b c : Form M r q)
    (x : M) (u : Mat r) (hu : Gauge.Unitary u)
    (e : ∀ v, c x v = uᴴ * b x v * u) :
    formPair g tracePair c c x = formPair g tracePair b b x := by
  simp only [formPair, e, fun s t => conjugation u s t hu]

lemma density_local (g : RiemannianMetric M) (h : Connection B A) (i x : M) (hx : x ∈ B.patch i) :
    density g B A x = formPair g tracePair (field B A i) (field B A i) x :=
  invariant g _ _ x (B.t i x x) ((B.change i x).2 x ⟨hx,B.covers x⟩)
    (overlap h i x x ⟨hx,B.covers x⟩)

lemma square_local (g : RiemannianMetric M) (h : Variation B A) (i x : M) (hx : x ∈ B.patch i) :
    square g A x = formPair g tracePair (A i) (A i) x :=
  invariant g _ _ x (B.t i x x) ((B.change i x).2 x ⟨hx,B.covers x⟩)
    (h.2 i x x ⟨hx,B.covers x⟩)
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Geometry SmoothManifolds Atlas Support.Integration P202.MetricData
open private cb cbSmooth E from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold}
lemma matching (g : IndexGeometry.GEO12.RiemannianMetric M) :
    ∃ G : P202.MetricData.RiemannianMetric M.presentation, Integration.SameMetric g G := by
  let S := M.presentation
  let R := tangentRealization S
  let K := (tangentStructure S).fiberCoordinates
  let T := fun x => (tangentEquiv M x).symm
  let F := fun x => (g.g x).compl₁₂ (T x).toLinearMap (T x).toLinearMap
  refine ⟨⟨F,fun x u v => g.symm x _ _,fun x v hv => g.positive x _ ?_,?_⟩,?_⟩
  · exact (map_ne_zero_iff _ (T x).injective).mpr hv
  · intro c j k
    rw [R.baseSet]
    let b := cb K c.val c.property
    have sm := cbSmooth K c.val c.property
    let t := R.space.bundle.trivialization c
    have eq (x : M) (hx : x ∈ c.val.source) (i : Fin M.dim) :
        T x (t.symm x (Pi.single i 1)) = b x i := by
      have hs : x ∈ t.baseSet := by
        unfold t
        rw [R.space.bundle.trivialization_baseSet, R.baseSet]
        exact hx
      have he : K.equiv c.val c.property x hx (t.symm x (Pi.single i 1)) = Pi.single i 1 := by
        rw [← R.coordinates c x hx, t.apply_mk_symm hs]
      have heq := (K.equiv c.val c.property x hx).eq_symm_apply.mpr he
      simp only [b, cb, dite_eq_left hx, Module.Basis.map_apply, E, LinearEquiv.symm_trans_apply]
      rw [heq]
      rw [Pi.basisFun_apply]
    let f := fun x => F x (t.symm x (Pi.single j 1)) (t.symm x (Pi.single k 1))
    have hf : ScalarOn M c.val.source f := by
      apply ContMDiffOn.congr (g.smooth _ c.val.open_source _ _ (sm j) (sm k))
      intro x hx
      change g.g x (T x _) (T x _) = _
      rw [eq x hx j, eq x hx k]
    intro x hx
    exact (scalarContDiffAt_iff _ _ _ _).mp
      ((Support.AtlasComparison.scalars M _ c.val.open_source f).mp hf x hx)
  · intro x v w
    change g.g x ((tangentEquiv M x).symm (tangentEquiv M x v))
      ((tangentEquiv M x).symm (tangentEquiv M x w)) = _
    simp
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry SmoothManifolds
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r q : ℕ} {x : M}
variable (g : RiemannianMetric M)

def dual (e : Frame M x) (i : Fin M.dim) :=
  ∑ j, (gram g x e)⁻¹ i j • e j

lemma dual_eq (e : Frame M x) (i : Fin M.dim) (v : Tangent M x) :
    g.g x (dual g e i) v = e.repr v i := by
  let D := gram g x e
  have pd : D.PosDef :=
    MetricVolumeResults.bilinear_gram_posDef (g.g x) (g.symm x) (g.positive x) e
  have he (j) : g.g x (e j) v = (D.mulVec (e.equivFun v)) j := by
    conv_lhs => rhs; rw [← e.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, D, gram,
      Matrix.of_apply, Module.Basis.equivFun_apply, mul_comm]
  simp only [dual, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, he]
  change (D⁻¹.mulVec (D.mulVec (e.equivFun v))) i = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr pd.det_pos.ne'),
    Matrix.one_mulVec]
  rfl

lemma dual_change (e b : Frame M x) (j : Fin M.dim) :
    dual g b j = ∑ i, b.repr (e i) j • dual g e i := by
  let u := dual g b j
  let v := ∑ i, b.repr (e i) j • dual g e i
  have h (w : Tangent M x) : g.g x u w = g.g x v w := by
    unfold u v
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      dual_eq]
    conv_lhs => rw [← e.sum_repr w]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  by_contra hn
  exact (g.positive x (u-v) (sub_ne_zero.mpr hn)).ne' (by
    rw [map_sub (g.g x), LinearMap.sub_apply, h, sub_self])

lemma tr_sum {ι : Type} [Fintype ι] (a : Mat r) (c : ι → ℝ) (b : ι → Mat r) :
    tracePair a (∑ i, c i • b i) = ∑ i, c i * tracePair a (b i) := by
  simp only [tracePair, Finset.mul_sum, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, Complex.smul_re, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]

lemma expand (A : Form M r q) (x : M) (c : Fin q → Fin M.dim → ℝ)
    (e : Fin M.dim → Tangent M x) :
    A x (fun k => ∑ j, c k j • e j) =
    ∑ J : Fin q → Fin M.dim, (∏ k, c k (J k)) • A x (fun k => e (J k)) := by
  let L := (A x).toMultilinearMap
  exact (L.map_sum (α := fun _ => Fin M.dim) (fun i j => c i j • e j)).trans
    (Finset.sum_congr rfl fun J _ => L.map_smul_univ (fun i => c i (J i)) (fun i => e (J i)))

def frameSum (A : Form M r q) (x : M) (e : Frame M x) :=
  ∑ I : Fin q → Fin M.dim,
    tracePair (A x (fun k => e (I k))) (A x (fun k => dual g e (I k)))

lemma frameChange (A : Form M r q) (x : M) (e b : Frame M x) :
    frameSum g A x e = frameSum g A x b := by
  have he (I : Fin q → Fin M.dim) :
      tracePair (A x (fun k => e (I k))) (A x (fun k => dual g e (I k))) =
      ∑ J : Fin q → Fin M.dim, (∏ k, b.repr (e (I k)) (J k)) *
        tracePair (A x (fun k => b (J k))) (A x (fun k => dual g e (I k))) := by
    have s := expand A x (fun k j => b.repr (e (I k)) j) b
    simp only [Module.Basis.sum_repr] at s
    rw [s]
    simp only [tracePair, Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul,
      Complex.re_sum, Complex.smul_re, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  unfold frameSum
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  have s := expand A x (fun k i => b.repr (e i) (J k)) (dual g e)
  simp only [← dual_change] at s
  rw [s, tr_sum]
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry SmoothManifolds
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r q : ℕ} {B : AtlasData M r}
variable (g : RiemannianMetric M)

def inFrame (A : Form M r q) (e : ∀ x : M, Frame M x) (x : M) : ℝ :=
  (Nat.factorial q : ℝ)⁻¹ *
    ∑ I : Fin q → Fin M.dim, ∑ J : Fin q → Fin M.dim,
      (∏ k, (gram g x (e x))⁻¹ (I k) (J k)) *
        tracePair (A x (fun k => e x (I k))) (A x (fun k => e x (J k)))

lemma frame_eq (A : Form M r q) (e : ∀ x : M, Frame M x) (x : M) :
    inFrame g A e x = (Nat.factorial q : ℝ)⁻¹ * frameSum g A x (e x) := by
  unfold inFrame frameSum
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  have he := expand A x (fun k j => (gram g x (e x))⁻¹ (I k) j) (e x)
  unfold dual
  rw [he, tr_sum]

lemma scalar_frame (A : Form M r q) (e : ∀ x : M, Frame M x) :
    (fun x => formPair g tracePair A A x) = inFrame g A e := by
  funext x
  change inFrame g A basis x = _
  rw [frame_eq, frame_eq, frameChange g A x (basis x) (e x)]

private lemma cont_sum {X ι K : Type} [TopologicalSpace X] [Fintype ι] [RCLike K]
    {x : X} {f : ι → X → K} (h : ∀ i ∈ Finset.univ, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i, f i y) x := tendsto_finsetSum _ h

private lemma cont_prod {X ι : Type} [TopologicalSpace X] [Fintype ι]
    {x : X} {f : ι → X → ℝ} (h : ∀ i ∈ Finset.univ, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∏ i, f i y) x := tendsto_finsetProd _ h

open Support.Integration in
open private cb cbSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration in
lemma continuous_pair {A : Form M r q} {U : Set M} (o : IsOpen U)
    (h : SmoothOnForm U A) (x : M) (hx : x ∈ U) :
    ContinuousAt (fun y => formPair g tracePair A A y) x := by
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  let c := Atlas.chart M x
  have hc := M.compatible (chart_mem_atlas _ x)
  let e := cb K c hc
  have he : FrameOn M c.source e := cbSmooth K c hc
  have m : x ∈ c.source := mem_chart_source _ _
  have hg : ContinuousAt (fun y => gram g y (e y)) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (g.smooth _ c.open_source _ _ (he i) (he j)).continuousOn.continuousAt
      (c.open_source.mem_nhds m)
  have pd : (gram g x (e x)).PosDef :=
    MetricVolumeResults.bilinear_gram_posDef (g.g x) (g.symm x) (g.positive x) (e x)
  have hi : ContinuousAt (fun y => (gram g y (e y))⁻¹) x := by
    apply (continuousAt_matrix_inv _ _).comp hg
    simp only [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ pd.det_pos.ne'
  have hh (I : Fin q → Fin M.dim) (i j : Fin r) :
      ContinuousAt (fun y => A y (fun k => e y (I k)) i j) x := by
    have s := h (U ∩ c.source) (o.inter c.open_source) inter_subset_left
      (fun k y => e y (I k)) (fun k => ContMDiffOn.mono (he (I k)) inter_subset_right) i j
    exact s.continuousOn.continuousAt ((o.inter c.open_source).mem_nhds ⟨hx,m⟩)
  rw [scalar_frame g A e]
  unfold inFrame
  apply continuousAt_const.mul
  apply cont_sum
  intro I _
  apply cont_sum
  intro J _
  apply ContinuousAt.mul
  · apply cont_prod
    intro k _
    exact continuousAt_pi.mp (continuousAt_pi.mp hi (I k)) (J k)
  · unfold tracePair
    apply ContinuousAt.neg
    apply Complex.continuous_re.continuousAt.comp
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply cont_sum
    intro i _
    apply cont_sum
    intro j _
    exact (hh I i j).mul (hh J j i)
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry
variable {M : Manifold} {r : ℕ} {B : AtlasData M r} {A : Fields M r 1}

lemma density_cont (g : RiemannianMetric M) (h : Connection B A) :
    Continuous (density g B A) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuous_pair g (B.opened x) (field_curv h x).1 x (B.covers x)).congr
  filter_upwards [(B.opened x).mem_nhds (B.covers x)] with y hy
  exact (density_local g h x y hy).symm

lemma square_cont (g : RiemannianMetric M) (h : Variation B A) :
    Continuous (square g A) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuous_pair g (B.opened x) (h.1 x).1 x (B.covers x)).congr
  filter_upwards [(B.opened x).mem_nhds (B.covers x)] with y hy
  exact (square_local g h x y hy).symm

theorem convergence (hm : Closed M) (B : AtlasData M r)
    (g : RiemannianMetric M) (P : ChartPartition M) : Convergence B g P := by
  obtain ⟨G,hg⟩ := matching g
  exact fun C hc => regular_continuous hm G hg _ (density_cont g hc)

theorem definiteness (hm : Closed M) (B : AtlasData M r)
    (g : RiemannianMetric M) (P : ChartPartition M) : Definiteness B g P := by
  obtain ⟨G,hg⟩ := matching g
  exact definite_continuous hm G hg (fun _ => square_cont g)

theorem firstVariation_of_parts
    (ibp : ∀ {M : Manifold} {r : ℕ}, Closed M → ∀ (B : AtlasData M r) g P A,
      Connection B A → Parts B g P A) :
    Specs.IndexGeometry.GEO12.firstVariation :=
  reduction convergence definiteness ibp
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry SmoothManifolds
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {B : AtlasData M r} {A a : Fields M r 1}
variable (g : RiemannianMetric M) (P : ChartPartition M)

def firstDensity (B : AtlasData M r) (A a : Fields M r 1) : M → ℝ :=
  contract g (base B A) (linear A a)

lemma first_regular (hm : Closed M) (h : Connection B A) (k : Variation B a) :
    Regular g P (firstDensity g B A a) := by
  have R (t : ℝ) := convergence hm B g P _ (affine h k t)
  simp_rw [poly g h k] at R
  exact (interpolate R).2.1

theorem first_derivative (hm : Closed M) (h : Connection B A) (k : Variation B a) :
    HasDerivAt (fun t : ℝ => functional B g P (A + t • a))
      (integral g P (firstDensity g B A a)) 0 :=
  derivative_before_parts h k (convergence hm B g P)

theorem weak_criterion (hm : Closed M) (h : Connection B A) :
    critical B g P A ↔ ∀ a, Variation B a → integral g P (firstDensity g B A a) = 0 := by
  constructor
  · exact fun hc a ha => (first_derivative g P hm h ha).unique (hc a ha)
  · intro he a ha
    simpa only [he a ha] using first_derivative g P hm h ha

open P202.ConnectionData P202.LeviCivitaData

def CurrentIdentity (B : AtlasData M r) (A J : Fields M r 1) :=
  ∀ (G : P202.MetricData.RiemannianMetric M.presentation), Integration.SameMetric g G →
  ∀ (C : P202.ConnectionData.Connection (tangentBundle M.presentation)), IsLeviCivita G C →
  ∀ a, Variation B a → ∃ X : Field M.presentation, ∀ x,
    P202.ScalarData.divergence C X x =
      firstDensity g B A a x - formPair g tracePair (J x) (a x) x

lemma integrate_current (hm : Closed M) (h : Connection B A)
    {J : Fields M r 1} (hj : Variation B J)
    (rep : ∀ i x, x ∈ B.patch i → ∀ w, part (J i) x w = adjoint B g A i x w)
    (curr : CurrentIdentity g B A J) : Parts B g P A := by
  refine ⟨J,hj,rep,?_⟩
  intro a ha
  obtain ⟨G,hg⟩ := matching g
  obtain ⟨C,hc,_⟩ := P202.Geometry.LeviCivita.exists_unique G
  obtain ⟨X,hx⟩ := curr G hg C hc a ha
  let := hm.1
  obtain ⟨F,hF,zero⟩ := P202.Geometry.DivergenceGreen.divergence_boundaryless G C hc
    ((Support.Integration.boundary_eq M).trans hm.2) X (isClosed_closure.isCompact)
  have z : integral g P F = 0 :=
    (Support.Integration.volumeComparison M g G hg P F).symm.trans zero
  have rf := regular_continuous (P := P) hm G hg (F : M → ℝ) F.continuous
  have e : (fun x => formPair g tracePair (J x) (a x) x) =
      firstDensity g B A a + (-1:ℝ) • (F : M → ℝ) := by
    funext x
    simp only [Pi.add_apply, Pi.neg_apply, neg_one_smul, hF, hx]
    abel
  unfold pairing
  rw [e, (sum_step (first_regular g P hm h ha) (scale_step rf (-1)).1).2,
    (scale_step rf (-1)).2, z, mul_zero, add_zero]
  rfl
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {B : AtlasData M r} {A : Fields M r 1}
  {x : M} {U : Set M}

lemma pair_smooth {F : Form M r 2} (o : IsOpen U) (h : SmoothOnForm U F) (hx : x ∈ U)
    (u v : Tangent M x) : S x (pair F (extend x u) (extend x v)) := by
  obtain ⟨V,s,op,m⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds hx) (inter_mem (extVF u) (extVF v)))
  have hh := h V op (fun _ hy => (s hy).1) ![extend x u, extend x v] (by
    intro i y hy
    fin_cases i
    · exact (s hy).2.1.contMDiffWithinAt
    · exact (s hy).2.2.contMDiffWithinAt)
  have e (y : M) : (fun i => (![extend x u, extend x v] i) y) =
      ![extend x u y, extend x v y] := by funext i; fin_cases i <;> rfl
  simp_rw [e] at hh
  exact fun i j => (hh i j).contMDiffAt (op.mem_nhds m)

def covMatrix (b : Form M r 1) (f : M → Mat r) (x : M) (u : Tangent M x) :=
  diff f x u + part b x u * f x - f x * part b x u

lemma covMatrix_change {f b t : M → Mat r} (hf : S x f) (hb : S x b) (ht : S x t)
    (hu : Gauge.Unitary (t x)) (eq : t * b =ᶠ[𝓝 x] f * t)
    (c d : Form M r 1) (v : Tangent M x) (hd : part d x v = transform c t x v) :
    covMatrix d b x v = (t x)ᴴ * covMatrix c f x v * t x := by
  have de := dir_congr (X := extend x v) eq
  rw [dir_mul ht hb, dir_mul hf ht] at de
  simp only [dir,ext_self] at de
  have ee : t x * b x = f x * t x := eq.self_of_nhds
  have he : t x * part d x v = part c x v * t x + diff t x v := by
    rw [hd,transform]
    simp only [mul_add, ← mul_assoc, hu.2, one_mul]
  apply_fun (t x * ·) using (show Function.Injective (t x * ·) from by
    intro p q h
    simpa only [← mul_assoc, hu.1, one_mul] using congrArg ((t x)ᴴ * ·) h)
  unfold covMatrix
  dsimp only
  rw [mul_sub, mul_add, ← mul_assoc, he, ← mul_assoc, ee,
    show t x * diff b x v = _ from eq_sub_of_add_eq' de,
    add_mul, mul_assoc (part c x v), ee, mul_assoc (f x) (t x), he,
    ← mul_assoc (t x) (_ * _) (t x), ← mul_assoc (t x) (t x)ᴴ, hu.2, one_mul]
  noncomm_ring

variable (g : RiemannianMetric M)
def nablaTwo (b : Form M r 1) (F : Form M r 2) (x : M) (u v w : Tangent M x) :=
  covMatrix b (pair F (extend x v) (extend x w)) x u -
    F x ![leviCivita g (extend x v) x u, w] - F x ![v, leviCivita g (extend x w) x u]

lemma adjoint_eq (b : Form M r 1) (F : Form M r 2) (x : M) (w : Tangent M x) :
    adjointTwo g b F x w = -(∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
      nablaTwo g b F x (basis x i) (basis x j) w) := by
  simp only [adjointTwo, nablaTwo, covMatrix, pair, ext_self]
  rfl

lemma nabla_change (h : Connection B A) (i j : M) (hx : x ∈ B.patch i ∩ B.patch j)
    (u v w : Tangent M x) :
    nablaTwo g (A j) (field B A j) x u v w =
    (B.t i j x)ᴴ * nablaTwo g (A i) (field B A i) x u v w * B.t i j x := by
  have o := (B.opened i).inter (B.opened j)
  have hG := B.change i j
  have hf := pair_smooth (B.opened i) (field_curv h i).1 hx.1 v w
  have hb := pair_smooth (B.opened j) (field_curv h j).1 hx.2 v w
  have he : B.t i j * pair (field B A j) (extend x v) (extend x w) =ᶠ[𝓝 x]
      pair (field B A i) (extend x v) (extend x w) * B.t i j := by
    filter_upwards [o.mem_nhds hx] with y hy
    simp only [Pi.mul_apply, pair, overlap h i j y hy, ← mul_assoc, (hG.2 y hy).2, one_mul]
  unfold nablaTwo
  rw [covMatrix_change hf hb (gs o hx hG).self_of_nhds (hG.2 x hx) he _ _ _ (h.2 i j x hx u),
    overlap h i j x hx, overlap h i j x hx]
  simp only [mul_sub,sub_mul]

lemma adjoint_change (h : Connection B A) (i j : M) (hx : x ∈ B.patch i ∩ B.patch j)
    (w : Tangent M x) :
    adjoint B g A j x w = (B.t i j x)ᴴ * adjoint B g A i x w * B.t i j x := by
  simp only [adjoint, adjoint_eq, nabla_change g h i j hx, mul_neg, neg_mul,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {B : AtlasData M r} {A : Fields M r 1}
  {x : M} {U : Set M}

lemma skew_diff {f : M → Mat r} (hf : S x f) (hs : ∀ᶠ y in 𝓝 x, (f y)ᴴ = -f y)
    (v : Tangent M x) : (diff f x v)ᴴ = -diff f x v := by
  have de := dir_congr (X := extend x v)
    (show (fun y => (f y)ᴴ) =ᶠ[𝓝 x] -f from hs)
  simp only [dir,ext_self] at de
  rw [← show diff (-f) x v = -diff f x v by
    ext i j
    exact DFunLike.congr_fun (mvfderiv_neg (I := M.model) (g := fun y => f y i j) (x := x)) v,
    ← de]
  ext i j
  change Complex.conjCLE (mvfderiv M.model (fun y => f y j i) x v) =
    mvfderiv M.model (fun y => (f y)ᴴ i j) x v
  rw [chartD (hf.md j i),chartD (hf.star.md i j)]
  let φ := extChartAt M.model x
  let b := fun z => f (φ.symm z) j i
  have u := M.model.uniqueDiffOn (φ x) (show φ x ∈ range M.model from ⟨_,rfl⟩)
  have hd : DifferentiableWithinAt ℝ b (range M.model) (φ x) :=
    ((mdifferentiableAt_iff _ _).mp (hf.md j i)).2
  have e := fderiv_comp_fderivWithin (φ x) Complex.conjCLE.differentiableAt hd u
  rw [Complex.conjCLE.fderiv] at e
  exact (DFunLike.congr_fun e (tangentSpaceCastModel M.model x v)).symm

lemma field_skew (h : Connection B A) (i : M) (hx : x ∈ B.patch i)
    (v : Fin 2 → Tangent M x) : (field B A i x v)ᴴ = -field B A i x v := by
  have d (u w : Tangent M x) :
      (dir (extend x u) (ev (A i) (extend x w)) x)ᴴ =
      -dir (extend x u) (ev (A i) (extend x w)) x := by
    apply skew_diff (evS (B.opened i) (h.1 i).1 hx (extVF w))
    filter_upwards [(B.opened i).mem_nhds hx] with y hy
    exact (h.1 i).2 y hy _
  have e (u) : (part (A i) x u)ᴴ = -part (A i) x u := (h.1 i).2 x hx _
  rw [field_formula h i x hx, ext_one, wedge_one]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, d, Matrix.conjTranspose_mul,
    e, neg_mul, mul_neg, neg_neg]
  abel

lemma nabla_skew (g : RiemannianMetric M) (h : Connection B A) (i : M)
    (hx : x ∈ B.patch i) (u v w : Tangent M x) :
    (nablaTwo g (A i) (field B A i) x u v w)ᴴ =
    -nablaTwo g (A i) (field B A i) x u v w := by
  let f := pair (field B A i) (extend x v) (extend x w)
  have hs : ∀ᶠ y in 𝓝 x, (f y)ᴴ = -f y := by
    filter_upwards [(B.opened i).mem_nhds hx] with y hy
    exact field_skew h i hy _
  have d := skew_diff (pair_smooth (B.opened i) (field_curv h i).1 hx v w) hs u
  have e : (part (A i) x u)ᴴ = -part (A i) x u := (h.1 i).2 x hx _
  unfold f at hs
  simp only [nablaTwo, covMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, d,
    Matrix.conjTranspose_mul, e, hs.self_of_nhds, field_skew h i hx, neg_mul, mul_neg, neg_neg]
  abel

lemma adjoint_skew (g : RiemannianMetric M) (h : Connection B A) (i : M)
    (hx : x ∈ B.patch i) (w : Tangent M x) :
    (adjoint B g A i x w)ᴴ = -adjoint B g A i x w := by
  simp only [adjoint, adjoint_eq, Matrix.conjTranspose_neg, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, star_trivial, nabla_skew g h i hx, smul_neg,
    Finset.sum_neg_distrib, neg_neg]
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry C601
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {B : AtlasData M r} {A a : Fields M r 1}
variable (g : RiemannianMetric M) {x : M}

lemma christoffel_symm (u v : Tangent M x) :
    leviCivita g (extend x u) x v = leviCivita g (extend x v) x u := by
  unfold leviCivita
  congr 1
  funext w
  have e (a b : Tangent M x) : Geometry.bracket (extend x a) (extend x b) x = 0 :=
    (extBracket a b).self_of_nhds
  have s (a b : Tangent M x) :
      (fun y => g.g y (extend x a y) (extend x b y)) =
      (fun y => g.g y (extend x b y) (extend x a y)) := funext fun y => g.symm y _ _
  simp only [koszul, ext_self, e, map_zero, add_zero, sub_zero]
  rw [s w v, s w u, s v u, add_comm]

def nablaOne (b c : Form M r 1) (x : M) (v w : Tangent M x) :=
  covMatrix b (ev c (extend x w)) x v - part c x (leviCivita g (extend x w) x v)

lemma alternate_one (b c : Form M r 1) (v w : Tangent M x) :
    dA b c x ![v,w] = nablaOne g b c x v w - nablaOne g b c x w v := by
  have hd : dA b c x ![v,w] =
      exteriorD c x ![v,w] + (wedge b c x ![v,w] + wedge c b x ![v,w]) := by
    unfold dA gradedBracket
    simp
  rw [hd, ext_one, wedge_one, wedge_one]
  simp only [nablaOne, covMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, dir, ext_self,
    christoffel_symm g w v]
  unfold ev
  simp only [ext_self]
  abel

lemma double_sum {n : ℕ} (f : (Fin 2 → Fin n) → ℝ) :
    (∑ I, f I) = ∑ i, ∑ j, f ![i,j] := by
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma contract_alt {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (f c : Fin n → Fin n → Mat r) (hf : ∀ i j, f j i = -f i j) :
    (Nat.factorial 2 : ℝ)⁻¹ *
      (∑ i, ∑ k, ∑ j, ∑ l, D i j * D k l * tracePair (f i k) (c j l - c l j)) =
       ∑ i, ∑ j, ∑ k, ∑ l, D i j * D k l * tracePair (f i k) (c j l) := by
  have e (p q s : Mat r) :
      tracePair p (q-s) = tracePair p q - tracePair p s := by
    simp [tracePair,mul_add,sub_eq_add_neg]
    exact add_comm _ _
  let T := fun i k j l => D i j * D k l * tracePair (f i k) (c j l)
  have s (i k j l) : D i j * D k l * tracePair (f i k) (c l j) = -T k i l j := by
    unfold T
    rw [hf i k,mul_comm (D k l)]
    simp [tracePair]
  have t : (∑ i, ∑ k, ∑ j, ∑ l, T k i l j) = ∑ i, ∑ k, ∑ j, ∑ l, T i k j l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [e, mul_sub, s, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [t, ← mul_sub]
  change (Nat.factorial 2 : ℝ)⁻¹ * ((∑ i, ∑ k, ∑ j, ∑ l, T i k j l) -
    -(∑ i, ∑ k, ∑ j, ∑ l, T i k j l)) = _
  rw [show Nat.factorial 2 = 2 by decide]
  have q (z : ℝ) : (↑(2 : ℕ) : ℝ)⁻¹ * (z - -z) = z := by push_cast; ring
  rw [q]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma first_formula (B : AtlasData M r) (A a : Fields M r 1) (x : M) :
    let b := basis x
    let D := (gram g x b)⁻¹
    firstDensity g B A a x = ∑ i, ∑ j, ∑ k, ∑ l, D i j * D k l *
      tracePair (field B A x x ![b i,b k]) (nablaOne g (A x) (a x) x (b j) (b l)) := by
  intro b D
  have he (i k : Fin M.dim) :
      (fun p => b (![i,k] p)) = ![b i,b k] := by funext p; fin_cases p <;> rfl
  unfold firstDensity contract
  dsimp only
  simp only [double_sum, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    base, linear, show basis x = b from rfl, he, alternate_one g]
  exact contract_alt D (fun i k => field B A x x ![b i,b k])
    (fun j l => nablaOne g (A x) (a x) x (b j) (b l)) (fun i k => flip2 _ _ _)
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {B : AtlasData M r} {A a J : Fields M r 1}
variable (g : RiemannianMetric M)

lemma four_swap {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ k, ∑ l, ∑ i, ∑ j, f i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  conv_lhs =>
    arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma adjoint_formula (rep : ∀ i x, x ∈ B.patch i → ∀ w, part (J i) x w = adjoint B g A i x w)
    (a : Fields M r 1) (x : M) :
    let b := basis x
    let D := (gram g x b)⁻¹
    formPair g tracePair (J x) (a x) x = -(∑ i, ∑ j, ∑ k, ∑ l, D i j * D k l *
      tracePair (nablaTwo g (A x) (field B A x) x (b j) (b i) (b k)) (part (a x) x (b l))) := by
  intro b D
  have ht : (gram g x b)ᵀ = gram g x b := by ext i j; exact g.symm x _ _
  have hs (i j) : D i j = D j i := by
    change _ = ((gram g x b)⁻¹)ᵀ i j
    rw [Matrix.transpose_nonsing_inv, ht]
  let E := (Equiv.funUnique (Fin 1) (Fin M.dim)).symm
  unfold formPair
  dsimp only
  rw [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, ← E.sum_comp, ← four_swap,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← E.sum_comp, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [Fin.prod_univ_one]
  change D k l * tracePair (part (J x) x (b k)) (part (a x) x (b l)) = _
  rw [rep x x (B.covers x), adjoint, adjoint_eq, Finset.sum_comm]
  simp only [tracePair, neg_mul, Finset.sum_mul, smul_mul_assoc, Matrix.trace_neg,
    Matrix.trace_sum, Matrix.trace_smul, Complex.neg_re, Complex.re_sum, Complex.smul_re,
    smul_eq_mul, neg_neg, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change D k l * (D j i * _) = _
  rw [hs j i]
  ring

def currentTrace (B : AtlasData M r) (A a : Fields M r 1) (x : M) :=
  let b := basis x
  let D := (gram g x b)⁻¹
  ∑ i, ∑ j, ∑ k, ∑ l, D i j * D k l *
    (tracePair (field B A x x ![b i,b k]) (nablaOne g (A x) (a x) x (b j) (b l)) +
     tracePair (nablaTwo g (A x) (field B A x) x (b j) (b i) (b k)) (part (a x) x (b l)))

lemma current_split (rep : ∀ i x, x ∈ B.patch i → ∀ w, part (J i) x w = adjoint B g A i x w)
    (a : Fields M r 1) (x : M) :
    currentTrace g B A a x =
      firstDensity g B A a x - formPair g tracePair (J x) (a x) x := by
  rw [first_formula, adjoint_formula g rep]
  simp only [currentTrace, mul_add, Finset.sum_add_distrib, sub_neg_eq_add]
end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry

def LocalAdjoint : Prop :=
  ∀ {M : Manifold} {r : ℕ}, Closed M → ∀ (B : AtlasData M r) (g : RiemannianMetric M)
    (A : Fields M r 1), Connection B A → ∀ i,
    ∃ b : Form M r 1, SmoothOnForm (B.patch i) b ∧
      ∀ x ∈ B.patch i, ∀ w, part b x w = adjoint B g A i x w

def DivergenceFormula : Prop :=
  ∀ {M : Manifold} {r : ℕ}, Closed M → ∀ (B : AtlasData M r) (g : RiemannianMetric M)
    (A : Fields M r 1), Connection B A →
    ∀ (G : P202.MetricData.RiemannianMetric M.presentation), Integration.SameMetric g G →
    ∀ (C : P202.ConnectionData.Connection (P202.ConnectionData.tangentBundle M.presentation)),
      P202.LeviCivitaData.IsLeviCivita G C →
    ∀ a, Variation B a → ∃ X : P202.ConnectionData.Field M.presentation, ∀ x,
      P202.ScalarData.divergence C X x = currentTrace g B A a x

theorem firstVariation_of_local (loc : LocalAdjoint) (div : DivergenceFormula) :
    Specs.IndexGeometry.GEO12.firstVariation := by
  apply firstVariation_of_parts
  intro M r hm B g P A h
  choose J sm rep using loc hm B g A h
  have hj : Variation B J := by
    constructor
    · intro i
      refine ⟨sm i, ?_⟩
      intro x hx v
      rw [C601.alt1, rep i x hx, adjoint_skew g h i hx]
    · intro i j x hx v
      rw [C601.alt1, C601.alt1 (J i), rep j x hx.2, rep i x hx.1, adjoint_change g h i j hx]
  apply integrate_current g P hm h hj rep
  intro G hg C hc a ha
  obtain ⟨X,hX⟩ := div hm B g A h G hg C hc a ha
  exact ⟨X,fun x => (hX x).trans (current_split g rep a x)⟩

end IndexGeometry.GEO12.YM

namespace IndexGeometry.GEO12.YM
open Gauge Geometry Atlas P202.ConnectionData
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} (B : AtlasData M r) (g : RiemannianMetric M)
  (A a : Fields M r 1)

/-- The current has metric dual v ↦ ⟨ι_v F,a⟩. -/
def fluxCovector (x : M) (v : Tangent M x) : ℝ :=
  let b := basis x
  let D := (gram g x b)⁻¹
  ∑ k, ∑ l, D k l * tracePair (field B A x x ![v,b k]) (part (a x) x (b l))

def flux (x : M) := tangentEquiv M x (sharp g x (fluxCovector B g A a x))

def fluxDerivative (x : M) (u v : Tangent M x) : ℝ :=
  let b := basis x
  let D := (gram g x b)⁻¹
  ∑ k, ∑ l, D k l *
    (tracePair (field B A x x ![v,b k]) (nablaOne g (A x) (a x) x u (b l)) +
     tracePair (nablaTwo g (A x) (field B A x) x u v (b k)) (part (a x) x (b l)))

lemma flux_trace_basis (G : P202.MetricData.RiemannianMetric M.presentation)
    (hg : Integration.SameMetric g G)
    (C : P202.ConnectionData.Connection (tangentBundle M.presentation))
    (X : Field M.presentation)
    (der : ∀ (x : M) (j i : Fin M.dim),
      P202.MetricData.pairing G x (pointDerivative C X.val x (tangentEquiv M x (basis x j)))
        (tangentEquiv M x (basis x i)) = fluxDerivative B g A a x (basis x j) (basis x i))
    (x : M) : P202.ScalarData.divergence C X x = currentTrace g B A a x := by
  let b := basis x
  let E := tangentEquiv M x
  let D := (gram g x b)⁻¹
  let L := pointDerivative C X.val x
  have ee (j : Fin M.dim) :
      b.repr (E.symm (L (E (b j)))) j =
        ∑ i, D i j * fluxDerivative B g A a x (b j) (b i) := by
    rw [← dual_eq g]
    simp only [dual, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    have ht : (gram g x b)ᵀ = gram g x b := by ext k l; exact g.symm x _ _
    have hs : D j i = D i j := by
      change _ = ((gram g x b)⁻¹)ᵀ j i
      rw [Matrix.transpose_nonsing_inv,ht]
    change D j i * _ = _
    rw [hs,g.symm,← hg,← der x j i]
    simp only [b, E, L, LinearEquiv.apply_symm_apply]
  unfold P202.ScalarData.divergence
  rw [LinearMap.trace_eq_matrix_trace ℝ (b.map E)]
  have es : currentTrace g B A a x = ∑ j, ∑ i, D i j * fluxDerivative B g A a x (b j) (b i) := by
    unfold currentTrace fluxDerivative
    rw [Finset.sum_comm]
    simp only [D,b,Finset.mul_sum,mul_assoc]
  rw [es]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← ee]
  simp only [Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply]
  rfl

lemma flux_trace (G : P202.MetricData.RiemannianMetric M.presentation)
    (hg : Integration.SameMetric g G)
    (C : P202.ConnectionData.Connection (tangentBundle M.presentation))
    (X : Field M.presentation)
    (der : ∀ (x : M) (u v : Tangent M x),
      P202.MetricData.pairing G x (pointDerivative C X.val x (tangentEquiv M x u))
        (tangentEquiv M x v) = fluxDerivative B g A a x u v)
    (x : M) : P202.ScalarData.divergence C X x = currentTrace g B A a x := by
  exact flux_trace_basis B g A a G hg C X (fun y j i => der y (basis y j) (basis y i)) x

end IndexGeometry.GEO12.YM

/-! ## Smooth local vector fields and the Koszul formula -/
section
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Filter Set Manifold VectorField
namespace IndexGeometry.GEO12.YM.Local
open Gauge Geometry C601 SmoothManifolds
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {X Y Z W : TangentField M}
  {f h : M → ℝ} {U : Set M}
abbrev Rg (x : M) (f : M → ℝ) := ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ f x
def V (x : M) (X : TangentField M) := ∀ᶠ y in 𝓝 x, VF y X

lemma V.df (h : V x X) : DF x X := h.self_of_nhds.mdifferentiableAt (by simp)
lemma V.near (h : V x X) : ∀ᶠ y in 𝓝 x, V y X := eventually_eventually_nhds.mpr h
lemma V.add (h : V x X) (k : V x Y) : V x (X+Y) := by
  filter_upwards [h,k] with y a b
  exact a.add_section b
lemma V.br (h : V x X) (k : V x Y) : V x (Geometry.bracket X Y) := by
  filter_upwards [h,k] with y a b
  exact brVF a b
lemma V.mul (h : V x X) (k : ∀ᶠ y in 𝓝 x, Rg y f) : V x (f • X) := by
  filter_upwards [h,k] with y a b
  exact b.smul_section a
lemma V.sum {ι : Type} {s : Finset ι} {E : ι → TangentField M}
    (h : ∀ i ∈ s, V x (E i)) : V x (∑ i ∈ s, E i) := by
  filter_upwards [eventually_all_finset s |>.mpr h] with y hy
  unfold VF
  simp only [Finset.sum_apply]
  exact ContMDiffAt.sum_section (t := E) hy

def met (g : RiemannianMetric M) (X Y : TangentField M) (x : M) := g.g x (X x) (Y x)
variable (g : RiemannianMetric M)
lemma metS (a : V x X) (b : V x Y) : Rg x (met g X Y) := by
  obtain ⟨s,hs,o,m⟩ := mem_nhds_iff.mp (inter_mem a b)
  exact (g.smooth s o X Y (fun _ t => (hs t).1.contMDiffWithinAt)
    (fun _ t => (hs t).2.contMDiffWithinAt)).contMDiffAt (o.mem_nhds m)

lemma detS {n : ℕ} {D : M → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, Rg x (fun y => D y i j)) : Rg x (fun y => (D y).det) := by
  simp_rw [Matrix.det_apply']
  apply ContMDiffAt.sum
  intro σ _
  apply ContMDiffAt.mul contMDiffAt_const
  apply ContMDiffAt.prod
  exact fun i _ => h _ _

abbrev Fr (M : Manifold) := ∀ x : M, Frame M x
def Good (x : M) (e : Fr M) := ∀ i, V x (fun y => e y i)
variable {e : Fr M}
lemma Good.near (he : Good x e) : ∀ᶠ y in 𝓝 x, Good y e :=
  eventually_all.mpr fun i => (he i).near

lemma gramS (he : Good x e) (i j : Fin M.dim) :
    Rg x (fun y => (gram g y (e y))⁻¹ i j) := by
  let D := fun y => gram g y (e y)
  have hp : (D x).PosDef := MetricVolumeResults.bilinear_gram_posDef (g.g x)
    (g.symm x) (g.positive x) (e x)
  have hd (a b) : Rg x (fun y => D y a b) := metS g (he a) (he b)
  have inv : Rg x (fun y => (D y).det⁻¹) := by
    apply ContDiffAt.comp_contMDiffAt (f := fun y => (D y).det) (contDiffAt_inv ℝ (n := ∞) hp.det_pos.ne')
    exact detS hd
  change Rg x (fun y => (D y)⁻¹ i j)
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, Matrix.adjugate_apply]
  apply ContMDiffAt.mul inv
  apply detS
  intro a b
  by_cases h : a = j
  · subst a
    simp
    exact contMDiffAt_const
  · simp [h]
    exact hd a b

lemma dualV (he : Good x e) (i : Fin M.dim) : V x (fun y => dual g (e y) i) := by
  filter_upwards [he.near] with y hy
  exact ContMDiffAt.sum_section (t := fun j z => (gram g z (e z))⁻¹ i j • e z j)
    fun j _ => (gramS g hy i j).smul_section (hy j).self_of_nhds

include g in
lemma coordS (he : Good x e) (h : V x X) (i : Fin M.dim) :
    Rg x (fun y => (e y).repr (X y) i) := by
  simp_rw [← dual_eq g]
  exact metS g (dualV g he i) h

open Support.Integration in
open private cb cbSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration in
lemma frame_exists (x : M) : ∃ e, Good x e := by
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hc := M.compatible (chart_mem_atlas _ x)
  refine ⟨cb K (Atlas.chart M x) hc, fun i => ?_⟩
  have o := (Atlas.chart M x).open_source
  filter_upwards [o.mem_nhds (mem_chart_source _ x)] with y hy
  exact (cbSmooth K _ hc i).contMDiffAt (o.mem_nhds hy)

variable {H : Type} [AddCommGroup H] [Module ℝ H] {T : TangentField M → H}
structure Lin (x : M) (T : TangentField M → H) : Prop where
  add : ∀ {X Y}, V x X → V x Y → T (X+Y) = T X + T Y
  mul : ∀ {f : M → ℝ} {X}, (∀ᶠ y in 𝓝 x, Rg y f) → V x X → T (f • X) = f x • T X

lemma Lin.sum (t : Lin x T) {ι : Type} {s : Finset ι} {E : ι → TangentField M}
    (h : ∀ i ∈ s, V x (E i)) : T (∑ i ∈ s, E i) = ∑ i ∈ s, T (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : V x (0 : TangentField M) :=
      Filter.Eventually.of_forall fun y => Bundle.contMDiffAt_zeroSection ℝ (TangentSpace M.model : M → Type)
    have a := t.add hz hz
    simpa using a.symm
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, t.add (h _ (Finset.mem_insert_self _ _))
      (V.sum hs),ih hs]

def atVec (x : M) (T : TangentField M → H) (v : Tangent M x) := T (extend x v)

include g in
lemma Lin.eval (t : Lin x T) (a : V x X) : atVec x T (X x) = T X := by
  obtain ⟨e,he⟩ := frame_exists x
  have expand (Y : TangentField M) (k : V x Y) :
      T Y = ∑ i, (e x).repr (Y x) i • T (fun y => e y i) := by
    let c := fun i y => (e y).repr (Y y) i
    have hc (i) : ∀ᶠ y in 𝓝 x, Rg y (c i) := by
      filter_upwards [he.near,k.near] with y h j
      exact coordS g h j i
    have hy : Y = ∑ i, c i • (fun y => e y i) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply', c, Module.Basis.sum_repr]
    conv_lhs => rw [hy, t.sum (fun i _ => (he i).mul (hc i))]
    exact Finset.sum_congr rfl fun i _ => t.mul (hc i) (he i)
  unfold atVec
  rw [expand _ (extVF _), ext_self, ← expand _ a]

def linMap (g : RiemannianMetric M) (x : M) (T : TangentField M → H) (t : Lin x T) :
    Tangent M x →ₗ[ℝ] H where
  toFun := atVec x T
  map_add' := by
    intro v w
    have hv : V x (extend x v) := extVF _
    have hw : V x (extend x w) := extVF _
    have h := t.eval g (hv.add hw)
    rw [Pi.add_apply, ext_self, ext_self,t.add hv hw] at h
    exact h
  map_smul' := by
    intro r v
    have hv : V x (extend x v) := extVF _
    have hr : ∀ᶠ y in 𝓝 x, Rg y (fun _ => r) := .of_forall fun _ => contMDiffAt_const
    have h := t.eval g (hv.mul hr)
    rw [Pi.smul_apply', ext_self,t.mul hr hv] at h
    exact h

def dd (X : TangentField M) (f : M → ℝ) (x : M) : ℝ := mvfderiv M.model f x (X x)

lemma ddS (a : V x X) (b : Rg x f) : Rg x (dd X f) := by
  have t := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)).contMDiffAt.comp x
    ((b.contMDiffAt_tangentMap (X := (⟨x,X x⟩ : TangentBundle M.model M))
      (m := ∞) (by simp)).comp x a.self_of_nhds)
  exact t

lemma dd_add (a : Rg x f) (b : Rg x h) :
    dd X (f+h) x = dd X f x + dd X h x :=
  DFunLike.congr_fun (mvfderiv_add (a.mdifferentiableAt (by simp)) (b.mdifferentiableAt (by simp))) _
lemma dd_mul (a : Rg x f) (b : Rg x h) :
    dd X (f*h) x = f x * dd X h x + h x * dd X f x :=
  DFunLike.congr_fun (mvfderiv_mul (a.mdifferentiableAt (by simp)) (b.mdifferentiableAt (by simp))) _
lemma dd_vadd : dd (X+Y) f x = dd X f x + dd Y f x :=
  map_add (mvfderiv M.model f x) _ _
lemma dd_vmul : dd (h • X) f x = h x * dd X f x :=
  map_smul (mvfderiv M.model f x) _ _
lemma met_symm (X Y : TangentField M) : met g X Y = met g Y X := funext fun _ => g.symm _ _ _
lemma met_add : met g (X+Y) Z = met g X Z + met g Y Z := by funext y; simp [met]
lemma met_mul : met g (f • X) Z = f * met g X Z := by funext y; simp [met]

def K (X Y Z : TangentField M) (x : M) :=
  (dd X (met g Y Z) x + dd Y (met g X Z) x - dd Z (met g X Y) x -
   met g X (Geometry.bracket Y Z) x + met g Y (Geometry.bracket Z X) x +
   met g Z (Geometry.bracket X Y) x) / 2

lemma K_metric (X Y Z : TangentField M) (x : M) :
    K g X Y Z x + K g X Z Y x = dd X (met g Y Z) x := by
  unfold K
  rw [met_symm g Z Y]
  simp only [met, Geometry.bracket, mlieBracket_swap_apply (V := Z) (W := Y),
    mlieBracket_swap_apply (V := Z) (W := X), mlieBracket_swap_apply (V := Y) (W := X), map_neg]
  ring

lemma K_first (b : V x Y) (c : V x Z) :
    Lin x (fun X => K g X Y Z x) where
  add := by
    intro X W a d
    simp only [K, met_add, dd_vadd, dd_add (metS g a c) (metS g d c),
      dd_add (metS g a b) (metS g d b)]
    simp only [met, Geometry.bracket, mlieBracket_add_right a.df d.df,
      mlieBracket_add_left a.df d.df, map_add, Pi.add_apply]
    ring
  mul := by
    intro f X h a
    have u := h.self_of_nhds
    simp only [K,met_mul,dd_vmul,dd_mul u (metS g a c), dd_mul u (metS g a b),Pi.mul_apply]
    have v := u.mdifferentiableAt (by simp)
    simp only [met, Geometry.bracket, mlieBracket_smul_right v a.df,
      mlieBracket_smul_left v a.df, map_add, map_smul, smul_eq_mul, dd]
    rw [g.symm x (Y x) (X x), g.symm x (Z x) (X x)]
    ring

lemma K_last (a : V x X) (b : V x Y) :
    Lin x (fun Z => K g X Y Z x) where
  add := by
    intro Z W c d
    unfold K
    rw [met_symm g Y (Z+W),met_symm g X (Z+W),met_add,met_add,
      dd_add (metS g c b) (metS g d b),dd_add (metS g c a) (metS g d a),
      met_symm g Y Z,met_symm g X Z,met_symm g Y W,met_symm g X W]
    simp only [dd_vadd,met, Geometry.bracket, mlieBracket_add_right c.df d.df,
      mlieBracket_add_left c.df d.df, map_add, Pi.add_apply, LinearMap.add_apply]
    ring
  mul := by
    intro f Z h c
    have u := h.self_of_nhds
    unfold K
    rw [met_symm g Y (f • Z),met_symm g X (f • Z),met_mul,met_mul,
      dd_mul u (metS g c b),dd_mul u (metS g c a),met_symm g Y Z,met_symm g X Z]
    have v := u.mdifferentiableAt (by simp)
    simp only [met, Geometry.bracket, mlieBracket_smul_right v c.df,
      mlieBracket_smul_left v c.df, map_add, map_smul, smul_eq_mul, dd,
      Pi.smul_apply', LinearMap.smul_apply]
    rw [g.symm x (Y x) (Z x), g.symm x (X x) (Z x)]
    ring

lemma nondeg {u v : Tangent M x} (h : ∀ w, g.g x u w = g.g x v w) : u = v := by
  by_contra hn
  exact (g.positive x (u-v) (sub_ne_zero.mpr hn)).ne' (by
    rw [map_sub (g.g x), LinearMap.sub_apply, h, sub_self])

lemma raise_eq (b : Frame M x) (l : Cotangent M x) (v : Tangent M x) :
    g.g x (∑ i, l (b i) • dual g b i) v = l v := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, dual_eq]
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

lemma inv_sym (b : Frame M x) (i j : Fin M.dim) :
    (gram g x b)⁻¹ i j = (gram g x b)⁻¹ j i := by
  have ht : (gram g x b)ᵀ = gram g x b := by ext k l; exact g.symm x _ _
  change _ = ((gram g x b)⁻¹)ᵀ i j
  rw [Matrix.transpose_nonsing_inv,ht]

lemma sharp_frame (b : Frame M x) (l : Cotangent M x) :
    sharp g x l = ∑ i, l (b i) • dual g b i := by
  have e : sharp g x l = ∑ i, l (basis x i) • dual g (basis x) i := by
    unfold sharp dual
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inv_sym g _ j i,mul_comm,smul_smul]
  rw [e]
  exact nondeg g fun w => (raise_eq g _ l w).trans (raise_eq g _ l w).symm

lemma sharp_eq (l : Cotangent M x) (v : Tangent M x) : g.g x (sharp g x l) v = l v := by
  rw [sharp_frame g (basis x),raise_eq]

def cov (X Y : TangentField M) : TangentField M := fun x =>
  sharp g x (fun v => K g X Y (extend x v) x)

lemma covK (a : V x X) (b : V x Y) (c : V x Z) :
    met g (cov g X Y) Z x = K g X Y Z x := by
  let t := K_last g a b
  change g.g x (sharp g x (linMap g x _ t)) (Z x) = _
  rw [sharp_eq]
  exact t.eval g c

lemma covExt (u v : Tangent M x) :
    cov g (extend x u) (extend x v) x = leviCivita g (extend x v) x u := by
  unfold cov leviCivita
  congr 1
  funext w
  unfold K koszul
  rw [met_symm g (extend x u) (extend x w)]
  simp only [met,dd,ext_self]
  rfl

lemma KS (a : V x X) (b : V x Y) (c : V x Z) : Rg x (K g X Y Z) := by
  apply ContMDiffAt.div_const
  exact (((((ddS a (metS g b c)).add (ddS b (metS g a c))).sub
    (ddS c (metS g a b))).sub (metS g a (b.br c))).add
    (metS g b (c.br a))).add (metS g c (a.br b))

lemma covV (a : V x X) (b : V x Y) : V x (cov g X Y) := by
  obtain ⟨e,he⟩ := frame_exists x
  let E := fun i y => e y i
  let W := fun i y => K g X Y (E i) y • dual g (e y) i
  have hw : V x (∑ i, W i) := V.sum fun i _ =>
    (dualV g he i).mul (by
      filter_upwards [a.near,b.near,he.near] with y hy ky ey
      exact KS g hy ky (ey i))
  have eq : ∀ᶠ y in 𝓝 x, (∑ i, W i) y = cov g X Y y := by
    filter_upwards [a.near,b.near,he.near] with y hy ky ey
    let t := K_last g hy ky
    change _ = sharp g y (linMap g y _ t)
    rw [sharp_frame g (e y),Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • dual g (e y) i) (t.eval g (ey i)).symm
  filter_upwards [hw,eventually_eventually_nhds.mpr eq] with y hy ey
  apply hy.congr_of_eventuallyEq
  filter_upwards [ey] with z ez
  simp only [ez]

lemma cov_add₁ (a : V x X) (b : V x Y) (c : V x Z) :
    cov g (X+Y) Z x = cov g X Z x + cov g Y Z x := by
  apply nondeg g
  intro w
  rw [map_add (g.g x),LinearMap.add_apply]
  have e := (K_first g c (show V x (extend x w) from extVF _)).add a b
  rw [← covK g (a.add b) c (extVF w),← covK g a c (extVF w),← covK g b c (extVF w)] at e
  simpa only [met,ext_self] using e

lemma cov_mul₁ (a : V x X) (b : V x Y) (h : ∀ᶠ y in 𝓝 x, Rg y f) :
    cov g (f • X) Y x = f x • cov g X Y x := by
  apply nondeg g
  intro w
  rw [map_smul,LinearMap.smul_apply]
  have e := (K_first g b (show V x (extend x w) from extVF _)).mul h a
  rw [← covK g (a.mul h) b (extVF w),← covK g a b (extVF w)] at e
  simpa only [met,ext_self] using e

end IndexGeometry.GEO12.YM.Local

end

/-! ## Tensoriality and smoothness of the curvature adjoint -/
section
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Filter Set Manifold VectorField
namespace IndexGeometry.GEO12.YM.Local
open Gauge Geometry C601 SmoothManifolds
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {X Y Z W : TangentField M}
  {f h : M → ℝ} {U : Set M}
variable (g : RiemannianMetric M)
lemma cov_add₂ (a : V x X) (b : V x Y) (c : V x Z) :
    cov g X (Y+Z) x = cov g X Y x + cov g X Z x := by
  apply nondeg g
  intro w
  rw [map_add (g.g x),LinearMap.add_apply]
  let W := extend x w
  have d : V x W := extVF w
  have e : K g X (Y+Z) W x = K g X Y W x + K g X Z W x := by
    have k := K_metric g X (Y+Z) W x
    rw [(K_last g a d).add b c, met_add, dd_add (metS g b d) (metS g c d)] at k
    linarith [K_metric g X Y W x, K_metric g X Z W x]
  rw [← covK g a (b.add c) d,← covK g a b d,← covK g a c d] at e
  simpa only [met,W,ext_self] using e

lemma cov_mul₂ (a : V x X) (b : V x Y) (h : ∀ᶠ y in 𝓝 x, Rg y f) :
    cov g X (f • Y) x = f x • cov g X Y x + dd X f x • Y x := by
  apply nondeg g
  intro w
  rw [map_add (g.g x), LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
  let W := extend x w
  have d : V x W := extVF w
  have e : K g X (f • Y) W x = f x * K g X Y W x + dd X f x * met g Y W x := by
    have k := K_metric g X (f • Y) W x
    rw [(K_last g a d).mul h b, met_mul, dd_mul h.self_of_nhds (metS g b d),smul_eq_mul] at k
    linarith [congrArg (f x * ·) (K_metric g X Y W x)]
  rw [← covK g a (b.mul h) d,← covK g a b d] at e
  simpa only [met,W,ext_self,smul_eq_mul] using e

variable (F : Form M r 2) (A : Form M r 1)
def slot (x : M) (u : Tangent M x) : Tangent M x →ₗ[ℝ] Mat r :=
  (F x).toMultilinearMap.toLinearMap ![u,0] 1

lemma slot_eq (u v : Tangent M x) : slot F x u v = F x ![u,v] := by
  change F x (Function.update ![u,0] 1 v) = _
  congr 1
  funext i
  fin_cases i <;> simp

lemma pairS (o : IsOpen U) (p : SmoothOnForm U F) (hx : x ∈ U)
    (a : V x X) (b : V x Y) : S x (pair F X Y) := by
  obtain ⟨s,hs,op,m⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds hx) (inter_mem a b))
  have hh := p s op (fun _ hy => (hs hy).1) ![X,Y] (by
    intro i y hy
    fin_cases i
    · exact (hs hy).2.1.contMDiffWithinAt
    · exact (hs hy).2.2.contMDiffWithinAt)
  have e (y : M) : (fun i => (![X,Y] i) y) = ![X y,Y y] := by funext i; fin_cases i <;> rfl
  simp_rw [e] at hh
  exact fun i j => (hh i j).contMDiffAt (op.mem_nhds m)

def N (X Y Z : TangentField M) (x : M) :=
  dir X (pair F Y Z) x + ev A X x * pair F Y Z x - pair F Y Z x * ev A X x -
    pair F (cov g X Y) Z x - pair F Y (cov g X Z) x

lemma N_ext (u v w : Tangent M x) :
    N g F A (extend x u) (extend x v) (extend x w) x = nablaTwo g A F x u v w := by
  simp only [N,nablaTwo,covMatrix,dir,ev,pair,covExt,ext_self]

lemma pair_flip (X Y : TangentField M) : pair F X Y = -pair F Y X :=
  funext fun _ => flip2 F _ _

lemma N_flip (X Y Z : TangentField M) (x : M) :
    N g F A X Y Z x = -N g F A X Z Y x := by
  have de (f : M → Mat r) : dir X (-f) x = -dir X f x := by
    ext i j
    exact DFunLike.congr_fun (mvfderiv_neg (I := M.model) (g := fun y => f y i j) (x := x)) _
  unfold N
  rw [pair_flip F Y Z, pair_flip F (cov g X Y) Z, pair_flip F Y (cov g X Z), de]
  simp only [Pi.neg_apply,neg_mul,mul_neg]
  abel

lemma N_first (b : V x Y) (c : V x Z) : Lin x (fun X => N g F A X Y Z x) where
  add := by
    intro X W a d
    simp only [N,dir_vadd,lev,Pi.add_apply,map_add,add_mul,mul_add]
    unfold pair
    rw [cov_add₁ g a d b,cov_add₁ g a d c,flip2 F (Z x) (_ + _),
      flip2 F (Z x) (cov g X Y x),flip2 F (Z x) (cov g W Y x)]
    simp only [← slot_eq,map_add]
    abel
  mul := by
    intro f X h a
    simp only [N,dir_vsmul,lev,Pi.smul_apply',map_smul,smul_mul_assoc,mul_smul_comm]
    unfold pair
    rw [cov_mul₁ g a b h,cov_mul₁ g a c h,flip2 F (Z x) (_ • _),flip2 F (Z x) (cov g X Y x)]
    simp only [← slot_eq,map_smul,smul_add,smul_sub,smul_neg]

variable (o : IsOpen U) (p : SmoothOnForm U F) (hx : x ∈ U)
include o p hx in
lemma N_last (a : V x X) (b : V x Y) : Lin x (fun Z => N g F A X Y Z x) where
  add := by
    intro Z W c d
    have e : pair F Y (Z+W) = pair F Y Z + pair F Y W := by
      funext y
      simp only [pair,← slot_eq, Pi.add_apply,map_add]
    unfold N
    rw [e,dir_add (pairS F o p hx b c).md (pairS F o p hx b d).md]
    simp only [pair,← slot_eq, Pi.add_apply,cov_add₂ g a c d,map_add,mul_add,add_mul]
    abel
  mul := by
    intro f Z h c
    have e : pair F Y (f • Z) = f • pair F Y Z := by
      funext y
      simp only [pair,← slot_eq, Pi.smul_apply',map_smul]
    unfold N
    rw [e,dir_smul (h.self_of_nhds.mdifferentiableAt (by simp)) (pairS F o p hx b c).md]
    simp only [pair,← slot_eq,Pi.smul_apply',cov_mul₂ g a c h,map_add,map_smul,
      smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,dd]
    abel

include o p hx in
lemma N_mid (a : V x X) (c : V x Z) : Lin x (fun Y => N g F A X Y Z x) where
  add := by
    intro Y W b d
    rw [N_flip,(N_last g F A o p hx a c).add b d,N_flip g F A X Y Z,N_flip g F A X W Z,neg_add]
  mul := by
    intro f Y h b
    rw [N_flip,(N_last g F A o p hx a c).mul h b,N_flip g F A X Y Z,smul_neg]

variable {H : Type} [AddCommGroup H] [Module ℝ H]
lemma contract_change (b e : Frame M x) (T : Tangent M x → Tangent M x → H)
    (s : ∀ v, ∃ l : Tangent M x →ₗ[ℝ] H, ∀ u, T u v = l u)
    (t : ∀ u, ∃ l : Tangent M x →ₗ[ℝ] H, ∀ v, T u v = l v) :
    (∑ i, ∑ j, (gram g x b)⁻¹ i j • T (b i) (b j)) =
    ∑ i, T (e i) (dual g e i) := by
  calc
    _ = ∑ i, T (b i) (dual g b i) := by
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨l,hl⟩ := t (b i)
      simp only [hl,dual,map_sum,map_smul]
    _ = ∑ i, ∑ j, e.repr (b i) j • T (e j) (dual g b i) := by
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨l,hl⟩ := s (dual g b i)
      simp only [hl,← map_smul,← map_sum,Module.Basis.sum_repr]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨l,hl⟩ := t (e i)
      rw [dual_change g b e i]
      simp only [hl,map_sum,map_smul]

lemma germContract {T : TangentField M → TangentField M → H}
    (s : ∀ {Y}, V x Y → Lin x (fun X => T X Y))
    (t : ∀ {X}, V x X → Lin x (fun Y => T X Y))
    (he : Good x e) :
    (∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
      T (extend x (basis x i)) (extend x (basis x j))) =
    ∑ i, T (fun y => e y i) (fun y => dual g (e y) i) := by
  let Q := fun u v : Tangent M x => T (extend x u) (extend x v)
  have a (v) : ∃ l : Tangent M x →ₗ[ℝ] H, ∀ u, Q u v = l u :=
    ⟨linMap g x _ (s (extVF v)),fun _ => rfl⟩
  have b (u) : ∃ l : Tangent M x →ₗ[ℝ] H, ∀ v, Q u v = l v :=
    ⟨linMap g x _ (t (extVF u)),fun _ => rfl⟩
  refine (contract_change g (basis x) (e x) Q a b).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact ((s (show V x (extend x (dual g (e x) i)) from extVF _)).eval g (he i)).trans
    ((t (he i)).eval g (dualV g he i))

include o p hx in
lemma adj_eval (he : Good x e) (c : V x Z) :
    adjointTwo g A F x (Z x) =
    -∑ i, N g F A (fun y => e y i) (fun y => dual g (e y) i) Z x := by
  rw [adjoint_eq]
  apply congrArg Neg.neg
  refine Eq.trans ?_ (germContract g (T := fun X Y => N g F A X Y Z x)
    (fun h => N_first g F A h c) (fun h => N_mid g F A o p hx h c) he)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← N_ext]
  exact congrArg (_ • ·) ((N_last g F A o p hx (extVF (basis x i)) (extVF (basis x j))).eval g c)

include o p hx in
lemma adj_linear : ∃ l : Tangent M x →ₗ[ℝ] Mat r, ∀ w, l w = adjointTwo g A F x w := by
  let L := fun i j => linMap g x _ (N_last g F A o p hx
    (show V x (extend x (basis x i)) from extVF _) (show V x (extend x (basis x j)) from extVF _))
  refine ⟨-(∑ i, ∑ j, (gram g x (basis x))⁻¹ i j • L i j),fun w => ?_⟩
  rw [adjoint_eq]
  simp only [LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,← N_ext]
  rfl

include o p hx in
lemma NS (ha : SmoothOnForm U A) (a : V x X) (b : V x Y) (c : V x Z) :
    S x (N g F A X Y Z) := by
  have t := pairS F o p hx b c
  have w := evS o ha hx a
  exact ((((t.along a.self_of_nhds).plus (w.times t)).minus (t.times w)).minus
    (pairS F o p hx (covV g a b) c)).minus (pairS F o p hx b (covV g a c))

include o p in
lemma adj_form (ha : SmoothOnForm U A) :
    ∃ b : Form M r 1, SmoothOnForm U b ∧
      ∀ x ∈ U, ∀ w, part b x w = adjointTwo g A F x w := by
  classical
  have h (x : M) : ∃ l : Tangent M x →ₗ[ℝ] Mat r, x ∈ U → ∀ w, l w = adjointTwo g A F x w := by
    by_cases m : x ∈ U
    · obtain ⟨l,hl⟩ := adj_linear g F A o p m
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => (m h).elim⟩
  choose l hl using h
  let b : Form M r 1 := fun x => AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1) (l x)
  refine ⟨b,?_,fun x m => hl x m⟩
  intro W ow sub X hX i j x mx
  obtain ⟨e,he⟩ := frame_exists x
  have hx := sub mx
  have hz : V x (X 0) := by
    filter_upwards [ow.mem_nhds mx] with y my
    exact (hX 0).contMDiffAt (ow.mem_nhds my)
  let T := fun k => N g F A (fun y => e y k) (fun y => dual g (e y) k) (X 0)
  have s : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => -(∑ k, T k y i j)) x :=
    (ContMDiffAt.sum (f := fun k y => T k y i j)
      (fun k _ => NS g F A o p hx ha (he k) (dualV g he k) hz i j)).neg
  apply ContMDiffAt.contMDiffWithinAt
  apply s.congr_of_eventuallyEq
  filter_upwards [he.near,hz.near,o.mem_nhds hx] with y hy ky my
  change l y (X 0 y) i j = _
  rw [hl y my, adj_eval g F A o p my hy ky, Matrix.neg_apply, Matrix.sum_apply]

theorem localAdjoint : LocalAdjoint := by
  intro M r hm B g A h i
  exact adj_form g _ _ (B.opened i) (field_curv h i).1 (h.1 i).1

end IndexGeometry.GEO12.YM.Local

end

/-! ## The metric dual of the flux and differentiation of trace pairings -/
section
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Filter Set Manifold VectorField
namespace IndexGeometry.GEO12.YM.Local
open Gauge Geometry C601 SmoothManifolds
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {X Y Z W : TangentField M}
  {f h : M → ℝ} {U : Set M}
open Atlas P202.ConnectionData
variable {B : YM.AtlasData M r} {A a : Fields M r 1} (g : RiemannianMetric M)

def tr (r : ℕ) : Mat r →ₗ[ℝ] Mat r →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ tracePair
    (by intros; simp [tracePair,add_mul]; exact add_comm _ _)
    (by intros; simp [tracePair])
    (by intros; simp [tracePair,mul_add]; exact add_comm _ _)
    (by intros; simp [tracePair])

lemma trS {f h : M → Mat r} (a : S x f) (b : S x h) :
    Rg x (fun y => tracePair (f y) (h y)) := by
  have d : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => (f y * h y).trace) x :=
    ContMDiffAt.sum (f := fun i y => (f*h) y i i) fun i _ => (a.times b) i i
  have e := Complex.reCLM.contDiff.contDiffAt.comp_contMDiffAt d
  exact e.neg

def fc (B : YM.AtlasData M r) (A a : Fields M r 1) (x : M) : Cotangent M x :=
  let b := basis x
  let D := (gram g x b)⁻¹
  ∑ i, ∑ j, -D i j •
    (((tr r).flip (part (a x) x (b j))).comp (slot (field B A x) x (b i)))

lemma fc_eq (v : Tangent M x) : fc g B A a x v = fluxCovector B g A a x v := by
  simp only [fc,fluxCovector,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.flip_apply,slot_eq,smul_eq_mul,neg_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [flip2 (field B A x) (basis x i) v]
  change _ = _ * tr r (-_) _
  rw [map_neg,LinearMap.neg_apply,mul_neg]

lemma fc_frame (h : YM.Connection B A) (k : Variation B a)
    (i : M) (hi : x ∈ B.patch i) (v : Tangent M x) (b : Frame M x) :
    fc g B A a x v = ∑ j, tracePair (field B A i x ![v,b j]) (part (a i) x (dual g b j)) := by
  rw [fc_eq]
  let T := fun u w : Tangent M x => tracePair (field B A x x ![v,u]) (part (a x) x w)
  have s (w) : ∃ l : Tangent M x →ₗ[ℝ] ℝ, ∀ u, T u w = l u :=
    ⟨((tr r).flip (part (a x) x w)).comp (slot (field B A x) x v),fun u => by
      rw [LinearMap.comp_apply,slot_eq]; rfl⟩
  have t (u) : ∃ l : Tangent M x →ₗ[ℝ] ℝ, ∀ w, T u w = l w :=
    ⟨(tr r (field B A x x ![v,u])).comp (L (a x) x),fun _ => rfl⟩
  refine (contract_change g (basis x) b T s t).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  have m : x ∈ B.patch i ∩ B.patch x := ⟨hi,B.covers x⟩
  unfold T part
  rw [overlap h i x x m,k.2 i x x m,conjugation _ _ _ ((B.change i x).2 x m)]

lemma fcS (h : YM.Connection B A) (k : Variation B a) (u : V x X) :
    Rg x (fun y => fc g B A a y (X y)) := by
  obtain ⟨e,he⟩ := frame_exists x
  let W := fun j y => e y j
  let D := fun j y => dual g (e y) j
  let T := fun j y => tracePair (pair (field B A x) X (W j) y) (ev (a x) (D j) y)
  have op := B.opened x
  have m := B.covers x
  have s : Rg x (fun y => ∑ j, T j y) :=
    ContMDiffAt.sum (f := T) fun j _ =>
      trS (pairS _ op (field_curv h x).1 m u (he j)) (evS op (k.1 x).1 m (dualV g he j))
  apply s.congr_of_eventuallyEq
  filter_upwards [op.mem_nhds m] with y hy
  exact fc_frame g h k x hy (X y) (e y)

def raised (B : YM.AtlasData M r) (A a : Fields M r 1) : TangentField M :=
  fun x => sharp g x (fc g B A a x)

lemma raisedV (h : YM.Connection B A) (k : Variation B a) (x : M) :
    VF x (raised g B A a) := by
  obtain ⟨e,he⟩ := frame_exists x
  let t := fun i y => fc g B A a y (e y i) • dual g (e y) i
  have hv : VF x (fun y => ∑ i, t i y) :=
    ContMDiffAt.sum_section (t := t) fun i _ =>
      (fcS g h k (he i)).smul_section (dualV g he i).self_of_nhds
  have eq : raised g B A a = fun y => ∑ i, t i y :=
    funext fun y => sharp_frame g (e y) _
  rw [eq]
  exact hv

open Support.Integration in
open private compEq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration in
lemma liftField {Y : TangentField M} (h : ∀ x, VF x Y) :
    ∃ X : Field M.presentation, ∀ y, X.val y = tangentEquiv M y (Y y) := by
  let S := M.presentation
  let R := P202.MetricData.tangentRealization S
  let K := (P202.MetricData.tangentStructure S).fiberCoordinates
  refine ⟨⟨fun y => tangentEquiv M y (Y y),?_⟩,fun _ => rfl⟩
  intro x
  let c : BundleOperationsData.TangentIndex S :=
    ⟨Atlas.chart M x,M.compatible (chart_mem_atlas _ x)⟩
  have hx : x ∈ c.val.source := mem_chart_source _ _
  apply SectionExtension.smoothAt_of_coordinates (tangentBundle S) c
    (by rw [R.baseSet];exact hx)
  apply FrameData.VectorSmoothAt.pi
  intro i
  let f := fun y => components x y (Y y) i
  have sm : ScalarOn M c.val.source f := by
    intro y hy
    have d := contMDiffAt_extChartAt' (I := M.model) (x := x) (n := ∞) (x' := y) hy
    have e := (contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
      (n := ∞)).contMDiffAt.comp y
        ((d.contMDiffAt_tangentMap (X := (⟨y,Y y⟩ : TangentBundle M.model M))
          (m := ∞) (by simp)).comp y (h y))
    exact ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contDiff.contDiffAt.comp_contMDiffAt e).contMDiffWithinAt
  let z := fun y => ((R.space.bundle.trivialization c) ⟨y,tangentEquiv M y (Y y)⟩).2 i
  have sz : ScalarOn M c.val.source z := by
    apply ContMDiffOn.congr sm
    intro y hy
    unfold z
    rw [R.coordinates c y hy]
    exact congrFun (compEq K x y hy (Y y)).symm i
  exact (scalarContDiffAt_iff _ _ _ _).mp
    ((Support.AtlasComparison.scalars M _ c.val.open_source z).mp sz x hx)

lemma dd_congr (e : f =ᶠ[𝓝 x] h) : dd X f x = dd X h x :=
  DFunLike.congr_fun e.mfderiv_eq (X x)

lemma dd_sum {ι : Type} {s : Finset ι} (t : ι → M → ℝ)
    (k : ∀ i ∈ s, Rg x (t i)) :
    dd X (fun y => ∑ i ∈ s, t i y) x = ∑ i ∈ s, dd X (t i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dd,mvfderiv_const]
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => k j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (dd_add (X := X) (k i (Finset.mem_insert_self _ _))
      (ContMDiffAt.sum (f := t) hs)).trans (congrArg (_ + ·) (ih hs))

lemma dd_real {z : M → ℂ} (hz : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ z x) :
    dd X (fun y => (z y).re) x = (mvfderiv M.model z x (X x)).re := by
  let L := Complex.reCLM
  have h : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) L (z x) := L.differentiableAt.mdifferentiableAt
  have e := mvfderiv_comp_apply x h (hz.mdifferentiableAt (by simp)) (X x)
  rw [mvfderiv_eq_fderiv, L.fderiv] at e
  exact e

lemma dd_trace {b c : M → Mat r} (hb : S x b) (hc : S x c) :
    dd X (fun y => tracePair (b y) (c y)) x =
      tracePair (dir X b x) (c x) + tracePair (b x) (dir X c x) := by
  have hs := hb.times hc
  let t := fun i y => ((b*c) y i i).re
  have sm (i) : Rg x (t i) :=
    Complex.reCLM.contDiff.contDiffAt.comp_contMDiffAt (hs i i)
  have de : dd X (fun y => ∑ i, t i y) x = (dir X (b*c) x).trace.re := by
    rw [dd_sum t (fun i _ => sm i),Matrix.trace,Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => dd_real (hs i i))
  rw [dir_mul hb hc,Matrix.trace_add,Complex.add_re] at de
  have e : (fun y => tracePair (b y) (c y)) = -(fun y => ∑ i, t i y) := by
    funext y
    simp only [tracePair, Matrix.trace, Complex.re_sum, t, Pi.mul_apply, Matrix.diag_apply, Pi.neg_apply]
  rw [e,dd,mvfderiv_neg,neg_apply]
  change -dd X (fun y => ∑ i, t i y) x = _
  rw [de]
  unfold tracePair
  abel

lemma dual_sum (b : Frame M x) (w : Tangent M x) :
    (∑ i, g.g x w (b i) • dual g b i) = w :=
  nondeg g (raise_eq g b (g.g x w))

lemma cov_compat (a : V x X) (b : V x Y) (c : V x Z) :
    dd X (met g Y Z) x = met g (cov g X Y) Z x + met g Y (cov g X Z) x := by
  rw [met_symm g Y (cov g X Z),covK g a b c,covK g a c b,K_metric]

lemma cancel {e : Fr M} (he : Good x e) (u : V x X) (T : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ) :
    (∑ i, (T (cov g X (fun y => e y i) x) (dual g (e x) i) +
       T (e x i) (cov g X (fun y => dual g (e y) i) x))) = 0 := by
  let b := e x
  let E := fun i y => e y i
  let D := fun i y => dual g (e y) i
  have idm (i j) : met g (D i) (E j) = fun _ => b.repr (b j) i := by
    funext y
    simp only [met,D,E,b,dual_eq, Module.Basis.repr_self]
  have eq (i j) : g.g x (cov g X (D i) x) (b j) = -b.repr (cov g X (E j) x) i := by
    have d := cov_compat g u (dualV g he i) (he j)
    change dd X (met g (D i) (E j)) x = met g (cov g X (D i)) (E j) x +
        met g (D i) (cov g X (E j)) x at d
    rw [idm,dd,mvfderiv_const,zero_apply] at d
    simp only [met,D,dual_eq] at d
    exact eq_neg_of_add_eq_zero_left d.symm
  have l (i) : T (cov g X (E i) x) (D i x) =
      ∑ j, b.repr (cov g X (E i) x) j * T (b j) (D i x) := by
    conv_lhs => arg 1; arg 2; rw [← b.sum_repr (cov g X (E i) x)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have m (i) : T (b i) (cov g X (D i) x) =
      -∑ j, b.repr (cov g X (E j) x) i * T (b i) (D j x) := by
    conv_lhs => arg 2; rw [← dual_sum g b (cov g X (D i) x)]
    simp only [map_sum,map_smul,smul_eq_mul,eq,neg_mul,Finset.sum_neg_distrib]
    rfl
  rw [Finset.sum_add_distrib]
  change (∑ i, T (cov g X (E i) x) (D i x)) + (∑ i, T (b i) (cov g X (D i) x)) = 0
  simp_rw [l,m]
  rw [Finset.sum_neg_distrib,Finset.sum_comm,add_neg_cancel]

def N1 (b c : Form M r 1) (X Y : TangentField M) (x : M) :=
  dir X (ev c Y) x + ev b X x * ev c Y x - ev c Y x * ev b X x - ev c (cov g X Y) x

lemma N1_ext (b c : Form M r 1) (u v : Tangent M x) :
    N1 g b c (extend x u) (extend x v) x = nablaOne g b c x u v := by
  simp only [N1,nablaOne,covMatrix,dir,ev,covExt,ext_self]

lemma N1_last (b c : Form M r 1) (o : IsOpen U) (hc : SmoothOnForm U c) (m : x ∈ U)
    (u : V x X) : Lin x (fun Y => N1 g b c X Y x) where
  add := by
    intro Y Z v w
    have e : ev c (Y+Z) = ev c Y + ev c Z := by funext y; simp [lev]
    unfold N1
    rw [e,dir_add (evS o hc m v).md (evS o hc m w).md]
    simp only [lev,Pi.add_apply,map_add,add_mul,mul_add,cov_add₂ g u v w]
    abel
  mul := by
    intro f Y h v
    have e : ev c (f • Y) = f • ev c Y := by funext y; simp [lev]
    unfold N1
    rw [e,dir_smul (h.self_of_nhds.mdifferentiableAt (by simp)) (evS o hc m v).md]
    simp only [lev,Pi.smul_apply',cov_mul₂ g u v h,map_add,map_smul,
      smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,dd]
    abel

end IndexGeometry.GEO12.YM.Local

end

/-! ## The product rule for the contracted current -/
section
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Filter Set Manifold VectorField
namespace IndexGeometry.GEO12.YM.Local
open Gauge Geometry C601 SmoothManifolds
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {X Y Z W : TangentField M}
  {f h : M → ℝ} {U : Set M}
open Atlas P202.ConnectionData
variable {B : YM.AtlasData M r} {A a : Fields M r 1} (g : RiemannianMetric M)

lemma trace_algebra (p b c u v s t w : Mat r) :
    tracePair u c + tracePair b v =
      (tr r b (v + p*c - c*p - w) + tr r (u + p*b - b*p - s - t) c) +
      tracePair s c + (tracePair t c + tracePair b w) := by
  change tracePair u c + tracePair b v =
      (tracePair b (v + p*c - c*p - w) + tracePair (u + p*b - b*p - s - t) c) +
      tracePair s c + (tracePair t c + tracePair b w)
  simp only [tracePair,mul_sub,sub_mul,mul_add,add_mul,Matrix.trace_add,Matrix.trace_sub,
    Complex.add_re,Complex.sub_re,← mul_assoc]
  rw [Matrix.trace_mul_cycle b c p]
  ring

variable (F : Form M r 2) (b c : Form M r 1)
def splitTerm (X Y Z W : TangentField M) (x : M) :=
  tr r (pair F Y Z x) (N1 g b c X W x) + tr r (N g F b X Y Z x) (ev c W x)

lemma split_left (o : IsOpen U) (p : SmoothOnForm U F) (hx : x ∈ U)
    (u : V x X) (v : V x Y) (W : TangentField M) :
    Lin x (fun Z => splitTerm g F b c X Y Z W x) where
  add := by
    intro Z R a d
    unfold splitTerm
    rw [(N_last g F b o p hx u v).add a d]
    simp only [pair,← slot_eq, Pi.add_apply,map_add,LinearMap.add_apply]
    abel
  mul := by
    intro f Z h a
    unfold splitTerm
    rw [(N_last g F b o p hx u v).mul h a]
    simp only [pair,← slot_eq,Pi.smul_apply',map_smul,LinearMap.smul_apply,smul_add]

lemma split_right (o : IsOpen U) (p : SmoothOnForm U c) (hx : x ∈ U)
    (u : V x X) (Y Z : TangentField M) :
    Lin x (fun W => splitTerm g F b c X Y Z W x) where
  add := by
    intro W R a d
    unfold splitTerm
    rw [(N1_last g b c o p hx u).add a d]
    simp only [lev,Pi.add_apply,map_add]
    abel
  mul := by
    intro f W h a
    unfold splitTerm
    rw [(N1_last g b c o p hx u).mul h a]
    simp only [lev, Pi.smul_apply',map_smul,smul_add]

def summand (Y Z W : TangentField M) (x : M) := tracePair (pair F Y Z x) (ev c W x)
def bilTrace (x : M) (v : Tangent M x) : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ :=
  (tr r).compl₁₂ (slot F x v) (L c x)

lemma bil_eq (Y Z W : TangentField M) :
    bilTrace F c x (Y x) (Z x) (W x) = summand F c Y Z W x := by
  change tr r (slot F x (Y x) (Z x)) _ = _
  rw [slot_eq]
  rfl

variable (o : IsOpen U) (p : SmoothOnForm U F) (k : SmoothOnForm U c) (hx : x ∈ U)
include o p k hx in
lemma summand_der (u : V x Y) (v : V x Z) (w : V x W) :
    dd X (summand F c Y Z W) x =
      splitTerm g F b c X Y Z W x + summand F c (cov g X Y) Z W x +
      (bilTrace F c x (Y x) (cov g X Z x) (W x) + bilTrace F c x (Y x) (Z x) (cov g X W x)) := by
  rw [bil_eq,bil_eq]
  unfold summand
  rw [dd_trace (pairS F o p hx u v) (evS o k hx w)]
  exact trace_algebra (ev b X x) _ _ _ _ _ _ _

include o p k hx in
lemma sum_der {e : Fr M} (he : Good x e) (u : V x X) (v : V x Y) :
    let E := fun i y => e y i
    let D := fun i y => dual g (e y) i
    dd X (fun y => ∑ i, summand F c Y (E i) (D i) y) x =
      (∑ i, splitTerm g F b c X Y (E i) (D i) x) +
      ∑ i, summand F c (cov g X Y) (E i) (D i) x := by
  intro E D
  rw [dd_sum (fun i => summand F c Y (E i) (D i))
    (fun i _ => trS (pairS F o p hx v (he i)) (evS o k hx (dualV g he i)))]
  have h (i) := summand_der g F b c o p k hx (X := X) v (he i) (dualV g he i)
  unfold E D
  simp_rw [h]
  rw [Finset.sum_add_distrib, cancel g he u (bilTrace F c x (Y x)),add_zero,Finset.sum_add_distrib]

lemma flux_rule (h : YM.Connection B A) (ha : Variation B a) (u v : Tangent M x) :
    let X := extend x u
    let Y := extend x v
    dd X (fun y => fc g B A a y (Y y)) x = fluxDerivative B g A a x u v +
      fc g B A a x (cov g X Y x) := by
  intro X Y
  have hx := B.covers x
  have op := B.opened x
  have hf := (field_curv h x).1
  have hc := (ha.1 x).1
  obtain ⟨e,he⟩ := frame_exists x
  let E := fun i y => e y i
  let D := fun i y => dual g (e y) i
  let F := field B A x
  have eq : (fun y => fc g B A a y (Y y)) =ᶠ[𝓝 x]
      fun y => ∑ i, summand F (a x) Y (E i) (D i) y := by
    filter_upwards [op.mem_nhds hx] with y hy
    exact fc_frame g h ha x hy _ (e y)
  rw [dd_congr eq, sum_der g F (A x) (a x) op hf hc hx he (extVF u) (extVF v),
    fc_frame g h ha x hx _ (e x)]
  apply congrArg (· + (∑ i, summand F (a x) (cov g X Y) (E i) (D i) x))
  let T := fun Z W => splitTerm g F (A x) (a x) X Y Z W x
  have m := germContract g (T := T)
    (fun {W} _ => split_left g F (A x) (a x) op hf hx (extVF u) (extVF v) W)
    (fun {Z} _ => split_right g F (A x) (a x) op hc hx (extVF u) Y Z) he
  refine m.symm.trans ?_
  unfold fluxDerivative
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold T X Y splitTerm
  rw [N1_ext,N_ext]
  simp only [ev,pair,ext_self]
  rfl
end IndexGeometry.GEO12.YM.Local

end

/-! ## Comparison with the intrinsic connection in coordinate directions -/
section
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Filter Set Manifold VectorField
namespace IndexGeometry.GEO12.YM.Local
open Gauge Geometry C601 SmoothManifolds
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {X Y Z W : TangentField M}
  {f h : M → ℝ} {U : Set M}
open Atlas P202.ConnectionData
variable {B : YM.AtlasData M r} {A a : Fields M r 1} (g : RiemannianMetric M)
open P202.Geometry.LeviCivita P202.LeviCivitaData
set_option maxHeartbeats 2000000
abbrev PF (M : Manifold) := Field M.presentation
def agrees (x : M) (X : PF M) (Y : TangentField M) :=
  ∀ᶠ y in 𝓝 x, X.val y = tangentEquiv M y (Y y)

lemma coord_tests (x : M) :
    ∃ E : Fin M.dim → PF M, (∀ i, agrees x (E i) (coordField x i)) ∧
      ∀ i j, (P202.TorsionMetricData.bracket (E i) (E j)).val x = 0 := by
  let S := M.presentation
  let R := P202.MetricData.tangentRealization S
  let T := tangentBundle S
  let K := (P202.MetricData.tangentStructure S).fiberCoordinates
  let c : BundleOperationsData.TangentIndex S :=
    ⟨Atlas.chart M x,M.compatible (chart_mem_atlas _ x)⟩
  have hx : x ∈ c.val.source := mem_chart_source _ _
  have m : x ∈ T.baseSet c := by rw [R.baseSet];exact hx
  let b := ConstantRankBundles.trivializationFrame T c
  obtain ⟨E,hE⟩ := P202.Geometry.ConnectionForms.local_frame_representative T b ⟨x,m⟩
  have he (i) : ∀ᶠ y in 𝓝 x, (E i).val y = coordinateVector c i y := by
    have o : IsOpen (T.baseSet c) := by rw [R.baseSet]; exact c.val.open_source
    filter_upwards [hE i,o.mem_nhds m] with y hy my
    rw [hy,SectionExtension.totalSection_of_mem _ y my]
    exact trivializationFrame_section c i ⟨y,my⟩
  refine ⟨E,?_,fun i j => coordinate_bracket_zero c x m i j _ _ (he i) (he j)⟩
  intro i
  filter_upwards [he i,c.val.open_source.mem_nhds hx] with y hy my
  rw [hy]
  let t := T.trivialization c
  have ht : y ∈ t.baseSet := by
    unfold t
    rw [T.trivialization_baseSet, R.baseSet]
    exact my
  apply (K.equiv c.val c.property y my).injective
  have eh := Support.Integration.frameCoords K x y my i
  have eq : K.equiv c.val c.property y my (coordinateVector c i y) = Pi.single i 1 := by
    rw [← R.coordinates c y my]
    exact congrArg Prod.snd (t.apply_mk_symm ht (Pi.single i 1))
  rw [eq]
  have e := (K.equiv c.val c.property y my).apply_symm_apply (Pi.basisFun ℝ (Fin M.dim) i)
  rw [eh,Pi.basisFun_apply] at e
  exact e.symm

variable {G : P202.MetricData.RiemannianMetric M.presentation}
    {C : P202.ConnectionData.Connection (tangentBundle M.presentation)}
    {P Q R : PF M}
variable {g}
lemma met_der (hg : Integration.SameMetric g G)
    (u : agrees x P X) (v : agrees x Q Y) (w : agrees x R Z) :
    scalarDerivative M.presentation (fun y => P202.MetricData.pairing G y (Q.val y) (R.val y))
      x (P.val x) = dd X (met g Y Z) x := by
  let f := fieldPairing G Q R
  have h : ScalarOn M univ f.val :=
    (Support.AtlasComparison.scalars M _ isOpen_univ f.val).mpr
      (fun y _ => (mem_globalSmoothAlgebra_iff M.presentation f.val).mp f.property y)
  change scalarDerivative M.presentation f.val x _ = _
  rw [u.self_of_nhds,Support.Integration.derivative M f.val h x (X x)]
  apply dd_congr (X := X)
  filter_upwards [v,w] with y hy ky
  change P202.MetricData.pairing G y (Q.val y) (R.val y) = _
  rw [hy,ky,hg]
  rfl

lemma coord_cov (hg : Integration.SameMetric g G) (hc : IsLeviCivita G C)
    (E : Fin M.dim → PF M) (he : ∀ i, agrees x (E i) (coordField x i))
    (hb : ∀ i j, (P202.TorsionMetricData.bracket (E i) (E j)).val x = 0)
    (i j : Fin M.dim) :
    (C.cov (E i) (E j)).val x =
      tangentEquiv M x (cov g (coordField x i) (coordField x j) x) := by
  let D := (basis x).map (tangentEquiv M x)
  have l (k) : D k = (E k).val x := by
    rw [(he k).self_of_nhds,Module.Basis.map_apply,coordField,ext_self]
  apply pairing_ext G x
  intro W
  suffices P202.MetricData.pairing G x ((C.cov (E i) (E j)).val x) =
      P202.MetricData.pairing G x (tangentEquiv M x (cov g (coordField x i) (coordField x j) x)) by
    rw [this]
  apply D.ext
  intro k
  rw [l]
  have eq := koszul_formula G C hc (E i) (E j) (E k) x
  unfold koszulRHS at eq
  rw [met_der hg (he i) (he j) (he k), met_der hg (he j) (he k) (he i),
    met_der hg (he k) (he i) (he j),hb,hb,hb,map_zero,map_zero,map_zero] at eq
  have q := covK g (show V x (coordField x i) from extVF _)
    (show V x (coordField x j) from extVF _) (show V x (coordField x k) from extVF _)
  unfold K at q
  have hz (i j) : Geometry.bracket (coordField x i) (coordField x j) x = 0 :=
    (extBracket _ _).self_of_nhds
  have z (i j k) : met g (coordField x i) (Geometry.bracket (coordField x j) (coordField x k)) x = 0 := by
    unfold met
    rw [hz,map_zero]
  rw [z,z,z,met_symm g (coordField x i) (coordField x k)] at q
  have r : P202.MetricData.pairing G x (tangentEquiv M x
      (cov g (coordField x i) (coordField x j) x)) ((E k).val x) =
      met g (cov g (coordField x i) (coordField x j)) (coordField x k) x := by
    rw [(he k).self_of_nhds,hg]
    rfl
  rw [r]
  linarith

end IndexGeometry.GEO12.YM.Local

end

/-! ## Divergence of the flux and the first variation -/
section
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Filter Set Manifold VectorField
namespace IndexGeometry.GEO12.YM.Local
open Gauge Geometry C601 SmoothManifolds
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {X Y Z W : TangentField M}
  {f h : M → ℝ} {U : Set M}
open Atlas P202.ConnectionData
variable {B : YM.AtlasData M r} {A a : Fields M r 1} (g : RiemannianMetric M)
open P202.Geometry.LeviCivita P202.LeviCivitaData
set_option maxHeartbeats 2000000
variable {g}
lemma current_coordinate (h : YM.Connection B A) (ha : Variation B a)
    {G : P202.MetricData.RiemannianMetric M.presentation}
    {C : P202.ConnectionData.Connection (tangentBundle M.presentation)}
    (hg : Integration.SameMetric g G) (hc : IsLeviCivita G C)
    (P : PF M) (hp : ∀ y, P.val y = tangentEquiv M y (raised g B A a y))
    (x : M) (j i : Fin M.dim) :
    P202.MetricData.pairing G x (pointDerivative C P.val x (tangentEquiv M x (basis x j)))
      (tangentEquiv M x (basis x i)) = fluxDerivative B g A a x (basis x j) (basis x i) := by
  obtain ⟨E,he,hb⟩ := coord_tests x
  have m (k) : (E k).val x = tangentEquiv M x (basis x k) := by
    rw [(he k).self_of_nhds,coordField,ext_self]
  have eq := hc.2 (E j) P (E i) x
  have rep : agrees x P (raised g B A a) := .of_forall hp
  rw [met_der hg (he j) rep (he i),coord_cov hg hc E he hb j i,hp,hg] at eq
  have e : met g (raised g B A a) (coordField x i) =
      fun y => fc g B A a y (coordField x i y) := funext fun y => sharp_eq g _ _
  rw [e,show g.g x (raised g B A a x) _ = _ from sharp_eq g (fc g B A a x)
    (cov g (coordField x j) (coordField x i) x)] at eq
  have d := flux_rule g h ha (basis x j) (basis x i)
  rw [← m j,← m i,P202.Geometry.ConnectionForms.pointDerivative_global]
  exact add_right_cancel (eq.symm.trans d)

theorem divergenceFormula : DivergenceFormula := by
  intro M r hm B g A h G hg C hc a ha
  obtain ⟨P,hp⟩ := liftField (raisedV g h ha)
  exact ⟨P,flux_trace_basis B g A a G hg C P (current_coordinate h ha hg hc P hp)⟩

end IndexGeometry.GEO12.YM.Local

namespace IndexGeometry.GEO12

theorem firstVariation : Specs.IndexGeometry.GEO12.firstVariation :=
  YM.firstVariation_of_local YM.Local.localAdjoint YM.Local.divergenceFormula

end IndexGeometry.GEO12

end

noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set Manifold
namespace IndexGeometry.GEO12.YM.Bundle
open Gauge Geometry
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {E : SmoothBundle M ℂ} {h : E.Metric}
  {D : E.Connection} {U V : Set M} {s t : Sec E}

lemma restrict (hs : E.SectionOn U s) (v : V ⊆ U) : E.SectionOn V s :=
  fun a i => (hs a i).mono (fun _ hx => ⟨v hx.1,hx.2⟩)

lemma secAdd (hs : E.SectionOn U s) (ht : E.SectionOn U t) :
    E.SectionOn U (fun x => s x + t x) := by
  intro a i
  simp only [map_add, Pi.add_apply]
  exact (hs a i).add (ht a i)

lemma scalarMul {f g : M → ℂ} (hf : ScalarOn M U f) (hg : ScalarOn M U g) :
    ScalarOn M U (fun x => f x * g x) := by
  intro x hx
  exact contMDiffWithinAt_iff.mpr ⟨(hf x hx).continuousWithinAt.mul (hg x hx).continuousWithinAt,
    (contMDiffWithinAt_iff.mp (hf x hx)).2.mul (contMDiffWithinAt_iff.mp (hg x hx)).2⟩

lemma secMul {f : M → ℂ} (hf : ScalarOn M U f) (hs : E.SectionOn U s) :
    E.SectionOn U (fun x => f x • s x) := by
  intro a i
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  exact scalarMul (hf.mono inter_subset_left) (hs a i)

lemma secSum {ι : Type} {I : Finset ι} {b : ι → Sec E}
    (hb : ∀ i ∈ I, E.SectionOn U (b i)) :
    E.SectionOn U (fun x => ∑ i ∈ I, b i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => intro a i; simp only [Finset.sum_empty,map_zero,Pi.zero_apply]; exact contMDiffOn_const
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact secAdd (hb i (by simp)) (ih fun j hj => hb j (by simp [hj]))

section
open InnerProductSpace
variable (h : E.Metric)
@[instance_reducible] def fiberCore (x : M) : InnerProductSpace.Core ℂ (E.fiber x) where
  inner v w := h.h x w v
  conj_inner_symm v w := (h.hermitian x v w).symm
  re_inner_nonneg v := by
    by_cases hv : v = 0
    · subst v
      have hz := h.linear x 0 0 0
      simp at hz
      simp [hz]
    exact (h.positive x v hv).le
  add_left u v w := by
    rw [h.hermitian x (u+v) w, h.add, star_add, ← h.hermitian x u w, ← h.hermitian x v w]
  smul_left u v a := by
    rw [h.hermitian x (a • u) v, h.linear, star_mul, ← h.hermitian x u v, mul_comm]
    rfl
  definite v hv := by
    by_contra ne
    have hp := h.positive x v ne
    simp [hv] at hp

theorem frame (a : M) : Nonempty (UnitaryFrame h (E.patch a)) := by
  classical
  let ng : ∀ x, NormedAddCommGroup (E.fiber x) := fun x =>
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (fiberCore h x)
  let ip : ∀ x, InnerProductSpace ℂ (E.fiber x) := fun x =>
    InnerProductSpace.ofCore (fiberCore h x).toCore
  let fd : ∀ x, FiniteDimensional ℂ (E.fiber x) := fun x =>
    (E.coord a x).symm.finiteDimensional
  let e := fun x => (Pi.basisFun ℂ (Fin E.rank)).map (E.coord a x).symm
  have he (i) : E.SectionOn (E.patch a) (fun x => e x i) := by
    intro b j
    exact (E.transition b a (Pi.basisFun ℂ (Fin E.rank) i) j).mono (fun _ hx => ⟨hx.2,hx.1⟩)
  let b := fun x => gramSchmidt ℂ (e x)
  have nz (i) (x : M) : b x i ≠ 0 := gramSchmidt_ne_zero i (e x).linearIndependent
  have nm (i) (hb : E.SectionOn (E.patch a) (fun x => b x i)) :
      ScalarOn M (E.patch a) (fun x => (‖b x i‖ : ℂ)⁻¹) := by
    intro x hx
    have hp := (h.positive x _ (nz i x)).ne'
    have hs := (h.smooth _ (E.opened a) _ _ hb hb).contMDiffAt ((E.opened a).mem_nhds hx)
    have hr := Complex.reCLM.contDiff.contDiffAt.comp_contMDiffAt hs
    have ht : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (fun y => ‖b y i‖) x :=
      ContDiffAt.comp_contMDiffAt (f := fun y => (h.h y (b y i) (b y i)).re) (contDiffAt_id.sqrt hp) hr
    have hu := Complex.ofRealCLM.contDiff.contDiffAt.comp_contMDiffAt ht
    exact (ContDiffAt.comp_contMDiffAt (f := fun y => (‖b y i‖ : ℂ))
      (contDiffAt_inv ℝ (n := ∞) (show (‖b x i‖ : ℂ) ≠ 0 by simp [nz])) hu).contMDiffWithinAt
  have hb (i) : E.SectionOn (E.patch a) (fun x => b x i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have eq (x : M) : b x i = e x i + (-1 : ℂ) •
          ∑ j ∈ Finset.Iio i, (h.h x (e x i) (b x j) * ((‖b x j‖ : ℂ)⁻¹ * (‖b x j‖ : ℂ)⁻¹)) • b x j := by
        unfold b
        rw [gramSchmidt_def]
        simp only [Submodule.starProjection_singleton, RCLike.ofReal_mul, div_eq_mul_inv,
          mul_inv_rev, pow_two, neg_one_smul, sub_eq_add_neg]
        try rfl
      simp only [eq]
      apply secAdd (he i)
      apply secMul contMDiffOn_const
      apply secSum
      intro j hj
      have hs := ih j (Finset.mem_Iio.mp hj)
      exact secMul (scalarMul (h.smooth _ (E.opened a) _ _ (he i) hs)
        (scalarMul (nm j hs) (nm j hs))) hs
  have dim (x) : Module.finrank ℂ (E.fiber x) = Fintype.card (Fin E.rank) :=
    (E.coord a x).finrank_eq.trans (Module.finrank_pi ℂ)
  let u := fun x => gramSchmidtOrthonormalBasis (dim x) (e x)
  let c := fun x => (u x).repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)
  refine ⟨⟨E.opened a,c,?_,?_⟩⟩
  · intro v
    have eq (x : M) : (c x).symm v = ∑ i, v i • ((‖b x i‖ : ℂ)⁻¹ • b x i) := by
      have hs := (u x).sum_repr ((c x).symm v)
      change ∑ i, c x ((c x).symm v) i • u x i = _ at hs
      rw [LinearEquiv.apply_symm_apply] at hs
      rw [← hs]
      apply Finset.sum_congr rfl
      intro i _
      rw [show u x i = gramSchmidtNormed ℂ (e x) i from
        gramSchmidtOrthonormalBasis_apply (dim x)
          ((gramSchmidtNormed_linearIndependent (e x).linearIndependent).ne_zero i)]
      rfl
    simp only [eq]
    exact secSum (b := fun i x => v i • ((‖b x i‖ : ℂ)⁻¹ • b x i))
      fun i _ => secMul contMDiffOn_const (secMul (nm i (hb i)) (hb i))
  · intro x _ s t
    refine ((u x).sum_inner_mul_inner t s).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    change _ = (u x).repr s i * star ((u x).repr t i)
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, mul_comm]
    exact congrArg (h.h x s (u x i) * ·) (h.hermitian x t (u x i))
end

end IndexGeometry.GEO12.YM.Bundle
end

noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set Manifold
namespace IndexGeometry.GEO12.YM.Bundle
open Gauge Geometry
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {E : SmoothBundle M ℂ} {h : E.Metric}
  {D : E.Connection} {U V : Set M} {s t : Sec E}

variable (e : UnitaryFrame h U) (f : UnitaryFrame h V)
def col (j : Fin E.rank) : Sec E := fun x => (e.coord x).symm (Pi.single j 1)

lemma coord_col (x : M) (j) : e.coord x (col e j x) = Pi.single j 1 :=
  LinearEquiv.apply_symm_apply _ _

lemma coord_h {x : M} (hx : x ∈ U) (v : E.fiber x) (i) :
    h.h x v (col e i x) = e.coord x v i := by
  rw [e.metric x hx, coord_col]
  simp [Pi.single_apply]

lemma coordS (o : IsOpen V) (sub : V ⊆ U) (hs : E.SectionOn V s) (i) :
    ScalarOn M V (fun x => e.coord x (s x) i) :=
  (h.smooth _ o _ _ hs (restrict (e.smooth (Pi.single i 1)) sub)).congr
    fun _ hx => (coord_h e (sub hx) _ i).symm

lemma reconstruct (x : M) (v : E.fiber x) :
    ∑ j, e.coord x v j • col e j x = v := by
  apply (e.coord x).injective
  rw [map_sum]
  ext i : 1
  simp [map_smul,coord_col,Finset.sum_apply,Pi.single_apply]

lemma change_sum (x : M) (v : E.fiber x) (i) :
    ∑ j, transition e f x i j * f.coord x v j = e.coord x v i := by
  conv => rhs; rw [← reconstruct f x v,map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, transition, Matrix.of_apply, col]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma comp {W : Set M} (k : UnitaryFrame h W) (x : M) :
    transition e f x * transition f k x = transition e k x := by
  ext i j
  exact change_sum e f x (col k j x) i

lemma diag (x : M) : transition e e x = 1 := by
  ext i j
  change e.coord x (col e j x) i = _
  simp [coord_col,Pi.single_apply,Matrix.one_apply]

lemma changes : FrameChange (U ∩ V) (transition e f) := by
  refine ⟨fun i j => coordS e (e.opened.inter f.opened) inter_subset_left
    (restrict (f.smooth (Pi.single j 1)) inter_subset_right) i, ?_⟩
  intro x hx
  have eq : (transition e f x)ᴴ = transition f e x := by
    ext i j
    change star (e.coord x (col f i x) j) = f.coord x (col e j x) i
    rw [← coord_h e hx.1, ← coord_h f hx.2, ← h.hermitian]
  unfold Gauge.Unitary
  rw [eq]
  exact ⟨(comp f e f x).trans (diag f x),(comp e f e x).trans (diag e x)⟩

def coeff (D : E.Connection) (x : M) : Tangent M x →ₗ[ℝ] Mat E.rank where
  toFun v := Matrix.of fun i j => e.coord x (covD D (col e j) x v) i
  map_add' u v := by
    ext i j
    simp only [Matrix.of_apply,covD,map_add]
    rfl
  map_smul' t v := by
    ext i j
    simp only [Matrix.of_apply,covD,map_smul]
    change e.coord x ((t : ℂ) • covD D (col e j) x v) i = _
    rw [map_smul]; rfl

def pot (D : E.Connection) : Form M E.rank 1 :=
  fun x => AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1) (coeff e D x)

lemma compatibility (hd : UnitaryConnection h D) (o : IsOpen V) (sub : V ⊆ U)
    (hs : E.SectionOn V s) (x : M) (hx : x ∈ V) (v : Tangent M x) (i) :
    @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (fun y => e.coord y (s y) i) x v) =
    e.coord x (covD D s x v) i + ∑ j, e.coord x (s x) j * star (part (pot e D) x v j i) := by
  have eq : (fun y => e.coord y (s y) i) =ᶠ[𝓝 x] (fun y => h.h y (s y) (col e i y)) := by
    filter_upwards [o.mem_nhds hx] with y hy using (coord_h e (sub hy) _ i).symm
  refine Eq.trans (show _ = @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (fun y => h.h y (s y) (col e i y)) x v) from DFunLike.congr_fun eq.mfderiv_eq v) ?_
  rw [hd V o s (col e i) hs (restrict (e.smooth _) sub) x hx,
    coord_h e (sub hx), e.metric x (sub hx)]
  rfl

lemma skew (hd : UnitaryConnection h D) (x : M) (hx : x ∈ U) (v : Tangent M x) :
    (part (pot e D) x v)ᴴ = -part (pot e D) x v := by
  ext i j
  have w := compatibility e hd e.opened (Subset.refl U) (s := col e j) (e.smooth _) x hx v i
  rw [show (fun y => e.coord y (col e j y) i) = (fun _ : M => if i = j then (1 : ℂ) else 0) from by funext y; rw [coord_col,Pi.single_apply], mfderiv_const] at w
  simp [coord_col, Pi.single_apply] at w
  change star (part (pot e D) x v j i) = -e.coord x (covD D (col e j) x v) i
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans w.symm)

lemma represents (hd : UnitaryConnection h D) : Represents e D (pot e D) := by
  refine ⟨⟨?_,fun x hx v => skew e hd x hx (v 0)⟩,?_⟩
  · intro W o sub X hX i j
    exact coordS e o sub (D.smooth _ o (col e j) (X 0) (restrict (e.smooth _) sub) (hX 0)) i
  intro W o sub s hs x hx v i
  rw [compatibility e hd o sub hs x hx v i]
  have eq (j) : star (part (pot e D) x v j i) = -part (pot e D) x v i j :=
    congrArg (fun a => a i j) (skew e hd x (sub hx) v)
  simp only [eq, neg_mul, Finset.sum_neg_distrib, mul_comm (e.coord x (s x) _)]
  abel


lemma col_der {A : Form M E.rank 1} (ha : Represents e D A) (x : M) (hx : x ∈ U)
    (v : Tangent M x) (i j) : e.coord x (covD D (col e j) x v) i = part A x v i j := by
  rw [ha.2 U e.opened (Subset.refl U) (col e j) (e.smooth _) x hx v i]
  rw [show (fun y => e.coord y (col e j y) i) = (fun _ : M => if i = j then (1 : ℂ) else 0)
    from by funext y; rw [coord_col,Pi.single_apply], mfderiv_const]
  simp [coord_col, Pi.single_apply]

lemma transLaw {A C : Form M E.rank 1} (ha : Represents e D A) (hc : Represents f D C)
    (x : M) (hx : x ∈ U ∩ V) (v : Tangent M x) :
    part C x v = transform A (transition e f) x v := by
  have eq : transition e f x * part C x v =
      diff (transition e f) x v + part A x v * transition e f x := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [← col_der f hc x hx.2 v, change_sum]
    rw [ha.2 _ (e.opened.inter f.opened) inter_subset_left (col f j) (restrict (f.smooth _) inter_subset_right)
      x hx v i, Matrix.add_apply, Matrix.mul_apply]
    rfl
  unfold transform
  rw [mul_assoc, add_comm, ← mul_add, ← eq, ← mul_assoc, ((changes e f).2 x hx).1, one_mul]

def atlasOf (L : LocalData h D) : AtlasData M E.rank where
  patch := L.patch
  covers := L.covers
  opened i := (L.frame i).opened
  t i j := transition (L.frame i) (L.frame j)
  change i j := changes (L.frame i) (L.frame j)
  diagonal i x _ := diag (L.frame i) x
  cocycle i j k x _ := comp (L.frame i) (L.frame j) (L.frame k) x

lemma connectionOf (L : LocalData h D) : YM.Connection (atlasOf L) L.A :=
  ⟨fun i => (L.represents i).1, fun i j => transLaw _ _ (L.represents i) (L.represents j)⟩

def dataOf (hd : UnitaryConnection h D) : LocalData h D where
  patch := E.patch
  covers := E.covers
  frame i := (frame h i).some
  A i := pot (frame h i).some D
  represents i := represents (frame h i).some hd

end IndexGeometry.GEO12.YM.Bundle
end

noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set Manifold
namespace IndexGeometry.GEO12.YM.Bundle
open Gauge Geometry
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {E : SmoothBundle M ℂ} {h : E.Metric}
  {D : E.Connection} {U V : Set M} {s t : Sec E}

variable (L : LocalData h D) (a : Fields M E.rank 1)

def act (s : Sec E) (x : M) : Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ (E.fiber x) where
  toFun v := ((L.frame x).coord x).symm
    ((C601.L (a x) x v) *ᵥ (L.frame x).coord x (s x))
  map_add' v w := by rw [map_add,Matrix.add_mulVec,map_add]
  map_smul' c v := by
    rw [map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, map_smul]
    rfl

variable {L a}

lemma act_coord (ha : Variation (atlasOf L) a) (i x : M) (hx : x ∈ L.patch i)
    (s : Sec E) (v : Tangent M x) :
    (L.frame i).coord x (act L a s x v) =
      part (a i) x v *ᵥ (L.frame i).coord x (s x) := by
  let T := transition (L.frame i) (L.frame x) x
  have ch (b : E.fiber x) : T *ᵥ (L.frame x).coord x b = (L.frame i).coord x b :=
    funext (change_sum _ _ _ b)
  have eq : part (a x) x v = Tᴴ * part (a i) x v * T :=
    ha.2 i x x ⟨hx,L.covers x⟩ _
  have hu : T * Tᴴ = 1 := ((changes (L.frame i) (L.frame x)).2 x ⟨hx,L.covers x⟩).2
  rw [← ch, ← ch (s x)]
  change T *ᵥ (L.frame x).coord x (((L.frame x).coord x).symm
    (part (a x) x v *ᵥ (L.frame x).coord x (s x))) = _
  rw [LinearEquiv.apply_symm_apply, eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← mul_assoc, ← mul_assoc, hu, one_mul]

lemma act_smooth (ha : Variation (atlasOf L) a) (o : IsOpen U)
    (hs : E.SectionOn U s) {X : TangentField M} (hX : VectorFieldOn M U X) :
    E.SectionOn U (fun x => act L a s x (X x)) := by
  let w : Sec E := fun x => act L a s x (X x)
  have localS (i : M) : E.SectionOn (U ∩ L.patch i) w := by
    let e := L.frame i
    have op := o.inter e.opened
    have he (j) : ScalarOn M (U ∩ L.patch i) (fun x => e.coord x (w x) j) := by
      intro x hx
      apply ContMDiffAt.contMDiffWithinAt
      have k := (ha.1 i).1 _ op inter_subset_right (fun _ => X)
        (fun _ => hX.mono inter_subset_left)
      have q (l) := coordS e op inter_subset_right (restrict hs inter_subset_left) l
      have p := ContMDiffAt.sum (t := Finset.univ)
        (f := fun l y => part (a i) y (X y) j l * e.coord y (s y) l)
        (fun l _ => (scalarMul (k j l) (q l)).contMDiffAt (op.mem_nhds hx))
      apply p.congr_of_eventuallyEq
      filter_upwards [op.mem_nhds hx] with y hy
      exact congrFun (act_coord ha i y hy.2 s (X y)) j
    have eq : w = fun x => ∑ j, e.coord x (w x) j • col e j x :=
      funext fun x => (reconstruct e x _).symm
    rw [eq]
    exact secSum (b := fun j x => e.coord x (w x) j • col e j x)
      fun j _ => secMul (he j) (restrict (e.smooth _) inter_subset_right)
  intro b j x hx
  exact ((localS x b j).contMDiffAt (((o.inter (L.frame x).opened).inter (E.opened b)).mem_nhds
    ⟨⟨hx.1,L.covers x⟩,hx.2⟩)).contMDiffWithinAt

def shift (L : LocalData h D) (a : Fields M E.rank 1) (ha : Variation (atlasOf L) a) :
    E.Connection where
  D s x := D.D s x + act L a s x
  smooth U o s X hs hX := secAdd (D.smooth U o s X hs hX) (act_smooth ha o hs hX)
  locality U o s t hs ht eq x hx := by
    rw [D.locality _ o _ _ hs ht eq x hx]
    congr 1
    ext v
    simp only [act,LinearMap.coe_mk,AddHom.coe_mk,eq x hx]
  add U o s t hs ht x hx := by
    rw [D.add _ o _ _ hs ht x hx, add_add_add_comm]
    congr 1
    ext v
    simp only [act,LinearMap.coe_mk,AddHom.coe_mk,map_add,Matrix.mulVec_add,LinearMap.add_apply]
  leibniz U o f s hf hs x hx v := by
    simp only [LinearMap.add_apply,D.leibniz U o f s hf hs x hx v,act,LinearMap.coe_mk,
      AddHom.coe_mk,map_smul,Matrix.mulVec_smul,id]
    change (_ + f x • covD D s x v) + f x • (@id (E.fiber x) (act L a s x v)) =
      _ + f x • (covD D s x v + (@id (E.fiber x) (act L a s x v)))
    rw [smul_add,add_assoc]


lemma skew_pair {r : ℕ} (A : Mat r) (hA : Aᴴ = -A) (p q : Fin r → ℂ) :
    (∑ i, (A *ᵥ p) i * star (q i)) + (∑ i, p i * star ((A *ᵥ q) i)) = 0 := by
  have eq (i j) : star (A i j) = - A j i := congrArg (fun b => b j i) hA
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,star_sum,star_mul,eq,Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by ring

lemma shift_unitary (hd : UnitaryConnection h D) (ha : Variation (atlasOf L) a) :
    UnitaryConnection h (shift L a ha) := by
  intro W o s t hs ht x hx v
  rw [hd W o s t hs ht x hx v]
  let e := L.frame x
  have k := e.metric x (L.covers x)
  have add (s : Sec E) : e.coord x (covD (shift L a ha) s x v) =
      e.coord x (covD D s x v) + part (a x) x v *ᵥ e.coord x (s x) := by
    rw [← act_coord ha x x (L.covers x) s v, ← map_add]
    rfl
  have sk := skew_pair (part (a x) x v) ((ha.1 x).2 x (L.covers x) _)
    (e.coord x (s x)) (e.coord x (t x))
  simp only [k,add,Pi.add_apply,star_add,add_mul,mul_add,Finset.sum_add_distrib]
  rw [add_add_add_comm,sk,add_zero]

lemma scaled (ha : Variation (atlasOf L) a) (t : ℝ) :
    Variation (atlasOf L) (t • a) := by
  constructor
  · intro i
    refine ⟨fun V o sub X hX j k =>
      (contMDiffOn_const (c := t) (I' := 𝓘(ℝ, ℝ))).smul ((ha.1 i).1 V o sub X hX j k),?_⟩
    intro x hx v
    change (t • a i x v)ᴴ = -(t • a i x v)
    rw [Matrix.conjTranspose_smul,star_trivial,(ha.1 i).2 x hx,smul_neg]
  intro i j x hx v
  change t • a j x v = _ * (t • a i x v) * _
  rw [ha.2 i j x hx,mul_smul_comm,smul_mul_assoc]

lemma shift_frames (hd : UnitaryConnection h D) (ha : Variation (atlasOf L) a) (t : ℝ) :
    InFrames L a t (shift L _ (scaled ha t)) := by
  have ht := scaled ha t
  refine ⟨shift_unitary hd ht,fun i => ⟨(affine (connectionOf L) ha t).1 i,?_⟩⟩
  intro W o sub s hs x hx v j
  have add : (L.frame i).coord x (covD (shift L _ ht) s x v) =
      (L.frame i).coord x (covD D s x v) +
        part ((t • a) i) x v *ᵥ (L.frame i).coord x (s x) := by
    rw [← act_coord ht i x (sub hx) s v, ← map_add]
    rfl
  rw [add,Pi.add_apply,(L.represents i).2 W o sub s hs x hx v j,add_assoc]
  simp only [Pi.add_apply,part,add_apply,Matrix.add_apply,add_mul,Matrix.mulVec,dotProduct,Finset.sum_add_distrib]

end IndexGeometry.GEO12.YM.Bundle
end

noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set Manifold
namespace IndexGeometry.GEO12.YM.Bundle
open Gauge Geometry
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {E : SmoothBundle M ℂ} {h : E.Metric}
  {D : E.Connection} {U V : Set M} {s t : Sec E}

open C601
variable {e : UnitaryFrame h U} {f : UnitaryFrame h V}
    {A C : Form M E.rank 1} {F G : Form M E.rank 2}

lemma compareCurv (ha : Represents e D A) (hc : Represents f D C)
    (hf : Curvature U A F) (hg : Curvature V C G)
    (x : M) (hx : x ∈ U ∩ V) (v : Fin 2 → Tangent M x) :
    G x v = (transition e f x)ᴴ * F x v * transition e f x := by
  have o := e.opened.inter f.opened
  have p : Potential (U ∩ V) A :=
    ⟨fun W op sub => ha.1.1 W op (fun _ hy => (sub hy).1),fun y hy => ha.1.2 y hy.1⟩
  obtain ⟨R,hR,_,covar,_⟩ := curvatureCovarianceBianchi o A p
  obtain ⟨c,eq,cc⟩ := covar _ (changes e f)
  have he : ∀ y ∈ U ∩ V, ∀ w, part C y w = part c y w :=
    fun y hy w => (transLaw e f ha hc y hy w).trans (eq y hy w).symm
  rw [hg.2 x hx.2, curvature_local o _ _ he x hx,cc x hx,hR.2 x hx,hf.2 x hx.1]
  rfl

lemma compareAdjoint (g : RiemannianMetric M) (ha : Represents e D A) (hc : Represents f D C)
    (hf : Curvature U A F) (hg : Curvature V C G)
    (x : M) (hx : x ∈ U ∩ V) (w : Tangent M x) :
    adjointTwo g C G x w = (transition e f x)ᴴ * adjointTwo g A F x w * transition e f x := by
  have o := e.opened.inter f.opened
  have hT := changes e f
  have eq := compareCurv ha hc hf hg
  have hn (u v : Tangent M x) : nablaTwo g C G x u v w =
      (transition e f x)ᴴ * nablaTwo g A F x u v w * transition e f x := by
    have he : transition e f * pair G (extend x v) (extend x w) =ᶠ[𝓝 x]
        pair F (extend x v) (extend x w) * transition e f := by
      filter_upwards [o.mem_nhds hx] with y hy
      simp only [Pi.mul_apply, pair, eq y hy, ← mul_assoc, (hT.2 y hy).2, one_mul]
    unfold nablaTwo
    rw [covMatrix_change (pair_smooth e.opened hf.1 hx.1 v w)
      (pair_smooth f.opened hg.1 hx.2 v w) (gs o hx hT).self_of_nhds (hT.2 x hx)
      he _ _ _ (transLaw e f ha hc x hx u),eq x hx,eq x hx]
    simp only [mul_sub,sub_mul]
  simp only [adjoint_eq,hn,mul_neg,neg_mul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

variable (L : LocalData h D) (g : RiemannianMetric M) (P : ChartPartition M)

lemma uniqueEnergy (hd : UnitaryConnection h D) (z : ℝ) :
    UnitaryEnergy h D g P z ↔ z = functional (atlasOf L) g P L.A := by
  constructor
  · rintro ⟨_,K,F,hF,rfl⟩
    have eq : (fun x => formPair g tracePair (F x) (F x) x) =
        (fun x => formPair g tracePair (field (atlasOf L) L.A x) (field (atlasOf L) L.A x) x) := by
      funext x
      have m : x ∈ L.patch x ∩ K.patch x := ⟨L.covers x,K.covers x⟩
      exact invariant g _ _ x _ ((changes (L.frame x) (K.frame x)).2 x m)
        (compareCurv (L.represents x) (K.represents x) (field_curv (connectionOf L) x) (hF x) x m)
    unfold functional energy
    rw [eq]
  · rintro rfl
    exact ⟨hd,L,_,field_curv (connectionOf L),rfl⟩

lemma equation (hd : UnitaryConnection h D) :
    UnitaryYangMills h D g ↔ ∀ i x, x ∈ (atlasOf L).patch i → ∀ w,
      adjoint (atlasOf L) g L.A i x w = 0 := by
  constructor
  · rintro ⟨_,K,hK⟩ i x hx w
    obtain ⟨F,hF,hzero⟩ := hK x
    unfold adjoint
    rw [compareAdjoint g (K.represents x) (L.represents i) hF
      (field_curv (connectionOf L) i) x ⟨K.covers x,hx⟩,hzero x (K.covers x),mul_zero,zero_mul]
  · exact fun hz => ⟨hd,L,fun i => ⟨_,field_curv (connectionOf L) i,hz i⟩⟩

end IndexGeometry.GEO12.YM.Bundle

namespace IndexGeometry.GEO12
open YM YM.Bundle Gauge

theorem bundleFirstVariation : Specs.IndexGeometry.GEO12.bundleFirstVariation := by
  intro M hm E h D hd g P
  let L := dataOf hd
  have hc := connectionOf L
  obtain ⟨⟨J,hj,rep,der⟩,crit⟩ := firstVariation hm (atlasOf L) g P L.A hc
  refine ⟨L,atlasOf L,rfl,rfl,hc,uniqueEnergy L g P hd,⟨J,hj,rep,?_⟩,crit.trans (equation L g hd).symm⟩
  intro a ha
  refine ⟨?_,der a ha⟩
  intro t
  let Dt := shift L _ (scaled ha t)
  have ht := shift_frames hd ha t
  let K : LocalData h Dt := ⟨L.patch,L.covers,L.frame,L.A + t • a,ht.2⟩
  exact ⟨Dt,ht,uniqueEnergy K g P ht.1⟩

end IndexGeometry.GEO12
end

noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set Manifold
namespace IndexGeometry.GEO12.YM.Bundle
open Gauge Geometry
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {E : SmoothBundle M ℂ} {h : E.Metric}
  {D : E.Connection} {U V : Set M} {s t : Sec E}

variable (e : UnitaryFrame h U) (f : UnitaryFrame h V) {b : EndField E}
    (hb : SkewOneForm h b)

def matrixLin (hb : SkewOneForm h b) (x : M) : Tangent M x →ₗ[ℝ] Mat E.rank where
  toFun v := Matrix.of fun i j => e.coord x (b x v (col e j x)) i
  map_add' u v := by
    ext i j
    simp only [Matrix.of_apply,hb.add, LinearMap.add_apply,map_add,Pi.add_apply,Matrix.add_apply]
  map_smul' t v := by
    ext i j
    simp only [Matrix.of_apply,hb.smul, LinearMap.smul_apply,map_smul,Pi.smul_apply]
    rfl

def matrixOne (hb : SkewOneForm h b) : Form M E.rank 1 :=
  fun x => AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1) (matrixLin e hb x)

lemma matrix_action (hb : SkewOneForm h b) (x : M) (v : Tangent M x) (s : E.fiber x) :
    e.coord x (b x v s) = part (matrixOne e hb) x v *ᵥ e.coord x s := by
  conv => lhs; rw [← reconstruct e x s,map_sum,map_sum]
  ext i : 1
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma matrix_potential (hb : SkewOneForm h b) : Potential U (matrixOne e hb) := by
  constructor
  · intro W o sub X hX i j
    exact coordS e o sub (hb.smooth _ o (X 0) (col e j) (hX 0)
      (restrict (e.smooth _) sub)) i
  intro x hx v
  ext i j
  have k := hb.skew x (v 0) (col e j x) (col e i x)
  rw [coord_h e hx, h.hermitian x _ (col e j x), coord_h e hx] at k
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans k)

lemma matrix_overlap (hb : SkewOneForm h b) (x : M) (hx : x ∈ U ∩ V)
    (v : Fin 1 → Tangent M x) :
    matrixOne f hb x v = (transition e f x)ᴴ * matrixOne e hb x v * transition e f x := by
  have eq : transition e f x * matrixOne f hb x v = matrixOne e hb x v * transition e f x := by
    ext i j
    rw [Matrix.mul_apply]
    exact (change_sum e f x (b x (v 0) (col f j x)) i).trans
      (congrFun (matrix_action e hb x (v 0) (col f j x)) i)
  rw [mul_assoc, ← eq, ← mul_assoc, ((changes e f).2 x hx).1,one_mul]

end IndexGeometry.GEO12.YM.Bundle

namespace IndexGeometry.GEO12
open YM YM.Bundle Gauge Geometry

theorem intrinsicVariation : Specs.IndexGeometry.GEO12.intrinsicVariation := by
  intro M E h D hd L B hp ht b hb
  have eq : B = atlasOf L := by
    cases B
    simp only [atlasOf] at hp ht ⊢
    subst_vars
    rfl
  subst B
  let a := fun i => matrixOne (L.frame i) hb
  have ha : Variation (atlasOf L) a :=
    ⟨fun i => matrix_potential _ hb,fun i j => matrix_overlap _ _ hb⟩
  refine ⟨a,ha,fun i x _ => matrix_action _ hb x,?_⟩
  intro t
  refine ⟨_,shift_frames hd ha t,?_⟩
  intro s x v
  change covD D s x v + @id (E.fiber x) (act L (t • a) s x v) = _
  congr 1
  apply ((L.frame x).coord x).injective
  rw [map_smul, matrix_action (L.frame x) hb x v (s x)]
  refine (act_coord (scaled ha t) x x (L.covers x) s v).trans ?_
  change (t • part (a x) x v) *ᵥ _ = _
  rw [Matrix.smul_mulVec, ← Complex.coe_smul]

end IndexGeometry.GEO12
end
