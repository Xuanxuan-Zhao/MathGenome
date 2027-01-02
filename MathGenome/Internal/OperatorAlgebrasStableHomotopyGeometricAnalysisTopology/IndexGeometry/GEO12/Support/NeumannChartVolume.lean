import Mathlib.LinearAlgebra.Matrix.Trace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannChartVolume
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.SecondTraceTransport

noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open ExpandedFA.Sobolev ExpandedFA.Distributions ExpandedFA.Sobolev.HalfSpace
open ExpandedFA.Sobolev.C1Extension ExpandedFA.Sobolev.C1Extension.Transport
open ExpandedFA.PartIV.SecondTraceFlat ExpandedFA.PartIV.SecondTraceTransport
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open scoped ENNReal ContDiff Topology

namespace IndexGeometry.GEO12.Neumann.Localization.Volume
set_option maxHeartbeats 800000
abbrev m (D : Opens X) := volume.restrict (D : Set X)
abbrev Home := OpenPartialHomeomorph X X
abbrev ix := HalfSpace.coordinateIndex (d := 4)
abbrev o := zeroIndex 4 1
abbrev Z {D : Opens X} (z : S D 2 2) := ⇑(z.val (zeroIndex 4 2))
abbrev G {D : Opens X} (z : S D 2 2) (i : I) := ⇑(z.val (normalIndex i))
abbrev T {D : Opens X} (z : S D 2 2) (i j : I) := ⇑(z.val (hidx i j))
variable {D L : Opens X} {f g : X → ℝ} {v w : I → X → ℝ}
def Jet (D : Opens X) (f : X → ℝ) (v : I → X → ℝ) :=
  ∃ u : S D 1 2, u.val o =ᵐ[m D] f ∧ ∀ i, u.val (ix i) =ᵐ[m D] v i

lemma Jet.unique (a : Jet D f v) (b : Jet D g w) (h : f =ᵐ[m D] g) (i : I) :
    v i =ᵐ[m D] w i := by
  obtain ⟨u,hu,du⟩ := a
  obtain ⟨t,ht,dt⟩ := b
  have he : u = t := sobolev_underlying_injective ℝ 4 D 1 2
    (Lp.ext (hu.trans (h.trans ht.symm)))
  subst t
  exact (du i).symm.trans (dt i)

lemma Jet.add (a : Jet D f v) (b : Jet D g w) :
    Jet D (fun x => f x + g x) (fun i x => v i x + w i x) := by
  obtain ⟨u,hu,du⟩ := a
  obtain ⟨t,ht,dt⟩ := b
  exact ⟨u+t, (Lp.coeFn_add _ _).trans (hu.add ht),
    fun i => (Lp.coeFn_add _ _).trans ((du i).add (dt i))⟩

lemma Jet.sum (a : I → X → ℝ) (b : I → I → X → ℝ) (h : ∀ i, Jet D (a i) (b i)) :
    Jet D (fun x => ∑ i, a i x) (fun j x => ∑ i, b i j x) := by
  choose u hu du using h
  have eq (α : DerivativeIndex 4 1) :
      (∑ i, u i).val α = ∑ i, (u i).val α := map_sum (evalOne α) u Finset.univ
  refine ⟨∑ i, u i, ?_, fun j => ?_⟩
  · rw [eq]
    apply (Lp.coeFn_fun_finsetSum _ _).trans
    filter_upwards [ae_all_iff.mpr hu] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  · rw [eq]
    apply (Lp.coeFn_fun_finsetSum _ _).trans
    filter_upwards [ae_all_iff.mpr (fun i => du i j)] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i

abbrev d (a : X → ℝ) (i : I) (x : X) := fderiv ℝ a x (coordinateVector i)
lemma Jet.mul (h : Jet D f v) (a : X → ℝ) (ha : ContDiffOn ℝ 1 a D)
    (B : ℝ) (hb : ∀ x ∈ D, ‖a x‖ ≤ B) (hd : ∀ i x, x ∈ D → ‖d a i x‖ ≤ B) :
    Jet D (fun x => a x * f x) (fun i x => a x * v i x + d a i x * f x) := by
  obtain ⟨u,hu,du⟩ := h
  refine ⟨localC1Multiply a ha B hb hd (by norm_num) u, ?_, fun i => ?_⟩
  · apply (localProductJet_zero_coe a ha B hb hd u).trans
    filter_upwards [hu] with x hx using congrArg (a x * ·) hx
  · apply (localProductJet_coordinate_coe a ha B hb hd u i).trans
    filter_upwards [hu, du i] with x hx hi
    exact congrArg₂ (· + ·) (congrArg (a x * ·) hi) (congrArg (d a i x * ·) hx)

lemma jetZ (z : S D 2 2) : Jet D (Z z) (G z) := by
  refine ⟨orderOnePart z, EventuallyEq.rfl, fun i => ?_⟩
  have hi : orderOneToTwo (ix i) = normalIndex i := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    simp [normalIndex, orderOneToTwo, ix, HalfSpace.coordinateIndex, boundedIndex,
      natIndex, Pi.single_apply, apply_ite]
  rw [orderOnePart_apply,hi]

lemma jetG (z : S D 2 2) (i : I) : Jet D (G z i) (T z i) := by
  refine ⟨derivativePart i z, ?_, fun _ => EventuallyEq.rfl⟩
  change z.val (derivativePartIndex i (zeroIndex 4 1)) =ᵐ[m D] _
  rw [derivativePartIndex_zero]

variable {B δ J : ℝ} {Φ : Home}
lemma Jet.restrict (h : Jet D f v) (hle : L ≤ D) : Jet L f v := by
  obtain ⟨u,hu,du⟩ := h
  have hm : m L ≤ m D := Measure.restrict_mono hle le_rfl
  exact ⟨restrictSobolev hle u, (restrictSobolev_coe hle u o).trans
    (hu.filter_mono (ae_mono hm)), fun i => (restrictSobolev_coe hle u (ix i)).trans
    ((du i).filter_mono (ae_mono hm))⟩

abbrev pull (Φ : Home) (v : I → X → ℝ) (i : I) (x : X) :=
  ∑ k, chartCoefficient Φ i k x * v k (Φ x)

lemma Jet.comp (h : Jet D f v) (a : Bounds Φ Φ.source B) (b : Bounds Φ.symm Φ.target B)
    (hb : 0 ≤ B) : Jet (chartPreimage Φ D) (f ∘ Φ) (pull Φ v) := by
  obtain ⟨J,hJ,det⟩ := exists_det_bound_of_norm_bound (E := X) B
  have hd := fun y hy => det _ (b.first y hy)
  have ha : ContDiffOn ℝ 1 Φ Φ.source := a.reg.of_le (by norm_num)
  have hi : ContDiffOn ℝ 1 Φ.symm Φ.target := b.reg.of_le (by norm_num)
  obtain ⟨u,hu,du⟩ := h.restrict (show chartTarget Φ D ≤ D from inter_subset_left)
  refine ⟨chartSobolevPull Φ ha hi B a.first hb J hd hJ D b.bounded u,
    chartSobolevPull_coe Φ ha hi B a.first hb J hd hJ D b.bounded u f hu.symm, fun i => ?_⟩
  apply (chartSobolevPull_coordinate_coe Φ ha hi B a.first hb J hd hJ D b.bounded u i).trans
  have he := Measure.absolutelyContinuous_of_le_smul (chart_map_measure_le Φ hi J hd D)
  filter_upwards [ae_of_ae_map (chart_aemeasurable Φ D) (he.ae_le (ae_all_iff.mpr du))] with x hx
  exact Finset.sum_congr rfl fun k _ => congrArg (chartCoefficient Φ i k x * ·) (hx k)

lemma first (a : Bounds Φ Φ.source B) (i k : I) (x) (hx : x ∈ Φ.source) :
    ‖chartCoefficient Φ i k x‖ ≤ B := by
  exact (norm_le_pi_norm (fderiv ℝ Φ x (coordinateVector i)) k).trans
    ((ContinuousLinearMap.le_opNorm _ _).trans (by
      simpa only [coordinateVector, Pi.norm_single, norm_one, mul_one] using a.first x hx))

lemma second (a : Bounds Φ Φ.source B) (i k j : I) (x) (hx : x ∈ Φ.source) :
    ‖d (chartCoefficient Φ i k) j x‖ ≤ B := by
  have ha := ((a.reg.fderiv_of_isOpen Φ.open_source (m := 1) (by norm_num)).differentiableOn_one
    x hx).differentiableAt (Φ.open_source.mem_nhds hx)
  let P : X →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have he := P.hasFDerivAt.comp x (ha.hasFDerivAt.clm_apply
    (hasFDerivAt_const (coordinateVector i) x))
  have eq : d (chartCoefficient Φ i k) j x =
      fderiv ℝ (fderiv ℝ Φ) x (coordinateVector j) (coordinateVector i) k := by
    unfold d
    rw [show fderiv ℝ (chartCoefficient Φ i k) x = _ from he.fderiv]
    simp [P]
  rw [eq]
  have h := a.second x hx
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h
  apply (norm_le_pi_norm _ k).trans
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  simp only [coordinateVector, Pi.norm_single, norm_one, mul_one]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa only [Pi.norm_single, norm_one, mul_one] using h)

abbrev A (Φ : Home) (D : Opens X) := chartPreimage Φ D
variable {b : Bool} {c : Cometric} {χ : X → ℝ} {U : Set X}
lemma side (h : Patch b c δ B χ U Φ) (y : X) :
    y ∈ A Φ.symm ball ↔ y ∈ Φ.target ∧ y ∈ Ω b := by
  refine and_congr_right fun hy => ?_
  change Φ.symm y ∈ (ball : Set X) ↔ y ∈ Ω b
  simpa only [Φ.right_inv hy] using h.side _ (Φ.map_target hy)

lemma build (h : Patch b c δ B χ U Φ) (z : S ball 2 2) :
    ∃ u : S (Ω b) 2 2, Localized b χ Φ z u ∧
      ∀ i j, ∀ᵐ y ∂ν b, y ∉ Φ.target → T u i j y = 0 := by
  let D := A Φ.symm ball
  have hle : D ≤ Ω b := fun y hy => ((side h y).mp hy).2
  obtain ⟨J,hJ,det⟩ := exists_det_bound_of_norm_bound (E := X) B
  have hd := fun y hy => det _ (h.forward.first y hy)
  have hb := zero_le_one.trans h.one_le
  have hi : ContDiffOn ℝ 1 Φ Φ.source := h.forward.reg.of_le (by norm_num)
  let r := restrictSobolev (show chartTarget Φ.symm ball ≤ ball from inter_subset_left) z
  let w : S D 2 2 := boundedChartPullTwo Φ.symm h.inverse.reg hi B hb h.inverse.first
    (second (Φ := Φ.symm) h.inverse) J hd hJ ball h.forward.bounded (by norm_num) r
  have hw : Z w =ᵐ[m D] Z z ∘ Φ.symm :=
    boundedChartPullTwo_coe Φ.symm h.inverse.reg hi B hb h.inverse.first
      (second (Φ := Φ.symm) h.inverse) J hd hJ ball h.forward.bounded (by norm_num) r _
        (restrictSobolev_coe inter_subset_left z _).symm
  let K := (Ω b : Set X) ∩ tsupport χ
  have hk : IsClosed (K ∪ (Ω b : Set X)ᶜ) := by
    convert (isClosed_tsupport χ).union (Ω b).isOpen.isClosed_compl using 1
    ext y
    simp only [K, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  have hs : K ⊆ D := fun y hy => (side h y).mpr ⟨h.support hy.2,hy.1⟩
  obtain ⟨C,hC,h0,h1,h2⟩ := compact_second_bounds χ h.smooth h.compact
  let v := multiplyTwo χ h.smooth C hC h0 h1 h2 w
  have hv : Z v =ᵐ[m D] fun y => χ y * Z z (Φ.symm y) := by
    apply (multiplyTwo_coe χ h.smooth C hC h0 h1 h2 w).trans
    filter_upwards [hw] with y hy using congrArg (χ y * ·) hy
  have hsupp := multiplyTwo_supported χ h.smooth C hC h0 h1 h2 K
    (show (D : Set X) ∩ tsupport χ ⊆ K from fun y hy => ⟨hle hy.1,hy.2⟩) w
  obtain ⟨u,hu,_⟩ := supported_recovery ℝ 4 D (Ω b) hle K hk hs 2 v hsupp
  refine ⟨u, ?_, fun i j => ?_⟩
  · apply (hu _).trans
    have he := ((ae_eq_restrict_iff_indicator_ae_eq D.isOpen.measurableSet).mp hv).filter_mono
      (ae_mono (Measure.restrict_le_self (s := (Ω b : Set X))))
    apply he.trans
    filter_upwards [ae_restrict_mem (Ω b).isOpen.measurableSet] with y hy
    by_cases ht : y ∈ Φ.target
    · rw [indicator_of_mem ((side h y).mpr ⟨ht,hy⟩),indicator_of_mem ht]
    · rw [indicator_of_notMem (show y ∉ D from fun e => ht e.1),indicator_of_notMem ht]
  · filter_upwards [hu (hidx i j)] with y hy ht
    exact hy.trans (indicator_of_notMem (show y ∉ D from fun e => ht e.1) _)

abbrev M := Matrix I I ℝ
def jac (Φ : Home) (x : X) : M := Matrix.of fun i k => chartCoefficient Φ i k x
def hes {D : Opens X} (z : S D 2 2) (x : X) : M := Matrix.of fun i j => T z i j x
def push (P H : M) : M := P * H * P.transpose
lemma push_eq (P H : M) (i j : I) :
    push P H i j = ∑ k, P i k * ∑ l, P j l * H k l := by
  simp only [push, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

def lower (χ : X → ℝ) (Ψ : Home) (z : S ball 2 2) (y : X) : M :=
  Matrix.of fun i j =>
    χ y * (∑ k, d (chartCoefficient Ψ i k) j y * G z k (Ψ y)) +
    d χ j y * pull Ψ (G z) i y +
    (d χ i y * pull Ψ (G z) j y + d (d χ i) j y * Z z (Ψ y))

lemma chain (h : Patch b c δ B χ U Φ) (z : S ball 2 2) (u : S (Ω b) 2 2)
    (hu : Localized b χ Φ z u) :
    ∀ᵐ y ∂m (A Φ.symm ball), hes u y =
      χ y • push (jac Φ.symm y) (hes z (Φ.symm y)) + lower χ Φ.symm z y := by
  let D := A Φ.symm ball
  have hle : D ≤ Ω b := fun y hy => ((side h y).mp hy).2
  have hv : Z u =ᵐ[m D] fun y => χ y * Z z (Φ.symm y) := by
    filter_upwards [hu.filter_mono (ae_mono (Measure.restrict_mono hle le_rfl)),
      ae_restrict_mem D.isOpen.measurableSet] with y hy hd
    exact hy.trans (indicator_of_mem hd.1 _)
  have hb := zero_le_one.trans h.one_le
  have j0 := (jetZ z).comp (Φ := Φ.symm) h.inverse h.forward hb
  have j1 := fun i => (jetG z i).comp (Φ := Φ.symm) h.inverse h.forward hb
  have j2 (i : I) := Jet.sum _ _ (fun k => (j1 k).mul (chartCoefficient Φ.symm i k)
    ((chartCoefficient_c1 Φ.symm h.inverse.reg i k).mono inter_subset_left) B
    (fun x hx => first (Φ := Φ.symm) h.inverse i k x hx.1)
    (fun j x hx => second (Φ := Φ.symm) h.inverse i k j x hx.1))
  obtain ⟨C,hC,h0,h1,h2⟩ := compact_second_bounds χ h.smooth h.compact
  have hc : ContDiffOn ℝ 1 χ D := (h.smooth.of_le (by simp)).contDiffOn
  have hj (i : I) := ((jetZ u).restrict hle).unique (j0.mul χ hc C
    (fun x _ => h0 x) (fun k x _ => h1 k x)) hv i
  have hk (i j : I) := ((jetG u i).restrict hle).unique
    (((j2 i).mul χ hc C (fun x _ => h0 x) (fun k x _ => h1 k x)).add
      (j0.mul (d χ i) ((Smoothing.partialFunction_contDiff [i] χ h.smooth).of_le
        (by simp)).contDiffOn C (fun x _ => h1 i x) (fun k x _ => h2 i k x))) (hj i) j
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hk i)] with y hy
  ext i j
  apply (hy i j).trans
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, push_eq, lower, jac, hes,
    Matrix.of_apply, pull, Function.comp_apply, Finset.sum_add_distrib]
  ring

lemma jac_inv (h : Patch b c δ B χ U Φ) (x : X) (hx : x ∈ Φ.source) :
    jac Φ x * jac Φ.symm (Φ x) = 1 := by
  have ha := ((h.forward.reg.differentiableOn (by norm_num)) x hx).differentiableAt
    (Φ.open_source.mem_nhds hx)
  have hb := ((h.inverse.reg.differentiableOn (by norm_num)) _ (Φ.map_source hx)).differentiableAt
    (Φ.open_target.mem_nhds (Φ.map_source hx))
  have he : Φ.symm ∘ Φ =ᶠ[𝓝 x] id := (Φ.open_source.eventually_mem hx).mono fun t ht =>
    Φ.left_inv ht
  have hi := (hb.hasFDerivAt.comp x ha.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq he)
  ext i j
  have eq (v : X) : v = ∑ k, v k • coordinateVector k := by
    ext l
    simp [Finset.sum_apply,coordinateVector,Pi.single_apply]
  have ho := DFunLike.congr_fun hi (coordinateVector i)
  change fderiv ℝ Φ.symm (Φ x) (fderiv ℝ Φ x (coordinateVector i)) = coordinateVector i at ho
  rw [eq (fderiv ℝ Φ x (coordinateVector i)),map_sum] at ho
  have ht := congrFun ho j
  simpa [Matrix.mul_apply,jac,chartCoefficient,Finset.sum_apply,Matrix.one_apply,
    coordinateVector,Pi.single_apply,eq_comm] using ht

lemma reverse_push (P Q H W E : M) (r : ℝ) (h : P * Q = 1)
    (he : H = r • push Q W + E) : push P H = r • W + push P E := by
  have hx : Q.transpose * P.transpose = 1 := by rw [← Matrix.transpose_mul,h,Matrix.transpose_one]
  unfold push at *
  rw [he, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc P,
    ← Matrix.mul_assoc P, h, one_mul, Matrix.mul_assoc W, hx, mul_one]

def mat (c : Cometric) (x : X) : M := Matrix.of fun i j => density c x * c i j x
lemma transformed (h : Patch b c δ B χ U Φ) (x) (hx : x ∈ Φ.source ∩ (ball : Set X))
    (i j : I) : |(push (jac Φ x).transpose (mat c x) - 1) i j| ≤ δ := by
  rw [Matrix.sub_apply, Matrix.one_apply, push_eq]
  convert h.close x hx i j using 3
  unfold pairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    simp only [mat, jac, Matrix.transpose_apply, Matrix.of_apply, row, chartCoefficient]
    ring

lemma trace_push (P W H : M) :
    Matrix.trace (push P.transpose W * H) = Matrix.trace (W * push P H) := by
  unfold push
  rw [Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

abbrev K := I × I
def mass (H : M) := ∑ k : K, |H k.1 k.2|
lemma mass_nonneg (H : M) : 0 ≤ mass H := Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma mass_le (H : M) (i j : I) : |H i j| ≤ mass H :=
  Finset.single_le_sum (f := fun k : K => |H k.1 k.2|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (i,j))

lemma tr_bound (W H : M) (h : ∀ i j, |W i j| ≤ B) :
    |Matrix.trace (W * H)| ≤ B * mass H := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mass, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact h j i

lemma four (f : I → ℝ) (r : ℝ) (h : ∀ i, |f i| ≤ r) : |∑ i, f i| ≤ 4 * r := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans (by simp [I])

lemma prod_le {s t r q : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ q) : |s*t| ≤ r*q := by
  rw [abs_mul]
  exact mul_le_mul hs ht (abs_nonneg _) ((abs_nonneg _).trans hs)

lemma push_bound (P H : M) (r : ℝ) (hp : ∀ i j, |P i j| ≤ B) (hh : ∀ i j, |H i j| ≤ r)
    (i j : I) : |push P H i j| ≤ 16 * B^2 * r := by
  rw [push_eq, show 16 * B^2 * r = 4 * (B * (4 * (B*r))) by ring]
  exact four _ _ fun k => prod_le (hp i k) (four _ _ fun l => prod_le (hp j l) (hh k l))


def data (z : S ball 2 2) (f : X → ℝ) (x : X) :=
  |f x| + |Z z x| + ∑ k, |G z k x|

lemma data_bounds (z : S ball 2 2) (f : X → ℝ) (x : X) :
    0 ≤ data z f x ∧ |f x| ≤ data z f x ∧ |Z z x| ≤ data z f x ∧
    ∀ k, |G z k x| ≤ data z f x := by
  unfold data
  have h : 0 ≤ ∑ k, |G z k x| := by positivity
  refine ⟨by positivity, by linarith [abs_nonneg (Z z x)], by linarith [abs_nonneg (f x)], ?_⟩
  intro k
  exact (Finset.single_le_sum (f := fun l => |G z l x|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ k)).trans (le_add_of_nonneg_left (by positivity))

def cost (B C : ℝ) := 12*C*B+C
structure Cut (χ : X → ℝ) (C : ℝ) : Prop where
  val : ∀ y, |χ y| ≤ C
  grad : ∀ i y, |d χ i y| ≤ C
  hess : ∀ i j y, |d (d χ i) j y| ≤ C

variable {C : ℝ}
lemma lower_bound (h : Patch b c δ B χ U Φ) (hc : Cut χ C)
    (z : S ball 2 2) (f : X → ℝ) (y : X) (hy : y ∈ Φ.target) (i j : I) :
    |lower χ Φ.symm z y i j| ≤ cost B C * data z f (Φ.symm y) := by
  obtain ⟨_,_,hz,hg⟩ := data_bounds z f (Φ.symm y)
  have hp (l : I) : |pull Φ.symm (G z) l y| ≤ 4 * (B * data z f (Φ.symm y)) :=
    four _ _ fun k => prod_le (by simpa only [Real.norm_eq_abs] using first (Φ := Φ.symm) h.inverse l k y hy) (hg k)
  have ht : |∑ k, d (chartCoefficient Φ.symm i k) j y * G z k (Φ.symm y)| ≤
      4 * (B * data z f (Φ.symm y)) :=
    four _ _ fun k => prod_le (by simpa only [Real.norm_eq_abs] using second (Φ := Φ.symm) h.inverse i k j y hy) (hg k)
  unfold lower
  rw [Matrix.of_apply]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add (prod_le (hc.val y) ht)
    (prod_le (hc.grad j y) (hp i)))) ((abs_add_le _ _).trans
      (add_le_add (prod_le (hc.grad i y) (hp j)) (prod_le (hc.hess i j y) hz)))).trans
  unfold cost
  exact le_of_eq (by ring)

def loss (B C : ℝ) := 16*B^2*cost B C
def sourceCost (B C : ℝ) := C + 16*B*loss B C

lemma physical (h : Patch b c δ B χ U Φ) (hc : Cut χ C)
    (z : S ball 2 2) (u : S (Ω b) 2 2) (f : X → ℝ) (x : X) (hx : x ∈ Φ.source)
    (he : hes u (Φ x) = χ (Φ x) • push (jac Φ.symm (Φ x)) (hes z x) + lower χ Φ.symm z (Φ x)) :
    ∃ E : M, push (jac Φ x) (hes u (Φ x)) = χ (Φ x) • hes z x + E ∧
      ∀ i j, |E i j| ≤ loss B C * data z f x := by
  refine ⟨_,reverse_push _ _ _ _ _ _ (jac_inv h x hx) he, fun i j => ?_⟩
  unfold loss
  rw [mul_assoc]
  apply push_bound
  · intro k l
    simpa only [Real.norm_eq_abs,jac,Matrix.of_apply] using first h.forward k l x hx
  · intro k l
    simpa only [Φ.left_inv hx] using lower_bound h hc z f (Φ x) (Φ.map_source hx) k l

lemma residual_bound (h : Patch b c δ B χ U Φ) (hc : Cut χ C)
    (z : S ball 2 2) (u : S (Ω b) 2 2) (f : X → ℝ) (x : X)
    (hx : x ∈ Φ.source ∩ (ball : Set X)) (hf : -Matrix.trace (mat c x * hes z x) = f x)
    (he : hes u (Φ x) = χ (Φ x) • push (jac Φ.symm (Φ x)) (hes z x) + lower χ Φ.symm z (Φ x)) :
    |-(hes u (Φ x)).trace| ≤ δ * mass (hes u (Φ x)) + sourceCost B C * data z f x := by
  obtain ⟨E,hE,e⟩ := physical h hc z u f x hx.1 he
  have hb := tr_bound _ (hes u (Φ x)) (transformed h x hx)
  rw [sub_mul,one_mul,Matrix.trace_sub,trace_push,hE,mul_add,Matrix.trace_add,
    mul_smul_comm,Matrix.trace_smul,smul_eq_mul] at hb
  have ht := tr_bound (mat c x) E (h.coeff x hx)
  have hm : mass E ≤ 16 * (loss B C * data z f x) := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun k : K => fun _ => e k.1 k.2)).trans
    simp [K,I]
  have htr := ht.trans (mul_le_mul_of_nonneg_left hm (zero_le_one.trans h.one_le))
  have hz := prod_le (hc.val (Φ x)) (data_bounds z f x).2.1
  rw [← hf,mul_neg,abs_neg] at hz
  unfold sourceCost
  rw [abs_le] at hb htr hz ⊢
  constructor <;> linarith

/-- Patch controls the entries pointwise only. Select a measurable perturbation
using the trace and the sum of absolute Hessian entries. -/
def scale (δ : ℝ) (H : M) := max (-δ) (min δ (-H.trace / mass H))
def entry (δ : ℝ) (H : M) (k : K) :=
  if 0 ≤ H k.1 k.2 then scale δ H else -scale δ H
def rem (δ : ℝ) (H : M) := -H.trace - scale δ H * mass H

lemma entry_le (hd : 0 ≤ δ) (H : M) (k : K) : |entry δ H k| ≤ δ := by
  have hs : |scale δ H| ≤ δ :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  unfold entry
  split <;> simpa using hs

lemma rem_eq (δ : ℝ) (H : M) :
    -H.trace - ∑ k : K, entry δ H k * H k.1 k.2 = rem δ H := by
  unfold rem mass
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold entry
  split
  · rename_i hk
    rw [abs_of_nonneg hk]
  · rename_i hk
    rw [abs_of_neg (lt_of_not_ge hk),neg_mul,mul_neg]

lemma rem_le (hd : 0 ≤ δ) (H : M) {r : ℝ} (hr : 0 ≤ r)
    (h : |-H.trace| ≤ δ * mass H + r) : |rem δ H| ≤ r := by
  unfold rem scale
  rcases (mass_nonneg H).eq_or_lt with hm | hm
  · simpa [← hm] using h
  rw [abs_le] at h ⊢
  rcases le_total δ (-H.trace / mass H) with ht | ht
  · rw [min_eq_left ht,max_eq_right (neg_le_self hd)]
    rw [le_div_iff₀ hm] at ht
    constructor <;> linarith
  rw [min_eq_right ht]
  rcases le_total (-H.trace / mass H) (-δ) with hl | hl
  · rw [max_eq_left hl]
    rw [div_le_iff₀ hm] at hl
    constructor <;> linarith
  rw [max_eq_right hl,div_mul_cancel₀ _ hm.ne',sub_self]
  exact ⟨neg_nonpos.mpr hr,hr⟩

lemma measurable_hes (u : S D 2 2) (i j : I) : Measurable (fun y => hes u y i j) :=
  (Lp.stronglyMeasurable _).measurable

lemma measurable_mass (u : S D 2 2) : Measurable (fun y => mass (hes u y)) :=
  Finset.measurable_fun_sum _ fun k _ => by simpa only [Real.norm_eq_abs] using (measurable_hes u k.1 k.2).norm

lemma measurable_trace (u : S D 2 2) : Measurable (fun y => (hes u y).trace) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_hes u i i

lemma measurable_scale (δ : ℝ) (u : S D 2 2) : Measurable (fun y => scale δ (hes u y)) :=
  measurable_const.max (measurable_const.min ((measurable_trace u).neg.div (measurable_mass u)))

lemma measurable_entry (δ : ℝ) (u : S D 2 2) (k : K) :
    Measurable (fun y => entry δ (hes u y) k) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_hes u k.1 k.2))
    (measurable_scale δ u) (measurable_scale δ u).neg

lemma measurable_rem (δ : ℝ) (u : S D 2 2) : Measurable (fun y => rem δ (hes u y)) :=
  (measurable_trace u).neg.sub ((measurable_scale δ u).mul (measurable_mass u))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ : Measure X} {R H : ℝ}
def Bound (ρ : Measure X) (p : ℝ≥0∞) (f : X → ℝ) (R : ℝ) :=
  eLpNorm f p ρ ≤ ENNReal.ofReal R

lemma Bound.add (hf : Bound ρ p f R) (hg : Bound ρ p g H) (hr : 0 ≤ R) (hh : 0 ≤ H) :
    Bound ρ p (fun x => f x + g x) (R+H) := by
  unfold Bound
  rw [ENNReal.ofReal_add hr hh]
  exact (eLpNorm_add_le (f := f) (g := g) Fact.out).trans (add_le_add hf hg)

omit [Fact (1 ≤ p)] in
lemma Bound.abs (hf : Bound ρ p f R) (hm : Measurable f) :
    Bound ρ p (fun x => |f x|) R := by
  unfold Bound
  simpa only [Real.norm_eq_abs] using
    (eLpNorm_norm (p := p) f hm.aestronglyMeasurable).le.trans hf

lemma Bound.sum {ι : Type} [Fintype ι] (f : ι → X → ℝ) (hf : ∀ i, Bound ρ p (f i) R) :
    Bound ρ p (fun x => ∑ i, f i x) (Fintype.card ι * R) := by
  unfold Bound
  rw [show (fun x => ∑ i, f i x) = ∑ i, f i from by ext; simp]
  apply (eLpNorm_sum_le Fact.out).trans
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i).trans
  simp [ENNReal.ofReal_mul]

omit [Fact (1 ≤ p)] in
lemma Bound.mono (hg : Bound ρ p g R) (hc : 0 ≤ C) (hf : Measurable f)
    (h : ∀ᵐ x ∂ρ, |f x| ≤ C * g x) : Bound ρ p f (C*R) := by
  unfold Bound
  rw [ENNReal.ofReal_mul hc]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable
    (g := g) (c := C) ?_ p).trans (mul_le_mul_right hg _)
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact hx.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc)

omit [Fact (1 ≤ p)] in
lemma Bound.realize (hf : Bound ρ p f R) (hr : 0 ≤ R) :
    ∃ u : Lp ℝ p ρ, ‖u‖ ≤ R ∧ ⇑u =ᵐ[ρ] f := by
  have h : MemLp f p ρ := lt_of_le_of_lt hf ENNReal.ofReal_lt_top
  refine ⟨h.toLp f,?_,h.coeFn_toLp⟩
  rw [Lp.norm_def,eLpNorm_congr_ae h.coeFn_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq (ENNReal.toReal_ofReal hr)

omit [Fact (1 ≤ p)] in
lemma data_meas (z : S ball 2 2) (f : Lp ℝ p μ) : Measurable (data z f) := by
  unfold data
  simp only [← Real.norm_eq_abs]
  exact ((Lp.stronglyMeasurable f).measurable.norm.add
    (Lp.stronglyMeasurable _).measurable.norm).add
      (Finset.measurable_fun_sum _ fun i _ => (Lp.stronglyMeasurable _).measurable.norm)

lemma data_norm (z : S ball 2 2) (f : Lp ℝ p μ) (hr : 0 ≤ R) (hf : ‖f‖ ≤ R)
    (hz : ∀ α, (∑ j, natIndex α j) ≤ 1 → Bound μ p (z.val α) R) :
    Bound μ p (data z f) (6*R) := by
  have h0 : Bound μ p f R := by
    simpa only [Bound,ofReal_norm,Lp.enorm_def] using ENNReal.ofReal_le_ofReal hf
  have h1 := hz (zeroIndex 4 2) (by simp [natIndex,zeroIndex])
  have h2 (i : I) := hz (normalIndex i) (by simp [natIndex,normalIndex,apply_ite])
  have hs := Bound.sum (fun i x => |G z i x|) (fun i =>
    (h2 i).abs (Lp.stronglyMeasurable _).measurable)
  rw [show 6*R = (R+R)+(Fintype.card I : ℝ)*R by simp [I]; ring]
  exact ((h0.abs (Lp.stronglyMeasurable _).measurable).add
    (h1.abs (Lp.stronglyMeasurable _).measurable) hr hr).add hs (by positivity) (by positivity)

lemma mass_norm (u : S D 2 2)
    (hu : ∀ α, (∑ j, natIndex α j) = 2 → Bound (m D) p (u.val α) H) :
    Bound (m D) p (fun y => mass (hes u y)) (16*H) := by
  have ht (i j : I) := hu (hidx i j) (by
    rw [hidx, natIndex_derivativePartIndex]
    simp [HalfSpace.coordinateIndex,natIndex_boundedIndex,Pi.single_apply,Finset.sum_add_distrib])
  rw [show (16 : ℝ) = Fintype.card K by simp [K,I]]
  exact Bound.sum (fun k : K => fun y => |T u k.1 k.2 y|)
    (fun k => (ht k.1 k.2).abs (Lp.stronglyMeasurable _).measurable)

def Det (B J : ℝ) := ∀ P : X →L[ℝ] X, ‖P‖ ≤ B → |P.det| ≤ J

lemma map_le (a : Bounds Φ.symm Φ.target B) (hj : Det B J) (D : Opens X) :
    (m (A Φ D)).map Φ ≤ ENNReal.ofReal J • m D :=
  (chart_map_measure_le Φ (a.reg.of_le (by norm_num)) J (fun y hy => hj _ (a.first y hy)) D).trans
    (by
      apply Measure.le_iff.mpr
      intro s hs
      rw [Measure.smul_apply,Measure.smul_apply]
      exact mul_le_mul_right (Measure.restrict_mono inter_subset_left le_rfl s) _)

lemma transfer (a : Bounds Φ.symm Φ.target B) (hj : Det B J) {P : X → Prop}
    (h : ∀ᵐ x ∂m D, P x) : ∀ᵐ y ∂m (A Φ D), P (Φ y) :=
  ae_of_ae_map (chart_aemeasurable Φ D)
    ((Measure.absolutelyContinuous_of_le_smul (map_le a hj D)).ae_le h)

lemma Bound.pull (hf : Bound (m D) p f R) (hm : Measurable f)
    (a : Bounds Φ.symm Φ.target B) (hj : Det B J) (hJ : 1 ≤ J) :
    Bound (m (A Φ D)) p (f ∘ Φ) (J*R) := by
  unfold Bound
  rw [← eLpNorm_map_measure hm.aestronglyMeasurable (chart_aemeasurable Φ D),
    ENNReal.ofReal_mul (zero_le_one.trans hJ)]
  apply (eLpNorm_le_of_measure_le_smul (map_le a hj D)).trans
  have hp : 1 / p ≤ (1 : ℝ≥0∞) := by
    simpa only [one_div, inv_one] using ENNReal.inv_le_inv.mpr (Fact.out : 1 ≤ p)
  have ht : (1 / p).toReal ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top hp).trans_eq (by simp)
  have he : 1 ≤ ENNReal.ofReal J := by simpa using ENNReal.ofReal_le_ofReal hJ
  exact mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le he ht).trans_eq
    (ENNReal.rpow_one _)) hf

lemma measure_side (h : Patch b c δ B χ U Φ) :
    m (A Φ.symm ball) = (ν b).restrict Φ.target := by
  rw [ν,Measure.restrict_restrict Φ.open_target.measurableSet]
  exact congrArg (volume.restrict ·) (Set.ext (side h))

lemma rem_norm (h : Patch b c δ B χ U Φ) (hd : 0 ≤ δ) (hj : Det B J) (hJ : 1 ≤ J)
    (hc : Cut χ C) (hs : 0 ≤ sourceCost B C)
    (z : S ball 2 2) (u : S (Ω b) 2 2) (f : Lp ℝ p μ)
    (hz : Bound μ p (data z f) (6*R))
    (hf : ∀ᵐ x ∂μ, -Matrix.trace (mat c x * hes z x) = f x)
    (hu : Localized b χ Φ z u)
    (ho : ∀ i j, ∀ᵐ y ∂ν b, y ∉ Φ.target → T u i j y = 0) :
    Bound (ν b) p (fun y => rem δ (hes u y)) (sourceCost B C * (J * (6*R))) := by
  have ht := Bound.pull (D := ball) (Φ := Φ.symm) hz (data_meas z f) h.forward hj hJ
  have hr : Bound (m (A Φ.symm ball)) p (fun y => rem δ (hes u y))
      (sourceCost B C * (J * (6*R))) := by
    apply ht.mono hs (measurable_rem δ u)
    filter_upwards [chain h z u hu,transfer (Φ := Φ.symm) (D := ball) h.forward hj hf,
      ae_restrict_mem (A Φ.symm ball).isOpen.measurableSet] with y he hx hy
    apply rem_le hd _ (mul_nonneg hs (data_bounds z f _).1)
    have htarg : y ∈ Φ.target := hy.1
    have hyx : Φ.symm y ∈ Φ.source ∩ (ball : Set X) := ⟨Φ.map_target htarg,hy.2⟩
    have hb := residual_bound h hc z u f (Φ.symm y) hyx hx (by rw [Φ.right_inv htarg]; exact he)
    rw [Φ.right_inv htarg] at hb
    exact hb
  rw [measure_side h] at hr
  have he : (fun y => rem δ (hes u y)) =ᵐ[ν b]
      Φ.target.indicator (fun y => rem δ (hes u y)) := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (ho i)] with y hy
    by_cases ht : y ∈ Φ.target
    · rw [indicator_of_mem ht]
    have hz : hes u y = 0 := Matrix.ext fun i j => hy i j ht
    rw [indicator_of_notMem ht,hz]
    simp [rem,mass]
  unfold Bound
  rw [eLpNorm_congr_ae he,eLpNorm_indicator_eq_eLpNorm_restrict Φ.open_target.measurableSet.nullMeasurableSet]
  exact hr

omit [Fact (1 ≤ p)] in
lemma witnesses (hd : 0 ≤ δ) (u : S D 2 2) (hr : 0 ≤ R)
    (h : Bound (m D) p (fun y => rem δ (hes u y)) R) :
    ∃ (e : K → Lp ℝ ∞ (m D)) (F : Lp ℝ p (m D)), (∀ k, ‖e k‖ ≤ δ) ∧ ‖F‖ ≤ R ∧
      ∀ᵐ y ∂m D, -(∑ j, T u j j y) - ∑ k : K, e k y * T u k.1 k.2 y = F y := by
  have he (k : K) : Bound (m D) ∞ (fun y => entry δ (hes u y) k) δ := by
    unfold Bound
    rw [eLpNorm_exponent_top (measurable_entry δ u k).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact entry_le hd _ _
  choose e he1 he2 using fun k => (he k).realize hd
  obtain ⟨F,hF,hF'⟩ := h.realize hr
  refine ⟨e,F,he1,hF,?_⟩
  filter_upwards [ae_all_iff.mpr he2,hF'] with y hy hy'
  rw [hy',← rem_eq]
  exact congrArg (fun s => -(hes u y).trace - s) (Finset.sum_congr rfl fun k _ =>
    congrArg (· * T u k.1 k.2 y) (hy k))

lemma second_index (α : DerivativeIndex 4 2) (ha : (∑ j, natIndex α j) = 2) :
    ∃ j k, α = hidx j k := by
  have hl : (multiIndexWord (natIndex α)).length = 2 := by rw [multiIndexWord_length,ha]
  have hw : ∃ i j, multiIndexWord (natIndex α) = [i,j] := by
    generalize multiIndexWord (natIndex α) = l at *
    rcases l with _|⟨i,_|⟨j,_|⟨k,t⟩⟩⟩ <;> simp_all
  obtain ⟨i,j,hij⟩ := hw
  refine ⟨i,j,Subtype.ext ?_⟩
  funext t
  apply Fin.ext
  change natIndex α t = natIndex (hidx i j) t
  rw [← multiIndexWord_count (natIndex α) t,hij,hidx,natIndex_derivativePartIndex]
  simp only [List.count_cons,List.count_nil,HalfSpace.coordinateIndex,natIndex_boundedIndex,
    Pi.add_apply,Pi.single_apply,beq_iff_eq,zero_add]
  split_ifs <;> omega

def recCost (B C : ℝ) := 16*B^2 + loss B C
lemma recover (h : Patch b c δ B χ U Φ) (hj : Det B J) (hJ : 1 ≤ J)
    (hc : Cut χ C) (hl : 0 ≤ loss B C) (hr : 0 ≤ R) (hh : 0 ≤ H)
    (z : S ball 2 2) (u : S (Ω b) 2 2) (f : Lp ℝ p μ)
    (hz : Bound μ p (data z f) (6*R))
    (hu : Localized b χ Φ z u)
    (ht : ∀ α, (∑ j, natIndex α j) = 2 → Bound (ν b) p (u.val α) H)
    (i j : I) :
    Bound (μ.restrict U) p (T z i j) (recCost B C * (J*(16*H)+6*R)) := by
  have hj0 := zero_le_one.trans hJ
  have hm : μ.restrict U ≤ m (A Φ (Ω b)) := by
    rw [μ,Measure.restrict_restrict h.isOpen.measurableSet]
    refine Measure.restrict_mono (s' := (A Φ (Ω b) : Set X)) ?_ le_rfl
    intro x hx
    exact ⟨h.subset hx.1,(h.side x (h.subset hx.1)).mp hx.2⟩
  have hM : Bound (μ.restrict U) p ((fun y => mass (hes u y)) ∘ Φ) (J*(16*H)) :=
    (eLpNorm_mono_measure _ hm).trans
      ((mass_norm u ht).pull (Φ := Φ) (measurable_mass u) h.inverse hj hJ)
  have hD : Bound (μ.restrict U) p (data z f) (6*R) :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hz
  apply (hM.add hD (by positivity) (by positivity)).mono
    (show 0 ≤ recCost B C by unfold recCost; positivity) (Lp.stronglyMeasurable _).measurable
  have hc' := chain h z u hu
  rw [measure_side h,ae_restrict_iff' Φ.open_target.measurableSet] at hc'
  have he := transfer (D := Ω b) (Φ := Φ) h.inverse hj hc'
  filter_upwards [he.filter_mono (ae_mono hm),ae_restrict_mem h.isOpen.measurableSet] with x hx hxU
  have hs := h.subset hxU
  have ht' := hx (Φ.map_source hs)
  rw [Φ.left_inv hs] at ht'
  obtain ⟨E,hE,e⟩ := physical h hc z u f x hs ht'
  rw [h.cutoff x hxU,one_smul] at hE
  have hp := push_bound (jac Φ x) (hes u (Φ x)) _ (B := B)
    (fun k l => by simpa only [jac,Matrix.of_apply,Real.norm_eq_abs] using first h.forward k l x hs)
    (mass_le _) i j
  rw [hE,Matrix.add_apply] at hp
  change |hes z x i j| ≤ recCost B C * (mass (hes u (Φ x)) + data z f x)
  rw [← add_sub_cancel_right (hes z x i j) (E i j)]
  apply (abs_sub _ _).trans
  apply (add_le_add hp (e i j)).trans
  unfold recCost
  nlinarith [mul_nonneg hl (mass_nonneg (hes u (Φ x))),
    mul_nonneg (sq_nonneg B) (data_bounds z f x).1]

end IndexGeometry.GEO12.Neumann.Localization.Volume

namespace IndexGeometry.GEO12.Neumann.Localization
open Volume

theorem chartVolume : ChartVolume := by
  intro p _ _ _ δ B hd hb χ
  by_cases hs : ContDiff ℝ ∞ χ ∧ HasCompactSupport χ
  case neg =>
    exact ⟨0,le_rfl,fun _ _ _ _ h => (hs ⟨h.smooth,h.compact⟩).elim⟩
  obtain ⟨C,hC,h0,h1,h2⟩ := compact_second_bounds χ hs.1 hs.2
  have hc : Cut χ C := by
    simp only [Real.norm_eq_abs] at h0 h1 h2
    exact ⟨h0,h1,h2⟩
  obtain ⟨J,hJ,hj⟩ := exists_det_bound_of_norm_bound (E := X) B
  have hb0 := zero_le_one.trans hb
  have hj0 := zero_le_one.trans hJ
  have hl : 0 ≤ loss B C := by unfold loss cost; positivity
  have hS : 0 ≤ sourceCost B C := by unfold sourceCost; positivity
  have hT : 0 ≤ recCost B C := by unfold recCost; positivity
  let L := max (sourceCost B C * (J*6)) (recCost B C * (J*16+6))
  refine ⟨L,by unfold L; positivity,?_⟩
  intro b c U Φ h R hr z f hf hz he
  obtain ⟨u,hu,ho⟩ := build h z
  have hd' := data_norm z f hr hf hz
  have he' : ∀ᵐ x ∂μ, -Matrix.trace (mat c x * hes z x) = f x := by
    simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mat,hes,Matrix.of_apply,T] using he
  have hn := rem_norm h hd.le hj hJ hc hS z u f hd' he' hu ho
  obtain ⟨e,F,hE,hF,eq⟩ := witnesses hd.le u (by positivity) hn
  refine ⟨u,e,F,hu,hE,hF.trans ?_,eq,?_⟩
  · rw [← mul_assoc J 6 R,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr
  intro H hh ht α ha
  obtain ⟨i,j,rfl⟩ := second_index α ha
  have hh' := recover h hj hJ hc hl hr hh z u f hd' hu ht i j
  apply le_trans hh'
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hr hh))
  rw [mul_assoc (recCost B C)]
  apply mul_le_mul_of_nonneg_left _ hT
  nlinarith [mul_nonneg hj0 hr]

end IndexGeometry.GEO12.Neumann.Localization
