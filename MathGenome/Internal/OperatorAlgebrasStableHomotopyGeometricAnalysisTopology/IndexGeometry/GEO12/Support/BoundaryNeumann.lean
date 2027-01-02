import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryNeumann
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannPrincipal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannDrift
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.SobolevCompleteness
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory ExpandedFA.Sobolev
open scoped ENNReal NNReal ContDiff
namespace IndexGeometry.GEO12.Neumann
variable {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {B : Model p}
  {g : Cometric} {A : Drift r} {f : Bulk r p} {h : Edge r B}

theorem coulomb_zero (g : Cometric) : Coulomb g (0 : Drift r) := by
  intro k l
  exact ⟨fun _ _ _ => contDiffAt_const, fun _ _ => by simp⟩

@[simp] theorem size_zero : size (0 : Drift r) = 0 := by
  simp [size]

/-- The bulk correction R is -d*(A u). The conormal datum does not change.
The estimate only needs a small operator norm relative to the scalar inverse. -/
structure Correction (B : Model p) (g : Cometric) (A : Drift r) (C : ℝ) where
  R : W r 2 p →L[ℝ] Bulk r p
  small : C * ‖R‖ ≤ 1/2
  preserves : ∀ (f : Bulk r p) (h : Edge r B), Compatible g f h →
    ∀ u, Compatible g (f + R u) h
  shift : ∀ (u : W r 2 p) (f : Bulk r p) (h : Edge r B),
    Green g A (val u) (grad₂ u) f h ↔ Green g 0 (val u) (grad₂ u) (f + R u) h

def BulkStability (B : Model p) (g : Cometric) (r : ℕ) (C : ℝ) : Prop :=
  ∀ (u v : W r 2 p) (f f' : Bulk r p) (h : Edge r B),
    Centered g (val u) → Centered g (val v) →
    Green g 0 (val u) (grad₂ u) f h → Green g 0 (val v) (grad₂ v) f' h →
    ‖u - v‖ ≤ C * ‖f - f'‖

variable {C : ℝ}

theorem Correction.solve (D : Correction B g A C) (hC : 0 ≤ C)
    (base : Isomorphism B g (0 : Drift r) C) (stab : BulkStability B g r C)
    (hf : Compatible g f h) :
    ∃! u : W r 2 p, Centered g (val u) ∧ Green g A (val u) (grad₂ u) f h := by
  let := sobolev_complete ℝ 4 ball 2 p
  have ex := fun u => base.2.2.1 _ _ (D.preserves f h hf u)
  let F : W r 2 p → W r 2 p := fun u => (ex u).exists.choose
  have step (u) : Centered g (val (F u)) ∧
      Green g 0 (val (F u)) (grad₂ (F u)) (f + D.R u) h := (ex u).exists.choose_spec
  have con : ContractingWith (1/2) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    calc
      _ ≤ C * ‖(f + D.R u) - (f + D.R v)‖ :=
        stab _ _ _ _ _ (step u).1 (step v).1 (step u).2 (step v).2
      _ = C * ‖D.R (u - v)‖ := by rw [map_sub, add_sub_add_left_eq_sub]
      _ ≤ C * (‖D.R‖ * ‖u - v‖) := mul_le_mul_of_nonneg_left (D.R.le_opNorm _) hC
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by simpa using D.small) (norm_nonneg _)
  let u := con.fixedPoint F
  have hu : F u = u := con.fixedPoint_isFixedPt
  have hs := step u
  rw [hu] at hs
  refine ⟨u, ⟨hs.1, (D.shift u f h).mpr hs.2⟩, ?_⟩
  intro v hv
  exact con.fixedPoint_unique ((ex v).unique (step v) ⟨hv.1, (D.shift v f h).mp hv.2⟩)

theorem Correction.inverse_bound (D : Correction B g A C) (hC : 0 ≤ C)
    (base : Isomorphism B g (0 : Drift r) C) {u : W r 2 p}
    (sol : Green g A (val u) (grad₂ u) f h) (hu : Centered g (val u)) :
    ‖u‖ ≤ 2 * C * dataSize f h := by
  have e := (base.2.1 u _ h ((D.shift u f h).mp sol)).2.2 hu
  have a := mul_le_mul_of_nonneg_left (norm_add_le f (D.R u)) hC
  have b := mul_le_mul_of_nonneg_left (D.R.le_opNorm u) hC
  have c := mul_le_mul_of_nonneg_right D.small (norm_nonneg u)
  unfold dataSize at e ⊢
  linarith only [a,b,c,e]

theorem Correction.forward (D : Correction B g A C)
    (base : Isomorphism B g (0 : Drift r) C) (u : W r 2 p) :
    ∃! d : Bulk r p × Edge r B, Green g A (val u) (grad₂ u) d.1 d.2 := by
  obtain ⟨⟨f,h⟩, sol, uniq⟩ := base.1 u
  refine ⟨(f - D.R u,h), (D.shift u _ _).mpr ?_, ?_⟩
  · simpa using sol
  rintro ⟨b,t⟩ e
  have q := uniq (b + D.R u,t) ((D.shift u b t).mp e)
  exact Prod.ext (eq_sub_iff_add_eq.mpr (congrArg Prod.fst q)) (Prod.mk.inj q).2

theorem Correction.forward_bound (D : Correction B g A C)
    (base : Isomorphism B g (0 : Drift r) C) {u : W r 2 p}
    (sol : Green g A (val u) (grad₂ u) f h) :
    dataSize f h ≤ (C + ‖D.R‖) * ‖u‖ := by
  have e := (base.2.1 u _ h ((D.shift u f h).mp sol)).2.1
  have a := norm_sub_le (f + D.R u) (D.R u)
  rw [add_sub_cancel_right] at a
  unfold dataSize at e ⊢
  linarith only [a,e,D.R.le_opNorm u]

def DiffConstant (u v : Field r) : Prop :=
  ∃ c : Fin r → ℝ, ∀ k, u k =ᵐ[μ] fun x => v k x + c k

/-- Comparison modulo constants is all that is needed from weak uniqueness.
The strong solution is tested against either a weak or a strong solution. -/
def Comparison (B : Model p) (g : Cometric) (A : Drift r) : Prop :=
  ∀ (f : Bulk r p) (h : Edge r B) (u : W r 2 p), Green g A (val u) (grad₂ u) f h →
    (∀ v : W r 1 2, Green g A (val v) (grad₁ v) f h → DiffConstant (val v) (val u)) ∧
    (∀ v : W r 2 p, Green g A (val v) (grad₂ v) f h → DiffConstant (val v) (val u))

def Translate (B : Model p) (g : Cometric) (A : Drift r) : Prop :=
  ∀ (f : Bulk r p) (h : Edge r B) (u : W r 2 p), Green g A (val u) (grad₂ u) f h →
    ∀ c : Fin r → ℝ, ∃ w : W r 2 p, (∀ k, val w k =ᵐ[μ] fun x => val u k x + c k) ∧
      Green g A (val w) (grad₂ w) f h

theorem val_zero (k : Fin r) : val (0 : W r 2 p) k =ᵐ[μ] fun _ => 0 :=
  Lp.coeFn_zero ℝ p μ

theorem green_zero (hh : ∀ k, (h k).val = 0) :
    Green g A (val (0 : W r 2 p)) (grad₂ (0 : W r 2 p)) (0 : Bulk r p) h := by
  intro k φ _
  have hz : ∀ᵐ x ∂μ, ∀ l : Fin r, val (0 : W r 2 p) l x = 0 :=
    ae_all_iff.mpr val_zero
  have hd : ∀ᵐ x ∂μ, ∀ j, grad₂ (0 : W r 2 p) k j x = 0 :=
    ae_all_iff.mpr fun _ => Lp.coeFn_zero ℝ p μ
  have hf : (0 : Bulk r p) k =ᵐ[μ] fun _ => 0 := Lp.coeFn_zero ℝ p μ
  have he : (h k).val =ᵐ[σ] fun _ => 0 := by rw [hh]; exact Lp.coeFn_zero ℝ p σ
  rw [integral_eq_zero_of_ae, integral_eq_zero_of_ae, integral_eq_zero_of_ae, add_zero]
  · filter_upwards [he] with x hx
    simp [hx]
  · filter_upwards [hf] with x hx
    rw [hx,mul_zero,zero_mul]; rfl
  · filter_upwards [hz,hd] with x hx hy
    simp [hx,hy]

theorem kernel (cmp : Comparison B g A) (tr : Translate B g A)
    (u : W r 2 p) (hh : ∀ k, (h k).val = 0) :
    Green g A (val u) (grad₂ u) (0 : Bulk r p) h ↔
      ∃ c : Fin r → ℝ, ∀ k, val u k =ᵐ[μ] fun _ => c k := by
  constructor
  · intro hu
    obtain ⟨c,hc⟩ := (cmp _ _ _ (green_zero hh)).2 u hu
    refine ⟨c, fun k => ?_⟩
    filter_upwards [hc k,val_zero (p := p) k] with x hx hy
    simpa [hy] using hx
  · rintro ⟨c,hc⟩
    obtain ⟨w,hw,sol⟩ := tr _ _ _ (green_zero hh) c
    have eq : u = w := by
      funext k
      apply sobolev_underlying_injective ℝ 4 ball 2 p
      apply Lp.ext
      change val u k =ᵐ[μ] val w k
      filter_upwards [hc k,hw k,val_zero (p := p) k] with x hx hy hz
      simp [hx,hy,hz]
    exact eq.symm ▸ sol

theorem Correction.isomorphism (D : Correction B g A C) (hC : 1 ≤ C)
    (base : Isomorphism B g (0 : Drift r) C) (stab : BulkStability B g r C)
    (cmp : Comparison B g A) (tr : Translate B g A) :
    Isomorphism B g A (2 * C) := by
  have h0 : 0 ≤ C := le_trans zero_le_one hC
  refine ⟨D.forward base, ?_, fun _ _ => D.solve h0 base stab, ?_, fun u _ => kernel cmp tr u⟩
  · intro u f h sol
    refine ⟨sol.compatible, (D.forward_bound base sol).trans ?_, D.inverse_bound h0 base sol⟩
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hle := mul_le_mul_of_nonneg_right hC (norm_nonneg D.R)
    linarith only [hle,D.small,hC]
  · intro v f h hv
    obtain ⟨u,⟨_,hu⟩,_⟩ := D.solve h0 base stab hv.compatible
    obtain ⟨c,hc⟩ := (cmp f h u hu).1 v hv
    obtain ⟨w,hw,hw'⟩ := tr f h u hu c
    exact ⟨w, fun k => (hw k).trans (hc k).symm, hw'⟩

/-- Assemble a uniform threshold from separate scalar, weak uniqueness
and first-order perturbation estimates. -/
theorem uniform_perturbation (B : Model p) (r : ℕ) (lam K C M δ : ℝ)
    (hC : 1 ≤ C) (hM : 0 < M) (hδ : 0 < δ)
    (base : ∀ g, MetricBounds g lam K →
      Isomorphism B g (0 : Drift r) C ∧ BulkStability B g r C)
    (cmp : ∀ g, MetricBounds g lam K → ∀ A : Drift r,
      Coulomb g A → size A < δ → Comparison B g A)
    (tr : ∀ g, MetricBounds g lam K → ∀ A : Drift r, Coulomb g A → Translate B g A)
    (pert : ∀ g, MetricBounds g lam K → ∀ A : Drift r, Coulomb g A →
      ∃ R : W r 2 p →L[ℝ] Bulk r p, ‖R‖ ≤ M * size A ∧
        (∀ (f : Bulk r p) (h : Edge r B), Compatible g f h →
          ∀ u, Compatible g (f + R u) h) ∧
        ∀ (u : W r 2 p) (f : Bulk r p) (h : Edge r B),
          Green g A (val u) (grad₂ u) f h ↔ Green g 0 (val u) (grad₂ u) (f + R u) h) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ g, MetricBounds g lam K →
      Isomorphism B g (0 : Drift r) L ∧
      ∀ A : Drift r, Coulomb g A → size A < ε → Isomorphism B g A L := by
  have hc := lt_of_lt_of_le zero_lt_one hC
  have hm := mul_pos hc hM
  refine ⟨min δ ((1/2)/(C*M)), 2*C, lt_min hδ (div_pos (by norm_num) hm),
    mul_pos (by norm_num) hc, ?_⟩
  intro g hg
  obtain ⟨iso,stab⟩ := base g hg
  suffices all : ∀ A : Drift r, Coulomb g A → size A < min δ ((1/2)/(C*M)) →
      Isomorphism B g A (2*C) from
    ⟨all 0 (coulomb_zero g) (by rw [size_zero]; exact lt_min hδ (div_pos (by norm_num) hm)), all⟩
  intro A hA hsmall
  obtain ⟨R,hR,hpres,hshift⟩ := pert g hg A hA
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hsmall
  have bound : C * ‖R‖ ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left hR hc.le).trans ?_
    rw [← mul_assoc, mul_comm]
    exact ((lt_div_iff₀ hm).mp hb).le
  exact (Correction.mk R bound hpres hshift).isomorphism hC iso stab
    (cmp g hg A hA ha) (tr g hg A hA)

/-- The mean-zero Neumann problem on the four-ball, uniformly for bounded
metrics and sufficiently small Coulomb drift in L⁴. -/
theorem invertible : Specs.IndexGeometry.GEO12.Neumann.invertible := by
  intro p _ hp hp4 r B lam K hlam hK
  obtain ⟨C, hC, base⟩ := principal p hp hp4 r B lam K hlam hK
  obtain ⟨δ, hδ, cmp⟩ := comparison p hp hp4 r B lam K hlam hK
  obtain ⟨M, hM, shift⟩ := drift p hp hp4 r B lam K hlam hK
  exact uniform_perturbation B r lam K C M δ hC hM hδ base cmp
    (fun g hg A hA => (shift g hg A hA).2)
    (fun g hg A hA => (shift g hg A hA).1)

/-! Specialization to the linearized gauge action in D02.01. -/
section Adjoint
open Set ExpandedFA.Sobolev.Trace
open private Forward.smooth_parts Forward.edge_support from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannPrincipal
attribute [local instance] Forward.finiteEdge H2.finiteBulk

variable {lam K : ℝ}

/-- In an orthonormal Lie algebra basis, c k m l is the k-th coordinate
of the bracket of the m-th and l-th basis elements. -/
def adjointDrift (c : Fin r → Fin r → Fin r → ℝ) (a : Gradient r) : Drift r :=
  fun k l j x => ∑ m, a m j x * c k m l

private theorem test_flux_zero {F : I → X → ℝ}
    (hs : ∀ i, Smooth (F i))
    (hd : ∀ x ∈ (ball : Set X), ∑ i, partialTest (F i) i x = 0)
    (hn : ∀ x ∈ frontier (ball : Set X), ∑ i, F i x * x i = 0)
    {φ : X → ℝ} (hφ : Smooth φ) : Energy.pairing F (partialTest φ) = 0 := by
  let P := fun i x => F i x * partialTest φ i x + partialTest (F i) i x * φ x
  let Q := fun i (x : X) => F i x * φ x * x i
  have hP (i : I) : Integrable (P i) μ :=
    (DriftProof.mem (((DriftProof.reg (hs i)).mul (DriftProof.partialReg hφ i)).add
      ((DriftProof.partialReg (hs i) i).mul (DriftProof.reg hφ))) 1).integrable le_rfl
  have hQ (i : I) : Integrable (Q i) σ := by
    have hc : ContinuousOn (Q i) closedBall :=
      ((DriftProof.reg (hs i)).mul (DriftProof.reg hφ)).mul (continuous_apply i).continuousOn
    have hi := hc.integrableOn_compact (μ := σ) DriftProof.bounded.isCompact_closure
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem Forward.edge_support] at hi
  calc
    Energy.pairing F (partialTest φ) = ∫ x, ∑ i, P i x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
      simp only [P, Finset.sum_add_distrib, ← Finset.sum_mul, hd x hx, zero_mul, add_zero]
    _ = ∫ x, ∑ i, Q i x ∂σ := by
      rw [integral_finsetSum _ (fun i _ => hP i), integral_finsetSum _ (fun i _ => hQ i)]
      exact Finset.sum_congr rfl fun i _ => Forward.smooth_parts (hs i) hφ i
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [surfaceMeasure_ae_frontier ball] with x hx
      simp only [Q, mul_right_comm (F _ x) (φ x), ← Finset.sum_mul, hn x hx, zero_mul]
      rfl

/-- Divergence and the normal component both vanish for each Lie algebra
coordinate. The flux includes the volume density, so the two equations are
in Euclidean coordinates, including for nonflat metrics. -/
theorem Coulomb.adjoint (hl : 0 < lam) (hk : 0 < K) (hg : MetricBounds g lam K)
    (c : Fin r → Fin r → Fin r → ℝ) {a : Gradient r} (hs : ∀ m j, Smooth (a m j))
    (hd : ∀ m x, x ∈ (ball : Set X) → ∑ i, partialTest (Energy.flux g (a m) i) i x = 0)
    (hn : ∀ m x, x ∈ frontier (ball : Set X) → ∑ i, Energy.flux g (a m) i x * x i = 0) :
    Coulomb g (adjointDrift c a) := by
  obtain ⟨_,_,_,_,hb⟩ := H2.Density.bounds hl hk.le
  have hρ := (hb g hg).2.1.smooth
  have hc (i j : I) : Smooth (Energy.coeff g i j) :=
    fun x hx => (hρ x hx).mul (hg.1 i j x hx)
  have hf (m : Fin r) (i : I) : Smooth (Energy.flux g (a m) i) := by
    intro x hx
    exact ContDiffAt.sum fun j _ => (hc i j x hx).mul (hs m j x hx)
  have ha : Coulomb g (fun _ : Fin r => a) := by
    intro _ m
    refine ⟨hs m, fun φ hφ => ?_⟩
    exact (Energy.flux_pair (g := g) (a m) (partialTest φ)).symm.trans
      (test_flux_zero (hf m) (hd m) (hn m) hφ)
  intro k l
  refine ⟨fun j x hx => ContDiffAt.sum fun m _ => (hs m j x hx).mul contDiffAt_const, ?_⟩
  intro φ hφ
  rw [← Energy.flux_pair]
  exact Energy.coulomb_const (fun i j => Energy.smoothLp (hc i j) ∞) ha k
    (fun m => c k m l) hφ

/-- The factor on the one-form length is the fourth root of the volume
density, so its L⁴ norm against μ is the Riemannian L⁴ norm of a. -/
def weightedLength (g : Cometric) (a : Gradient r) (x : X) : ℝ :=
  Real.sqrt (Real.sqrt (density g x) * ∑ m, quad g x (fun j => a m j x))

private theorem quad_nonneg (hl : 0 < lam) (hg : MetricBounds g lam K)
    {x : X} (hx : x ∈ closedBall) (v : X) : 0 ≤ quad g x v :=
  le_trans (by positivity) ((hg.2 x hx).2.1 v)

theorem weightedLength_pow_four (hl : 0 < lam) (hg : MetricBounds g lam K)
    (a : Gradient r) {x : X} (hx : x ∈ closedBall) :
    (weightedLength g a x)^4 = density g x * (∑ m, quad g x (fun j => a m j x))^2 := by
  have hn : 0 ≤ ∑ m, quad g x (fun j => a m j x) :=
    Finset.sum_nonneg fun _ _ => quad_nonneg hl hg hx _
  have hρ : 0 ≤ density g x := by unfold density; positivity
  rw [weightedLength, show ∀ t : ℝ, t^4 = (t^2)^2 from fun t => pow_mul t 2 2,
    Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) hn), mul_pow, Real.sq_sqrt hρ]

private theorem component_le (hl : 0 < lam) (hg : MetricBounds g lam K)
    (a : Gradient r) {b : ℝ} (hb : 0 < b)
    {x : X} (hx : x ∈ closedBall) (hρ : b ≤ density g x) (m : Fin r) (j : I) :
    ‖a m j x‖ ≤ (Real.sqrt (Real.sqrt b * lam))⁻¹ * ‖weightedLength g a x‖ := by
  rw [le_inv_mul_iff₀ (by positivity), Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (by positivity)]
  refine le_trans (Real.sqrt_le_sqrt ?_) (le_abs_self (weightedLength g a x))
  rw [mul_assoc]
  refine mul_le_mul (Real.sqrt_le_sqrt hρ) ?_ (by positivity) (by positivity)
  have h := (hg.2 x hx).2.1 (fun i => a m i x)
  exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i => (a m i x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hl.le).trans
    (h.trans (Finset.single_le_sum (f := fun l => quad g x (fun i => a l i x))
      (fun _ _ => quad_nonneg hl hg hx _) (Finset.mem_univ m)))

/-- The smallness threshold can be imposed on the original one-form, with
a constant uniform over the prescribed metric bounds. -/
theorem adjointDrift_bound (hl : 0 < lam) (hk : 0 < K)
    (c : Fin r → Fin r → Fin r → ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ g, MetricBounds g lam K → ∀ a : Gradient r, (∀ m j, Smooth (a m j)) →
      size (adjointDrift c a) ≤ D * (eLpNorm (weightedLength g a) 4 μ).toReal := by
  obtain ⟨b,_,hb,_,hρ⟩ := Energy.uniform_density hl hk
  let L := (Real.sqrt (Real.sqrt b * lam))⁻¹
  let d := fun k l => ∑ m, L * ‖c k m l‖
  have hd (k l) : 0 ≤ d k l := by unfold d L; positivity
  let D := ∑ k, ∑ l, ∑ _ : I, d k l
  have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    Finset.sum_nonneg fun _ _ => hd k l
  refine ⟨D+1, by positivity, fun g hg a hs => ?_⟩
  have hL : MemLp (weightedLength g a) 4 μ := by
    have h1 := fun i j => DriftProof.reg (hg.1 i j)
    have h2 := fun m j => DriftProof.reg (hs m j)
    apply DriftProof.mem
    refine ((hg.continuous_density hl).sqrt.mul ?_).sqrt
    unfold quad
    fun_prop
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ENNReal.toReal_nonneg)
  simp only [size, D, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
  have hm : Smooth (adjointDrift c a k l j) :=
    fun x hx => ContDiffAt.sum fun m _ => (hs m j x hx).mul contDiffAt_const
  have hle : ∀ᵐ x ∂μ, ‖adjointDrift c a k l j x‖ ≤ d k l * ‖weightedLength g a x‖ := by
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    unfold adjointDrift d
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, mul_right_comm L]
    exact mul_le_mul_of_nonneg_right
      (component_le hl hg a hb (subset_closure hx) ((hρ g hg).1 x (subset_closure hx)).1 m j)
      (norm_nonneg _)
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Energy.smoothLp hm 4).aestronglyMeasurable hle 4
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd k l)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL.eLpNorm_ne_top) h

theorem invertible_adjoint (hp : 2 < p) (hp4 : p < 4) (B : Model p)
    (hl : 0 < lam) (hk : 0 < K) (c : Fin r → Fin r → Fin r → ℝ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ g, MetricBounds g lam K →
      ∀ a : Gradient r, (∀ m j, Smooth (a m j)) →
      (∀ m x, x ∈ (ball : Set X) → ∑ i, partialTest (Energy.flux g (a m) i) i x = 0) →
      (∀ m x, x ∈ frontier (ball : Set X) → ∑ i, Energy.flux g (a m) i x * x i = 0) →
      (eLpNorm (weightedLength g a) 4 μ).toReal < ε →
      Isomorphism B g (adjointDrift c a) C := by
  obtain ⟨δ,C,hδ,hC,h⟩ := invertible p hp hp4 r B lam K hl hk
  obtain ⟨D,hD,bound⟩ := adjointDrift_bound hl hk c
  refine ⟨δ/D,C,div_pos hδ hD,hC,fun g hg a hs hd hn hsmall => ?_⟩
  apply (h g hg).2 _ (Coulomb.adjoint hl hk hg c hs hd hn)
  exact (bound g hg a hs).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hD).mp hsmall)

end Adjoint

/-! Linearity of the Green graph. The fractional trace space is defined
as a subtype of surface Lᵖ, so we express the linear operations on the
underlying classes and identify the precise subspace they preserve. -/
section Linearity
open ExpandedFA.PartIV.SharpTrace
open private energy energy_sum energy_sub energy_eq Forward.pair_cont Forward.area_cont
  Forward.bulk_support Forward.edge_support from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannPrincipal
attribute [local instance] Forward.finiteEdge H2.finiteBulk
variable {lam K : ℝ}

private def weightedIntegral {ν : Measure X} [IsFiniteMeasure ν]
    (hs : ∀ᵐ x ∂ν, x ∈ closedBall) {a : X → ℝ} (ha : ContinuousOn a closedBall) :
    Lp ℝ p ν →ₗ[ℝ] ℝ where
  toFun v := ∫ x, a x * v x ∂ν
  map_add' v w := by
    have hi (z : Lp ℝ p ν) : Integrable (fun x => a x * z x) ν := by
      simpa only [mul_comm] using (Forward.pair_cont hs ha).2 z
    rw [← integral_add (hi v) (hi w)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add v w] with x hx
    simp only [hx, Pi.add_apply, mul_add]
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c v] with x hx
    simp [hx, mul_left_comm]

private theorem energy_linear (hg : MetricBounds g lam K) (hl : 0 < lam)
    (k : Fin r) {φ : X → ℝ} (hφ : Smooth φ) (c : ℝ) (u v : W r 2 p) :
    energy g (c • u + v) k φ = c * energy g u k φ + energy g v k φ := by
  have e := energy_sub hg hl (c • u + v) v k hφ
  rw [add_sub_cancel_right, eq_sub_iff_add_eq] at e
  rw [← e]
  congr 1
  simp only [energy_sum hg hl _ _ hφ, Finset.mul_sum, ← integral_const_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply integral_congr_ae
  have hd : grad₂ (c • u) k j =ᵐ[μ] fun x => c * grad₂ u k j x :=
    Lp.coeFn_smul c ((u k).val (ExpandedFA.PartIV.SecondTraceFlat.normalIndex j))
  filter_upwards [hd] with x hx
  rw [hx, mul_left_comm]

private theorem linear_principal (hg : MetricBounds g lam K) (hl : 0 < lam)
    {u v : W r 2 p} {f t : Bulk r p} {h z y : Edge r B}
    (hu : Green g 0 (val u) (grad₂ u) f h) (hv : Green g 0 (val v) (grad₂ v) t z)
    (c : ℝ) (hy : ∀ k, (y k).val = c • (h k).val + (z k).val) :
    Green g 0 (val (c • u + v)) (grad₂ (c • u + v)) (c • f + t) y := by
  intro k φ hφ
  let F : Lp ℝ p μ →ₗ[ℝ] ℝ :=
    weightedIntegral Forward.bulk_support ((hg.continuous_density hl).mul (DriftProof.reg hφ))
  let H : Lp ℝ p σ →ₗ[ℝ] ℝ :=
    weightedIntegral Forward.edge_support ((Forward.area_cont hg hl).mul (DriftProof.reg hφ))
  have e (w : W r 2 p) (b : Bulk r p) (d : Edge r B) (hw : Green g 0 (val w) (grad₂ w) b d) :
      energy g w k φ = F (b k) + H (d k).val := by
    simpa only [F, H, weightedIntegral, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, mul_right_comm]
      using energy_eq hw k hφ
  have eq : energy g (c • u + v) k φ = F ((c • f + t) k) + H (y k).val := by
    rw [energy_linear hg hl k hφ, e u f h hu, e v t z hv, hy, Pi.add_apply, Pi.smul_apply,
      map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  simpa [F, H, weightedIntegral, energy, mul_right_comm] using eq

private theorem combine_edge (hp : 1 < p) (ht : p ≠ ⊤) (c : ℝ) (h z : Edge r B) :
    ∃ y : Edge r B, ∀ k, (y k).val = c • (h k).val + (z k).val := by
  obtain ⟨hb,hc⟩ := Support.Trace.geometry 4 (0 : X) 1 one_pos
  obtain ⟨_,T,hT,_⟩ := Support.Trace.first ℝ 4 ball hb hc p hp ht
  obtain ⟨_,_,htrace⟩ := domain_sharp_bound ℝ 4 ball hb hc.isC1Domain p hp ht B.toBoundaryModel
  obtain ⟨_,E,_,_,_,_,hinv⟩ := domain_right_inverse ℝ 4 ball hb hc.isC1Domain p hp ht B.toBoundaryModel
  choose hy _ using fun k => htrace T hT (c • E (h k) + E (z k))
  refine ⟨fun k => ⟨_, hy k⟩, fun k => ?_⟩
  exact (map_add T _ _).trans (by rw [map_smul, hinv T hT, hinv T hT])

/-- The restriction to mean-zero functions is a linear equivalence with
exactly the compatible fractional data. The two norm estimates in
`Isomorphism` use the full fractional norm on this range. -/
theorem Isomorphism.linearEquiv (iso : Isomorphism B g A C) (hp : 2 < p) (hp4 : p < 4)
    (hg : MetricBounds g lam K) (hl : 0 < lam) (hk : 0 < K) (ha : Coulomb g A) :
    ∃ (U : Submodule ℝ (W r 2 p)) (Y : Submodule ℝ (Bulk r p × (Fin r → Lp ℝ p σ))),
      (∀ u, u ∈ U ↔ Centered g (val u)) ∧
      (∀ d, d ∈ Y ↔ ∃ h : Edge r B, d.2 = (fun k => (h k).val) ∧ Compatible g d.1 h) ∧
      ∃ e : U ≃ₗ[ℝ] Y, ∀ (u : U) (f : Bulk r p) (h : Edge r B),
        (e u).val = (f, fun k => (h k).val) ↔ Green g A (val u.val) (grad₂ u.val) f h := by
  let P : Lp ℝ p μ →ₗ[ℝ] ℝ := weightedIntegral Forward.bulk_support (hg.continuous_density hl)
  let U : Submodule ℝ (W r 2 p) := {
    carrier := {u | Centered g (val u)}
    zero_mem' := fun _ => map_zero P
    add_mem' := by
      intro u v hu hv k
      change P ((u k).val (zeroIndex 4 2) + (v k).val (zeroIndex 4 2)) = 0
      exact (map_add P _ _).trans ((congrArg₂ (· + ·) (hu k) (hv k)).trans (add_zero _))
    smul_mem' := by
      intro c u hu k
      change P (c • (u k).val (zeroIndex 4 2)) = 0
      exact (map_smul P _ _).trans ((congrArg (c • ·) (hu k)).trans (smul_zero _)) }
  obtain ⟨_,_,hR⟩ := drift p hp hp4 r B lam K hl hk
  obtain ⟨R,_,_,shift⟩ := (hR g hg A ha).1
  choose d hd using fun u => (iso.1 u).exists
  let T := fun u => ((d u).1, fun k => ((d u).2 k).val)
  have graph (u : W r 2 p) (f : Bulk r p) (h : Edge r B) :
      T u = (f, fun k => (h k).val) ↔ Green g A (val u) (grad₂ u) f h := by
    constructor
    · intro e
      have h₁ := congrArg Prod.fst e
      have h₂ := congrArg Prod.snd e
      have hpair : d u = (f,h) := Prod.ext h₁ (funext fun k => Subtype.ext (congrFun h₂ k))
      have he := hd u
      rwa [hpair] at he
    · intro hu
      have he : d u = (f,h) := (iso.1 u).unique (hd u) hu
      simp only [T, he]
  have lin (c : ℝ) (u v : W r 2 p) : T (c • u + v) = c • T u + T v := by
    obtain ⟨y,hy⟩ := combine_edge (lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp)
      (hp4.trans_le le_top).ne c (d u).2 (d v).2
    have hu := (shift u _ _).mp (hd u)
    have hv := (shift v _ _).mp (hd v)
    have e := linear_principal hg hl hu hv c hy
    rw [smul_add, add_add_add_comm, ← map_smul R, ← map_add R] at e
    exact ((graph _ _ y).mpr ((shift _ _ _).mpr e)).trans (Prod.ext rfl (funext hy))
  have add (u v : W r 2 p) : T (u+v) = T u + T v := by simpa using lin 1 u v
  let L : W r 2 p →ₗ[ℝ] Bulk r p × (Fin r → Lp ℝ p σ) := {
    toFun := T
    map_add' := add
    map_smul' c u := add_right_cancel ((add (c • u) u).symm.trans (lin c u u)) }
  let S := L.domRestrict U
  have inj : Function.Injective S := by
    intro u v huv
    have hv := (graph v.val (d u.val).1 (d u.val).2).mp huv.symm
    exact Subtype.ext ((iso.2.2.1 _ _ hv.compatible).unique
      ⟨u.property, hd u.val⟩ ⟨v.property, hv⟩)
  refine ⟨U, LinearMap.range S, fun _ => Iff.rfl, ?_, LinearEquiv.ofInjective S inj,
    fun u => graph u.val⟩
  intro b
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨(d u.val).2,rfl,(hd u.val).compatible⟩
  · rintro ⟨h,he,hc⟩
    obtain ⟨u,⟨hu,sol⟩,_⟩ := iso.2.2.1 _ _ hc
    exact ⟨⟨u,hu⟩, ((graph _ _ _).mpr sol).trans (Prod.ext rfl he.symm)⟩

end Linearity
end IndexGeometry.GEO12.Neumann
