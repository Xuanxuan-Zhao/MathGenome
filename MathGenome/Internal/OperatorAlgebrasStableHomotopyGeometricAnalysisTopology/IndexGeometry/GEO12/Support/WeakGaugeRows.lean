import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakGaugeRows
import MathGenome.Internal.LinearPDE.P201.Heat.DistributionRegularity
import MathGenome.Internal.LinearPDE.P201.Potential.Weyl
import MathGenome.Internal.FourierSobolev.P102.U4.DifferenceQuotientConverse

noncomputable section
open MeasureTheory P201Specs P201Specs.Elliptic.LocalW2p
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.WeakGaugeRows
open WeakGaugeGain InteriorLp

private abbrev Axis := Fin 4
private abbrev Scalar := Space 4 → ℝ
private abbrev D (V : Domain 4) := Distribution ℝ V

private def smoothSpace (V : Domain 4) : Submodule ℝ Scalar where
  carrier := {f | ContDiffOn ℝ ∞ f V}
  zero_mem' := contDiffOn_const
  add_mem' := fun {_ _} hf hg => ContDiffOn.add hf hg
  smul_mem' := fun _ _ hf => contDiffOn_const.smul hf

private abbrev C (V : Domain 4) := ↥(smoothSpace V)
variable {V : Domain 4} {n : ℕ}

private def term (V : Domain 4) (f : Scalar) : C V →ₗ[ℝ] D V where
  toFun g := distributionMultiply g (regularDistribution V f)
  map_add' g h := by
    ext φ
    change regularDistribution V f (P102.U4.testMultiplier (g+h : C V) φ) =
      regularDistribution V f (P102.U4.testMultiplier g φ) +
      regularDistribution V f (P102.U4.testMultiplier h φ)
    rw [← map_add]
    congr 1
    ext x
    change (g.val x + h.val x) * φ x = g.val x * φ x + h.val x * φ x
    exact add_mul _ _ _
  map_smul' a g := by
    ext φ
    change regularDistribution V f (P102.U4.testMultiplier (a • g : C V) φ) =
      a • regularDistribution V f (P102.U4.testMultiplier g φ)
    rw [← map_smul]
    congr 1
    ext x
    change (a * g.val x) * φ x = a * (g.val x * φ x)
    exact mul_assoc _ _ _

section
variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {ι : Type} [Fintype ι]

private def collect (f : ι → X →ₗ[ℝ] D V) : (ι → X) →ₗ[ℝ] D V where
  toFun x := ∑ i, f i (x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

private theorem single (f : ι → X →ₗ[ℝ] D V) (i : ι) {T : D V}
    (h : T ∈ LinearMap.range (f i)) : T ∈ LinearMap.range (collect f) := by
  classical
  obtain ⟨x,rfl⟩ := h
  refine ⟨fun j => if j = i then x else 0, ?_⟩
  change ∑ j, f j (if j = i then x else 0) = _
  simp [apply_ite]

private theorem left (f : X →ₗ[ℝ] D V) (g : Y →ₗ[ℝ] D V) {T : D V}
    (h : T ∈ LinearMap.range f) : T ∈ LinearMap.range (f.coprod g) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨(x,0), by simp⟩

private theorem right (f : X →ₗ[ℝ] D V) (g : Y →ₗ[ℝ] D V) {T : D V}
    (h : T ∈ LinearMap.range g) : T ∈ LinearMap.range (f.coprod g) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨(0,x), by simp⟩

private theorem negative (f : X →ₗ[ℝ] D V) {T : D V}
    (h : T ∈ LinearMap.range f) : T ∈ LinearMap.range (-f) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨-x, by simp⟩
end

variable (V) (u : Data 4 n) (d : Axis → Data 4 n)
private def lower :=
  collect fun l => (collect fun i => term V (d i l)).coprod (term V (u l))

private def polynomial :=
  collect fun l =>
    (collect fun i => collect fun j => term V (u j * d i l)).coprod
      (collect fun j => (term V (u j * u l)).coprod
        (collect fun s => term V (u s * u j * u l)))

private def row := (lower V u d).coprod (-(polynomial V u d))

variable {V u d}

private def Represents (f : Scalar) (T : D V) :=
  LocallyIntegrableOn f V volume ∧ regularDistribution V f = T

private theorem times {f : Scalar} (hf : LocallyIntegrableOn f V volume) (g : C V) :
    Represents (fun x => g.val x * f x) (term V f g) := by
  have h := hf.continuousOn_mul (show ContinuousOn g.val V from
    (show ContDiffOn ℝ ∞ g.val V from g.property).continuousOn) V.isOpen.isLocallyClosed
  refine ⟨h, ?_⟩
  ext φ
  change _ = regularDistribution V f (P102.U4.testMultiplier g φ)
  rw [P201.Weyl.regular_apply V _ h, P201.Weyl.regular_apply V _ hf]
  congr 1
  funext x
  change g.val x * f x * φ x = f x * (g.val x * φ x)
  ring

private theorem plus {f g : Scalar} {S T : D V}
    (hf : Represents f S) (hg : Represents g T) :
    Represents (fun x => f x + g x) (S + T) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have h := P201.Heat.regularDistribution_sub (hf.1.add hg.1) hg.1
  rw [add_sub_cancel_right] at h
  rw [← hf.2, ← hg.2]
  exact sub_eq_iff_eq_add.mp h.symm

private theorem total {ι : Type} [Fintype ι] {f : ι → Scalar} {T : ι → D V}
    (h : ∀ i, Represents (f i) (T i)) : Represents (fun x => ∑ i, f i x) (∑ i, T i) := by
  rw [show (fun x => ∑ i, f i x) = ∑ i, f i by ext; simp]
  constructor
  · exact Finset.sum_induction f (fun g => LocallyIntegrableOn g V volume)
      (fun _ _ => LocallyIntegrableOn.add) locallyIntegrableOn_zero (fun i _ => (h i).1)
  · exact (P201.Heat.regularDistribution_sum _ f (fun i _ => (h i).1)).trans
      (Finset.sum_congr rfl fun i _ => (h i).2)

private theorem triple {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : a⁻¹ + b⁻¹ = c⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_add (by positivity) (by positivity), he]

open SmallDirichlet (low)
local instance : ENNReal.HolderTriple 4 4 2 := by
  simpa using triple (a := 4) (b := 4) (c := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
local instance : ENNReal.HolderTriple 4 2 low := by
  simpa [low] using triple (a := 4) (b := 2) (c := 4/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem products (hu : ∀ l, LocallyMemLp V 4 (u l))
    (hd : ∀ i l, MemLp (d i l) 2 (domainMeasure V)) :
    (∀ j l, LocallyIntegrableOn (u j * u l) V volume) ∧
    (∀ j i l, LocallyIntegrableOn (u j * d i l) V volume) ∧
    (∀ s j l, LocallyIntegrableOn (u s * u j * u l) V volume) := by
  have quad (j l) : LocallyMemLp V 2 (u j * u l) :=
    fun U hU => (hu j U hU).mul (hu l U hU)
  have mix (j) {f : Scalar} (h : LocallyMemLp V 2 f) :
      LocallyIntegrableOn (u j * f) V volume := by
    have h' : LocallyMemLp V low (u j * f) := fun U hU => (hu j U hU).mul (h U hU)
    exact h'.locallyIntegrableOn Fact.out
  refine ⟨fun j l => (quad j l).locallyIntegrableOn (by norm_num), ?_, ?_⟩
  · exact fun j i l => mix j fun U hU => (hd i l).mono_measure
      (Measure.restrict_mono (fun _ hx => hU.2 (subset_closure hx)) le_rfl)
  · intro s j l
    rw [mul_assoc]
    exact mix s (quad j l)

private abbrev Poly (V : Domain 4) (n : ℕ) :=
  Fin n → (Axis → Fin n → C V) × (Fin n → C V × (Fin n → C V))
private abbrev Lin (V : Domain 4) (n : ℕ) := Fin n → (Axis → C V) × C V

private def nonlinear (p : Fin n → Poly V n) : Nonlinearity V n where
  drift k l i j := (p k l).1 i j
  quad k l j := ((p k l).2 j).1
  cubic k l j s := ((p k l).2 j).2 s

private theorem evaluate (hu : ∀ l, LocallyMemLp V 4 (u l))
    (hd : ∀ i l, MemLp (d i l) 2 (domainMeasure V))
    (p : Fin n → Poly V n) (k : Fin n) :
    regularDistribution V ((nonlinear p).apply u d k) = polynomial V u d (p k) := by
  obtain ⟨hq,hm,hc⟩ := products hu hd
  have h := total fun l => plus
    (total fun i => total fun j => times (hm j i l) ((p k l).1 i j))
    (total fun j => plus (times (hq j l) (((p k l).2 j).1))
      (total fun s => times (hc s j l) (((p k l).2 j).2 s)))
  refine Eq.trans ?_ h.2
  congr 1
  funext x
  simp only [Nonlinearity.apply, Nonlinearity.B, Nonlinearity.C, nonlinear,
    Finset.sum_mul, add_mul, Pi.mul_apply, mul_assoc]

private def system (H : Axis → Axis → SmoothCoefficient ℝ V)
    (b : Fin n → Lin V n) : InteriorLp.System V n where
  a := H
  b k l i := (b k l).1 i
  c k l := (b k l).2

private theorem second (T : D V) (i s : Axis) :
    distributionDerivative {i,s} T =
      distributionDerivative {s} (distributionDerivative {i} T) := by
  refine Eq.trans ?_ (P102.U4.derivative_add 4 ℝ V {s} {i} T)
  rw [add_comm]
  rfl

private theorem assemble (hu : ∀ l, LocallyMemLp V 4 (u l))
    (hd : ∀ i l, MemLp (d i l) 2 (domainMeasure V))
    (he : ∀ l i, distributionDerivative {i} (regularDistribution V (u l)) =
      regularDistribution V (d i l))
    (H : Axis → Axis → SmoothCoefficient ℝ V)
    (b : Fin n → Lin V n) (p : Fin n → Poly V n)
    (hr : ∀ k, row V u d (b k, p k) =
      ∑ i, ∑ s, distributionMultiply (H i s)
        (distributionDerivative {s} (distributionDerivative {i} (regularDistribution V (u k)))))
    (k : Fin n) :
    (system H b).apply (fun l => regularDistribution V (u l)) k =
      regularDistribution V ((nonlinear p).apply u d k) := by
  rw [evaluate hu hd, InteriorLp.System.apply]
  simp only [system, second, he] at *
  rw [← hr k]
  change -(lower V u d (b k) + -polynomial V u d (p k)) + lower V u d (b k) = _
  abel

/- The quotient by the range of the coefficient map detects representability. -/
set_option maxHeartbeats 800000 in
theorem synthesize :
  ∀ {V : Domain 4} {r n : ℕ} (A : Fin 4 → GaugeSpaces.Coeff V 2 r 1)
    (e : Coordinates r n) (H : Fin 4 → Fin 4 → SmoothCoefficient ℝ V),
    let u := components e A
    let d := gradients e A
    let R := regularDistribution (𝕜 := ℝ) V
    (∀ l, LocallyMemLp V 4 (u l)) →
    (∀ i l, MemLp (d i l) 2 (domainMeasure V)) →
    (∀ l i, distributionDerivative {i} (R (u l)) = R (d i l)) →
    (∀ (E : Type) [AddCommGroup E] [Module ℝ E] (Q : Distribution ℝ V →ₗ[ℝ] E),
      (∀ g l, Q (distributionMultiply g (R (u l))) = 0) →
      (∀ g i l, Q (distributionMultiply g (R (d i l))) = 0) →
      (∀ g j l, Q (distributionMultiply g (R (u j * u l))) = 0) →
      (∀ g j i l, Q (distributionMultiply g (R (u j * d i l))) = 0) →
      (∀ g s j l, Q (distributionMultiply g (R (u s * u j * u l))) = 0) →
      ∀ k, Q (∑ i, ∑ s, distributionMultiply (H i s)
        (distributionDerivative {s} (distributionDerivative {i} (R (u k))))) = 0) →
    ∃ (L : InteriorLp.System V n) (N : Nonlinearity V n), L.a = H ∧
      ∀ k, L.apply (fun l => R (u l)) k = R (N.apply u d k) := by
  intro V r n A e H u d R hu hd he hQ
  let W := LinearMap.range (row V u d)
  have h : ∀ k, (∑ i, ∑ s, distributionMultiply (H i s)
      (distributionDerivative {s} (distributionDerivative {i} (R (u k))))) ∈ W := by
    intro k
    apply (Submodule.Quotient.mk_eq_zero W).mp
    refine hQ _ W.mkQ ?_ ?_ ?_ ?_ ?_ k
    · intro g l
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      exact left _ _ (single _ l (right _ _ ⟨g,rfl⟩))
    · intro g i l
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      exact left _ _ (single _ l (left _ _ (single _ i ⟨g,rfl⟩)))
    · intro g j l
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      exact right _ _ (negative _ (single _ l (right _ _ (single _ j (left _ _ ⟨g,rfl⟩)))))
    · intro g j i l
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      exact right _ _ (negative _ (single _ l (left _ _ (single _ i (single _ j ⟨g,rfl⟩)))))
    · intro g s j l
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      exact right _ _ (negative _ (single _ l (right _ _
        (single _ j (right _ _ (single _ s ⟨g,rfl⟩))))))
  choose a ha using fun k => LinearMap.mem_range.mp (h k)
  exact ⟨system H (fun k => (a k).1), nonlinear (fun k => (a k).2), rfl,
    assemble hu hd he H _ _ ha⟩

end IndexGeometry.GEO12.WeakGaugeRows
