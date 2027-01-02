import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
import MathGenome.Internal.FourierSobolev.P102.U4.SobolevSpace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSliceEstimateInterior
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open MeasureTheory P102.U4 P102.Sobolev
open scoped ENNReal NNReal ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Represent any ambient real coordinate on the Lie algebra, even if the
ambient pairing is degenerate. -/
theorem lie_dual_test (G : StructureGroup r) (L : Mat r →ₗ[ℝ] ℝ) :
    ∃ e ∈ G.lie, ∀ v ∈ G.lie, G.inner v e = L v := by
  let T : G.lie →ₗ[ℝ] Module.Dual ℝ G.lie :=
    { toFun := fun e => (G.inner e).comp G.lie.subtype
      map_add' := by intros; simp [LinearMap.add_comp]
      map_smul' := by intros; simp [LinearMap.smul_comp] }
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro v hv
    by_contra h
    have hn : v.val ≠ 0 := fun he => h (Subtype.ext he)
    exact (G.positive _ v.property hn).ne' (congrArg (fun f : Module.Dual ℝ G.lie => f v) hv)
  obtain ⟨e, he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (@Subspace.dual_finrank_eq ℝ G.lie _ _ _).symm).mp hinj (L.comp G.lie.subtype)
  refine ⟨e, e.property, fun v hv => (G.symm v hv e e.property).trans ?_⟩
  exact congrArg (fun f : Module.Dual ℝ G.lie => f ⟨v,hv⟩) he

theorem scalar_test {e : Mat r} (he : e ∈ G.lie) {φ : X → ℝ}
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (Ω : Set X)) (hd : ContDiff ℝ ∞ φ) :
    GaugeSpaces.Test Ω G (fun x => φ x • e) := by
  have h := tsupport_smul_subset_left φ (fun _ => e)
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) h, h.trans hs,
    fun x => G.lie.smul_mem _ he, fun u v => ?_⟩
  exact hd.smul (contDiff_const (c := e u v))

theorem scalar_covTest (a : I → Coeff Ω p r 1) (e : Mat r) {φ : X → ℝ}
    (hd : ContDiff ℝ ∞ φ) (i : I) (x : X) :
    covTest a (fun y => φ y • e) i x =
      (fderiv ℝ φ x (EuclideanSpace.single i 1)) • e +
      φ x • (value (a i) x * e - e * value (a i) x) := by
  unfold covTest
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  congr 1
  ext u v : 1
  change fderiv ℝ (fun y => φ y • e u v) x _ = _
  rw [fderiv_smul_const (hd.differentiable (by simp) x)]
  rfl

variable (P : Presentation B p)

theorem perturbation_lie {a b : Forms P} (ha : Connections P.pieces a)
    (hb : Connections P.pieces (a+b)) (i : Fin P.n) (j : I) :
    ∀ᵐ x ∂μ, value (b i j) x ∈ G.lie := by
  filter_upwards [ha.1 i, hb.1 i, ae_all_iff.mpr fun s => ae_all_iff.mpr fun t =>
    Lp.coeFn_add (sobolevUnderlying (a i j s t)) (sobolevUnderlying (b i j s t))]
    with x hx hy he
  have eq : value ((a+b) i j) x = value (a i j) x + value (b i j) x := Matrix.ext he
  simpa only [eq, add_sub_cancel_left] using G.lie.sub_mem (hy j) (hx j)


/-- Scalar divergence identity. Only the flux and the source need to be
Lie-valued. This allows redundant real coordinates on the ambient matrices. -/
theorem adjoint_coordinate {g : RiemannianMetric M} {a b : Forms P} {z : Data P}
    (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (hz : Target P g a z) (had : Adjoint P g a b z)
    (i : Fin P.n) (L : Mat r →ₗ[ℝ] ℝ) :
    ∀ e ∈ G.lie, (∀ v ∈ G.lie, G.inner v e = L v) → ∀ φ : X → ℝ, HasCompactSupport φ → tsupport φ ⊆ (Ω : Set X) →
      ContDiff ℝ ∞ φ → vanishes Ω fun x =>
        let m := metric P g i x
        Real.sqrt m.det * ((∑ j, ∑ k, m⁻¹ j k *
          (fderiv ℝ φ x (EuclideanSpace.single k 1) * L (value (b i j) x) +
            φ x * G.inner (value (b i j) x) (value (a i k) x * e - e * value (a i k) x))) -
          φ x * L (readData P z i x)) := by
  intro e he hL φ hc hs hd
  have h := had i _ (scalar_test he hc hs hd)
  have aux : ∀ f f' : X → ℝ, vanishes Ω f → f =ᵐ[μ] f' → vanishes Ω f' :=
    fun _ _ h eq => ⟨h.1.congr eq, (integral_congr_ae eq).symm.trans h.2⟩
  refine aux _ _ h ?_
  filter_upwards [hz.1 i, ae_all_iff.mpr (perturbation_lie P ha hb i)] with x hx hy
  dsimp only
  rw [map_smul, smul_eq_mul, hL _ hx]
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [scalar_covTest _ _ hd, map_add, map_smul, map_smul, hL _ (hy j)]
  rfl

open TopologicalSpace
section Component
variable {d : ℕ} {U V : Opens (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def liftTest (h : V ≤ U) (φ : TestSpace ℝ V) : TestSpace ℂ U :=
  let ψ : TestSpace ℝ U := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans h⟩
  TestFunction.postcompCLM Complex.ofRealCLM ψ

private theorem liftTest_word (h : V ≤ U) (φ : TestSpace ℝ V) (l : List (Fin d)) :
    testPartialWord U l (liftTest h φ) = liftTest h (testPartialWord V l φ) := by
  apply DFunLike.ext'
  rw [testPartialWord_coe]
  let L := Complex.ofRealCLM
  change partialWord (L ∘ φ) l = L ∘ (testPartialWord V l φ)
  rw [testPartialWord_coe]
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [partialWord, ih]
    rw [fderiv_comp x L.differentiableAt
      ((partialWord_contDiff φ.contDiff l).differentiable (by simp)).differentiableAt]
    simp

private theorem component_pair (h : V ≤ U) (L : ℂ →L[ℝ] ℝ)
    (u : DomainLp ℂ U p) (φ : TestSpace ℝ V) :
    regularDistribution V (L ∘ u) φ = L (regularDistribution U u (liftTest h φ)) := by
  have hu := domainLp_locallyIntegrable U p u
  have hl : LocallyIntegrableOn (L ∘ u) U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((L.comp_memLp u).locallyIntegrable (Fact.out : 1 ≤ p))
  unfold regularDistribution
  rw [TestFunction.integralAgainstBilinCLM_eq_integral (hl.mono_set h),
    TestFunction.integralAgainstBilinCLM_eq_integral hu]
  change (∫ x, φ x * L (u x)) = L (∫ x, (φ x : ℂ) * u x)
  simp_rw [← Complex.real_smul]
  rw [← L.integral_comp_comm (φ.integrable_smul (hu.mono_set h))]
  simp only [map_smul, smul_eq_mul]

theorem component_distribution (h : V ≤ U) (L : ℂ →L[ℝ] ℝ)
    (u : Sobolev ℂ U 2 p) (α : SobolevIndex d 2) :
    distributionPartial α.val (regularDistribution V (L ∘ sobolevUnderlying u)) =
      regularDistribution V (L ∘ sobolevDerivative u α) := by
  ext φ
  rw [component_pair h, ← sobolev_derivative_distribution U 2 p]
  simp only [distributionPartial, smul_apply, ContinuousLinearMap.comp_apply,
    liftTest_word, component_pair h]
  have e : (-1 : ℂ) ^ α.val.card = (( (-1 : ℝ) ^ α.val.card : ℝ) : ℂ) := by simp
  rw [e, smul_eq_mul, smul_eq_mul, ← Complex.real_smul, map_smul, smul_eq_mul]

open P201Specs.Elliptic.LocalW2p
theorem component_derivative (h : V ≤ U) (L : ℂ →L[ℝ] ℝ)
    (u : Sobolev ℂ U 2 p) {w : Sobolev ℝ V 2 p}
    (hw : RepresentsOn (L ∘ sobolevUnderlying u) w) (α : SobolevIndex d 2) :
    (L ∘ sobolevDerivative u α) =ᵐ[volume.restrict (V : Set (Space d))] sobolevDerivative w α := by
  have hl : LocallyIntegrableOn (L ∘ sobolevDerivative u α) U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((L.comp_memLp _).locallyIntegrable (Fact.out : 1 ≤ p))
  exact (regular_injectivity d ℝ V _ _ (hl.mono_set h)
    (domainLp_locallyIntegrable V p _)).mp ((component_distribution h L u α).symm.trans (hw.2.2 α))

theorem derivative_le_components (h : V ≤ U) (u : Sobolev ℂ U 2 p)
    {v w : Sobolev ℝ V 2 p}
    (hv : RepresentsOn (Complex.reCLM ∘ sobolevUnderlying u) v)
    (hw : RepresentsOn (Complex.imCLM ∘ sobolevUnderlying u) w) (α : SobolevIndex d 2) :
    (eLpNorm (sobolevDerivative u α) p
      ((volume.restrict (U : Set (Space d))).restrict (V : Set (Space d)))).toReal ≤
      ‖v‖ + ‖w‖ := by
  rw [Measure.restrict_restrict_of_subset (show (V : Set (Space d)) ⊆ U from h)]
  let a := sobolevDerivative v α
  let b := sobolevDerivative w α
  let ν := volume.restrict (V : Set (Space d))
  have bound : eLpNorm (sobolevDerivative u α) p ν ≤ eLpNorm a p ν + eLpNorm b p ν := by
    rw [← eLpNorm_norm a (Lp.aestronglyMeasurable a),
        ← eLpNorm_norm b (Lp.aestronglyMeasurable b)]
    refine le_trans ?_ (eLpNorm_add_le (Fact.out : 1 ≤ p))
    apply eLpNorm_mono_ae ((Lp.aestronglyMeasurable _).mono_measure
      (Measure.restrict_mono h le_rfl))
    filter_upwards [component_derivative h _ u hv α, component_derivative h _ u hw α]
      with x hx hy
    change _ ≤ ‖‖sobolevDerivative v α x‖ + ‖sobolevDerivative w α x‖‖
    rw [Real.norm_of_nonneg (by positivity), ← hx, ← hy]
    exact Complex.norm_le_abs_re_add_abs_im _
  have ha := (Lp.memLp a).eLpNorm_ne_top
  have hb := (Lp.memLp b).eLpNorm_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha,hb⟩) bound).trans ?_
  rw [ENNReal.toReal_add ha hb, ← Lp.norm_def, ← Lp.norm_def,
    sobolev_norm V 2 p v, sobolev_norm V 2 p w]
  exact add_le_add (Finset.single_le_sum (fun i _ => norm_nonneg (sobolevDerivative v i)) (Finset.mem_univ α))
    (Finset.single_le_sum (fun i _ => norm_nonneg (sobolevDerivative w i)) (Finset.mem_univ α))
end Component

abbrev Entry (r : ℕ) := Bool × Fin r × Fin r
abbrev entryCount (r : ℕ) := Fintype.card (Entry r)
def entryIndex (r : ℕ) := Fintype.equivFin (Entry r)
def projection (s : Bool) : ℂ →L[ℝ] ℝ := if s then Complex.imCLM else Complex.reCLM

def coordinates (z : Data P) (i : Fin P.n) : InteriorLp.Data 4 (entryCount r) :=
  fun l =>
    let t := (entryIndex r).symm l
    projection t.1 ∘ z i t.2.1 t.2.2

theorem coordinates_bound (z : Data P) (i : Fin P.n) (l : Fin (entryCount r))
    {U : Opens X} (hU : U ≤ Ω) :
    (eLpNorm (coordinates P z i l) p (P201Specs.domainMeasure U)).toReal ≤ ‖z‖ := by
  let t := (entryIndex r).symm l
  let f := z i t.2.1 t.2.2
  have le : P201Specs.domainMeasure U ≤ μ := Measure.restrict_mono hU le_rfl
  have hb : eLpNorm (coordinates P z i l) p (P201Specs.domainMeasure U) ≤ eLpNorm f p μ := by
    refine le_trans (eLpNorm_mono_ae (((projection t.1).comp_memLp f).aestronglyMeasurable.mono_measure le) ?_) (eLpNorm_mono_measure f le)
    apply Filter.Eventually.of_forall
    intro x
    change ‖projection t.1 (f x)‖ ≤ ‖f x‖
    unfold projection
    split
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  refine (ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top hb).trans ?_
  rw [← Lp.norm_def]
  exact (norm_le_pi_norm (z i t.2.1) t.2.2).trans
    ((norm_le_pi_norm (z i) t.2.1).trans (norm_le_pi_norm z i))


theorem coordinates_local (z : Data P) (i : Fin P.n) (l : Fin (entryCount r)) :
    P201Specs.Elliptic.LocalW2p.LocallyMemLp Ω p (coordinates P z i l) := by
  intro U hU
  let t := (entryIndex r).symm l
  exact ((projection t.1).comp_memLp (z i t.2.1 t.2.2)).mono_measure
    (Measure.restrict_mono (subset_closure.trans hU.2) le_rfl)

def mapData (u : Maps P) : Data P := fun i j k => sobolevUnderlying (u i j k)

theorem estimate_coordinates {V U : Opens X} (hV : V ≤ Ω) (hU : U ≤ Ω)
    (i : Fin P.n) (u : Maps P) (z : Data P) {C : ℝ} (hc : 0 ≤ C)
    (he : InteriorLp.Estimate V U p C (coordinates P (mapData P u) i) (coordinates P z i))
    (j k : Fin r) (α : SobolevIndex 4 2) :
    (eLpNorm (sobolevDerivative (u i j k) α) p (μ.restrict (V : Set X))).toReal ≤
      (2 * (C * entryCount r)) * (‖z‖ + ‖mapData P u‖) := by
  obtain ⟨w, hw, hb⟩ := he
  have rep (s : Bool) : P201Specs.Elliptic.LocalW2p.RepresentsOn
      (projection s ∘ sobolevUnderlying (u i j k)) (w (entryIndex r (s,j,k))) := by
    simpa only [coordinates, Equiv.symm_apply_apply, mapData] using hw (entryIndex r (s,j,k))
  have each (l : Fin (entryCount r)) : ‖w l‖ ≤
      C * entryCount r * (‖z‖ + ‖mapData P u‖) := by
    refine (Finset.single_le_sum (fun t _ => norm_nonneg (w t)) (Finset.mem_univ l)).trans
      (hb.trans ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    have aux := Finset.sum_le_sum (s := Finset.univ) fun t _ =>
      add_le_add (coordinates_bound P z i t hU) (coordinates_bound P (mapData P u) i t hU)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using aux
  rw [mul_assoc, two_mul]
  exact (derivative_le_components hV (u i j k) (rep false) (rep true) α).trans
    (add_le_add (each _) (each _))


open P201Specs.Elliptic.LocalW2p

theorem system_estimate (hp : 1 < p.toReal) (i : Fin P.n) {V U : Opens X}
    (hV : RelativelyCompactIn V U) (hU : RelativelyCompactIn U Ω)
    (L : InteriorLp.System Ω (entryCount r)) {lam K : ℝ} (hl : 0 < lam) (hk : 0 ≤ K)
    (hell : L.EllipticOn U lam) (hb : L.BoundedOn U K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Maps P) (z : Data P),
      (∀ l, L.apply (fun m => regularDistribution Ω (coordinates P (mapData P u) i m)) l =
        regularDistribution Ω (coordinates P z i l)) →
      ∀ j k α, (eLpNorm (sobolevDerivative (u i j k) α) p
        (μ.restrict (V : Set X))).toReal ≤ C * (‖z‖ + ‖mapData P u‖) := by
  have htop : p ≠ ⊤ := by
    intro e
    rw [e, ENNReal.toReal_top] at hp
    exact (not_lt_of_ge zero_le_one) hp
  have aux (s : ℝ≥0∞) [Fact (1 ≤ s)] (e : s = ENNReal.ofReal p.toReal) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u f : InteriorLp.Data 4 (entryCount r),
        (∀ l, LocallyMemLp Ω s (u l)) → (∀ l, LocallyMemLp Ω s (f l)) →
        (∀ l, L.apply (fun m => regularDistribution Ω (u m)) l = regularDistribution Ω (f l)) →
          InteriorLp.Estimate V U s C u f := by
    subst s
    obtain ⟨C,hC,est⟩ := InteriorLp.uniformInterior 4 (entryCount r) (by decide)
      p.toReal hp Ω V U hV hU lam K hl hk
    exact ⟨C,hC,est L hell hb⟩
  obtain ⟨C,hC,est⟩ := aux p (ENNReal.ofReal_toReal htop).symm
  have hu : U ≤ Ω := subset_closure.trans hU.2
  have hv : V ≤ U := subset_closure.trans hV.2
  refine ⟨2 * (C * entryCount r), by positivity, ?_⟩
  intro u z he
  exact estimate_coordinates P (hv.trans hu) hu i u z hC
    (est _ _ (coordinates_local P _ i) (coordinates_local P _ i) he)

theorem coefficients_bounded {U : Opens X} (hU : RelativelyCompactIn U Ω)
    {n : ℕ} (L : InteriorLp.System Ω n) : ∃ K, 0 ≤ K ∧ L.BoundedOn U K := by
  let J := (I × I) ⊕ (Fin n × Fin n × I) ⊕ (Fin n × Fin n)
  let f : J → SmoothCoefficient ℝ Ω :=
    Sum.elim (fun t => L.a t.1 t.2)
      (Sum.elim (fun t => L.b t.1 t.2.1 t.2.2) (fun t => L.c t.1 t.2))
  have aux (t : J × Fin 3) : ∃ C : ℝ, ∀ x ∈ closure (U : Set X),
      ‖iteratedFDeriv ℝ t.2.val (f t.1).val x‖ ≤ C := by
    apply hU.1.exists_bound_of_continuousOn
    intro x hx
    exact (((f t.1).property.contDiffAt (Ω.isOpen.mem_nhds (hU.2 hx))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  choose C hc using aux
  let K := ∑ t, |C t|
  have h (j : J) : InteriorLp.JetBound U K (f j) := by
    intro x hx m hm
    let t : J × Fin 3 := (j, ⟨m, by omega⟩)
    exact (hc t x (subset_closure hx)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun s _ => abs_nonneg (C s)) (Finset.mem_univ t)))
  exact ⟨K, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun i j => h (.inl (i,j)),
    fun k l i => h (.inr (.inl (k,l,i))), fun k l => h (.inr (.inr (k,l)))⟩


theorem elliptic_of_positive {U : Opens X} (hU : RelativelyCompactIn U Ω)
    (hne : (U : Set X).Nonempty) {n : ℕ} (L : InteriorLp.System Ω n)
    (hpos : ∀ x ∈ (Ω : Set X), (Matrix.of fun i j => (L.a i j).val x).PosDef) :
    ∃ lam, 0 < lam ∧ L.EllipticOn U lam := by
  let Q (t : X × X) := ∑ i, ∑ j, (L.a i j).val t.1 * t.2 i * t.2 j
  let S := closure (U : Set X) ×ˢ Metric.sphere (0 : X) 1
  have hc : ContinuousOn Q S := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (((L.a i j).property.continuousOn.comp continuousOn_fst
      (fun _ hx => hU.2 hx.1)).mul (by fun_prop)).mul (by fun_prop)
  obtain ⟨t,ht,hmin⟩ := (hU.1.prod (isCompact_sphere (0 : X) 1)).exists_isMinOn
    (hne.closure.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)) hc
  have hn : t.2.ofLp ≠ 0 := by
    intro he
    have ez : t.2 = 0 := PiLp.ext (fun i => congrFun he i)
    have hh := ht.2
    simp [ez] at hh
  have hp := (hpos t.1 (hU.2 ht.1)).dotProduct_mulVec_pos hn
  refine ⟨Q t, ?_, ?_⟩
  · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
      Matrix.of_apply, Finset.mul_sum] at hp
    convert hp using 1
    unfold Q
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  intro x hx ξ
  let v : X := WithLp.toLp 2 ξ
  by_cases hv : v = 0
  · have e : ξ = 0 := congrArg (fun z : X => z.ofLp) hv
    simp [e]
  let w : X := ‖v‖⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm hv
  have hq : Q t ≤ Q (x,w) := hmin (show (x,w) ∈ S from ⟨subset_closure hx,hw⟩)
  have e : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  change Q t * (∑ i, v i ^ 2) ≤ Q (x,v)
  rw [← EuclideanSpace.real_norm_sq_eq]
  refine (mul_le_mul_of_nonneg_right hq (sq_nonneg _)).trans_eq ?_
  conv_rhs => rw [← e]
  simp only [Q, Finset.sum_mul, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem smaller_ball {D : Opens X} {y : X} (hy : y ∈ D) :
    ∃ U : Opens X, y ∈ U ∧ RelativelyCompactIn U D := by
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen.mem_nhds hy)
  refine ⟨⟨Metric.ball y ε, Metric.isOpen_ball⟩, Metric.mem_ball_self hε, ?_, ?_⟩
  · exact (isCompact_closedBall y ε).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  · exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans he

/-- Local estimate with only the construction of the positive principal system
and verification of the distribution equation left to the caller. -/
theorem local_system_estimate (hp : 1 < p.toReal) (i : Fin P.n)
    (L : InteriorLp.System Ω (entryCount r))
    (hpos : ∀ x ∈ (Ω : Set X), (Matrix.of fun i j => (L.a i j).val x).PosDef)
    (y : X) (hy : y ∈ (Ω : Set X)) :
    ∃ V : Set X, ∃ C : ℝ, IsOpen V ∧ y ∈ V ∧ V ⊆ (Ω : Set X) ∧ 0 ≤ C ∧
      ∀ (u : Maps P) (z : Data P),
      (∀ l, L.apply (fun m => regularDistribution Ω (coordinates P (mapData P u) i m)) l =
        regularDistribution Ω (coordinates P z i l)) →
      ∀ j k α, (eLpNorm (sobolevDerivative (u i j k) α) p
        (μ.restrict V)).toReal ≤ C * (‖z‖ + ‖mapData P u‖) := by
  obtain ⟨U,hyU,hU⟩ := smaller_ball (D := Ω) hy
  obtain ⟨V,hyV,hV⟩ := smaller_ball (D := U) hyU
  obtain ⟨K,hK,hb⟩ := coefficients_bounded hU L
  obtain ⟨lam,hl,hell⟩ := elliptic_of_positive hU ⟨y,hyU⟩ L hpos
  obtain ⟨C,hC,est⟩ := system_estimate P hp i hV hU L hl hK hell hb
  exact ⟨V,C,V.isOpen,hyV,fun _ hx => hU.2 (subset_closure (hV.2 (subset_closure hx))),hC,est⟩

theorem smooth_det {D : Set X} {m : X → Matrix I I ℝ}
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) D) :
    ContDiffOn ℝ ∞ (fun x => (m x).det) D := by
  simp only [Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ _
  have prod (s : Finset I) : ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, m x (σ i) i) D := by
    induction s using Finset.induction_on with
    | empty => simp; exact contDiffOn_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hs _ _).mul ih
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp only [h, one_smul]
    exact prod _
  · simp only [h, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact (prod _).neg

theorem metric_coefficients {D : Set X} {m : X → Matrix I I ℝ}
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) D)
    (hp : ∀ x ∈ D, (m x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => Real.sqrt (m x).det) D ∧
      (∀ x ∈ D, 0 < Real.sqrt (m x).det) ∧
      ∀ i j, ContDiffOn ℝ ∞ (fun x => (m x)⁻¹ i j) D := by
  have hd := smooth_det hs
  have hn : ∀ x ∈ D, (m x).det ≠ 0 := fun x hx => (hp x hx).det_pos.ne'
  refine ⟨hd.sqrt hn, fun x hx => Real.sqrt_pos.mpr (hp x hx).det_pos, ?_⟩
  intro i j
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_apply]
  apply (hd.inv hn).mul
  apply smooth_det
  intro k l
  simp only [Matrix.updateRow_apply]
  by_cases e : k = j
  · simp [e]; exact contDiffOn_const
  · simp only [ite_eq_right e]
    exact hs k l


def entryLinear (l : Fin (entryCount r)) : Mat r →ₗ[ℝ] ℝ :=
  let t := (entryIndex r).symm l
  { toFun := fun m => projection t.1 (m t.2.1 t.2.2)
    map_add' := by intros; simp
    map_smul' := by intros; simp only [Matrix.smul_apply, map_smul]; rfl }

def entryUnit (l : Fin (entryCount r)) : Mat r :=
  let t := (entryIndex r).symm l
  Matrix.single t.2.1 t.2.2 (if t.1 then Complex.I else 1)

theorem entry_expansion (m : Mat r) :
    ∑ l : Fin (entryCount r), entryLinear l m • entryUnit l = m := by
  rw [← Equiv.sum_comp (entryIndex r)]
  ext j k : 1
  simp only [entryLinear, entryUnit, Equiv.symm_apply_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.single_apply, projection]
  simp [Complex.real_smul, add_comm, ite_and]

theorem apply_expansion (T : Mat r →ₗ[ℝ] ℝ) (m : Mat r) :
    T m = ∑ l : Fin (entryCount r), T (entryUnit l) * entryLinear l m := by
  conv_lhs => rw [← entry_expansion m]
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]


def bracketMap (a : Mat r) : Mat r →ₗ[ℝ] Mat r where
  toFun m := a * m - m * a
  map_add' := by intros; rw [mul_add, add_mul]; abel
  map_smul' := by intros; rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; rfl

def entryJet (u : Maps P) (i : Fin P.n) (l : Fin (entryCount r)) (j : I) (x : X) :=
  let t := (entryIndex r).symm l
  projection t.1 (sobolevDerivative (u i t.2.1 t.2.2) (⟨{j},by simp⟩ : SobolevIndex 4 2) x)

def flux (u : Maps P) (i : Fin P.n) (A : I → X → Mat r)
    (l : Fin (entryCount r)) (j : I) (x : X) :=
  entryJet P u i l j x + ∑ s : Fin (entryCount r),
    entryLinear l (bracketMap (A j x) (entryUnit s)) * coordinates P (mapData P u) i s x

theorem flux_eq (u : Maps P) (i : Fin P.n) (a : Forms P) (A : I → X → Mat r)
    (x : X) (ha : ∀ j, value (a i j) x = A j x) (l : Fin (entryCount r)) (j : I) :
    entryLinear l (cov P a u i j x) = flux P u i A l j x := by
  unfold cov flux
  rw [map_add, ha]
  exact congrArg (entryJet P u i l j x + ·)
    (apply_expansion ((entryLinear l).comp (bracketMap (A j x))) (value (u i) x))

def testCoupling (G : StructureGroup r) (e a : Mat r) : Mat r →ₗ[ℝ] ℝ :=
  G.inner.flip (bracketMap a e)

/-- The weak equation expressed entirely through real scalar representatives
and their first derivatives. A may be the smooth representative of a. -/
theorem adjoint_flux {g : RiemannianMetric M} {a b : Forms P} {z : Data P}
    {u : Maps P} (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (hc : ∀ i k, ∀ᵐ x ∂μ, value (b i k) x = cov P a u i k x)
    (hz : Target P g a z) (had : Adjoint P g a b z)
    (i : Fin P.n) (A : I → X → Mat r) (hA : ∀ j, ∀ᵐ x ∂μ, value (a i j) x = A j x)
    (l : Fin (entryCount r)) :
    ∀ e ∈ G.lie, (∀ v ∈ G.lie, G.inner v e = entryLinear l v) →
    ∀ φ : TestSpace ℝ Ω, vanishes Ω fun x =>
      let m := metric P g i x
      Real.sqrt m.det * ((∑ j, ∑ k, m⁻¹ j k *
        (fderiv ℝ φ x (EuclideanSpace.single k 1) * flux P u i A l j x +
          φ x * ∑ s : Fin (entryCount r),
            testCoupling G e (A k x) (entryUnit s) * flux P u i A s j x)) -
          φ x * coordinates P z i l x) := by
  intro e he hL φ
  have h := adjoint_coordinate P ha hb hz had i (entryLinear l) e he hL
  have aux : ∀ f f' : X → ℝ, vanishes Ω f → f =ᵐ[μ] f' → vanishes Ω f' :=
    fun _ _ h eq => ⟨h.1.congr eq, (integral_congr_ae eq).symm.trans h.2⟩
  apply aux _ _ (h φ φ.hasCompactSupport φ.tsupport_subset φ.contDiff)
  filter_upwards [ae_all_iff.mpr hA, ae_all_iff.mpr (hc i)] with x hx hy
  dsimp only
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hy, hx, flux_eq P u i a A x hx]
  have eq := apply_expansion (testCoupling G e (A k x)) (cov P a u i j x)
  simp_rw [flux_eq P u i a A x hx] at eq
  rw [← eq]
  rfl

end IndexGeometry.GEO12.ASDSlice

open TopologicalSpace
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace IndexGeometry.GEO12.ASDSlice
namespace Divergence
variable {O : Opens (Space 4)} {n : ℕ}
local notation "C₀" => SmoothCoefficient ℝ O
local notation "T₀" => DistributionSpace ℝ O
local notation "M₀" => distributionMultiplier
local notation "d₀" => distributionPartial
local notation "Vec" => Fin n → T₀

def prod (a b : C₀) : C₀ := ⟨_,a.property.mul b.property⟩
def plus (a b : C₀) : C₀ := ⟨_,a.property.add b.property⟩
def con (O : Opens (Space 4)) (v : ℝ) : SmoothCoefficient ℝ O :=
  ⟨fun _ => v, contDiffOn_const⟩

theorem mprod (a b : C₀) (T : T₀) :
    M₀ (prod a b) T = M₀ a (M₀ b T) := by
  ext φ
  change T (testMultiplier _ φ) = T (testMultiplier b (testMultiplier a φ))
  congr 1
  ext x
  change a.val x * b.val x * φ x = b.val x * (a.val x * φ x)
  ring

theorem mplus (a b : C₀) (T : T₀) :
    M₀ (plus a b) T = M₀ a T + M₀ b T := by
  ext φ
  change T (testMultiplier _ φ) = T (testMultiplier a φ) + T (testMultiplier b φ)
  rw [← map_add]
  congr 1
  ext x
  exact add_mul _ _ _

theorem mcon (v : ℝ) (T : T₀) : M₀ (con O v) T = v • T := by
  ext φ
  change T (testMultiplier _ φ) = v • T φ
  rw [← map_smul]
  rfl

/-- First and zeroth order terms with smooth coefficients independent of the input.
Closure under addition and smooth multiplication lets us collect the terms from
the product rule without choosing a particular ordering for the finite sums. -/
def Lower (F : (Vec) → T₀) : Prop :=
  ∃ (b : Fin n → Fin 4 → C₀) (c : Fin n → C₀), ∀ u,
    F u = ∑ s, ((∑ i, M₀ (b s i) (d₀ {i} (u s))) + M₀ (c s) (u s))

variable {F H : (Fin n → DistributionSpace ℝ O) → DistributionSpace ℝ O}

theorem Lower.add (h : Lower F) (g : Lower H) : Lower (fun u => F u + H u) := by
  obtain ⟨b,c,h⟩ := h
  obtain ⟨e,f,g⟩ := g
  refine ⟨fun s i => plus (b s i) (e s i), fun s => plus (c s) (f s), fun u => ?_⟩
  simp only [h,g,mplus,Finset.sum_add_distrib]
  abel

theorem Lower.mul (h : Lower F) (a : C₀) : Lower (fun u => M₀ a (F u)) := by
  obtain ⟨b,c,h⟩ := h
  refine ⟨fun s i => prod a (b s i), fun s => prod a (c s), fun u => ?_⟩
  simp only [h,mprod,map_sum,map_add]

theorem Lower.neg (h : Lower F) : Lower (fun u => -F u) := by
  simpa only [mcon,neg_smul,one_smul] using h.mul (con O (-1))

theorem Lower.sum {ι : Type} [Fintype ι] {G : ι → (Vec) → T₀} (h : ∀ i, Lower (G i)) :
    Lower (fun u => ∑ i, G i u) := by
  classical
  suffices ∀ s : Finset ι, Lower (fun u => ∑ i ∈ s, G i u) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => con O 0, fun _ => con O 0, fun u => ?_⟩
    simp [mcon]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem lower_value (l : Fin n) : Lower (O := O) (fun u => u l) := by
  refine ⟨fun _ _ => con O 0, fun s => con O (if s = l then 1 else 0), fun u => ?_⟩
  simp [mcon, ite_smul]

theorem lower_deriv (l : Fin n) (j : Fin 4) : Lower (O := O) (fun u => d₀ {j} (u l)) := by
  refine ⟨fun s i => con O (if s = l ∧ i = j then 1 else 0), fun _ => con O 0, fun u => ?_⟩
  simp [mcon, ite_smul, ite_and]

theorem diff_sum {ι : Type} [Fintype ι] (j : Fin 4) (f : ι → T₀) :
    d₀ {j} (∑ i, f i) = ∑ i, d₀ {j} (f i) := by
  let L : T₀ →+ T₀ := {
                         toFun := d₀ {j}
                         map_zero' := by ext; simp [distributionPartial]
                         map_add' := distributionPartial_add _ }
  exact map_sum L _ _

def flow (D : Fin 4 → Fin n → Fin n → C₀) (u : Vec) (l : Fin n) (j : Fin 4) :=
  d₀ {j} (u l) + ∑ s, M₀ (D j l s) (u s)

theorem lower_flow (D : Fin 4 → Fin n → Fin n → C₀) (l : Fin n) (j : Fin 4) :
    Lower (fun u => flow D u l j) := by
  unfold flow
  apply Lower.add (lower_deriv l j)
  apply Lower.sum
  intro s
  exact (lower_value s).mul _

theorem lower_div (D : Fin 4 → Fin n → Fin n → C₀) (l : Fin n) (j k : Fin 4) (a : C₀) :
    Lower (fun u => d₀ {k} (M₀ a (flow D u l j)) - M₀ a (d₀ {j,k} (u l))) := by
  have eq : ({j,k} : MultiIndex 4) = {k} + {j} := by rw [add_comm]; rfl
  have de (u : Vec) : d₀ {k} (flow D u l j) = d₀ {j,k} (u l) +
      ∑ s, d₀ {k} (M₀ (D j l s) (u s)) := by
    rw [flow,distributionPartial_add,diff_sum,eq,derivative_add 4 ℝ O]
  have cancel (x y z : T₀) : x + (y + z) - y = x + z := by abel
  simp only [distributionMultiplier_productRule,de,map_add,cancel]
  apply Lower.add
  · exact (lower_flow D l j).mul _
  apply Lower.mul
  apply Lower.sum
  intro s
  exact ((lower_value s).mul _).add ((lower_deriv s k).mul _)


/-- Coordinate data for the covariant Laplacian. D acts on the section,
and R is the coupling obtained by differentiating the test section. -/
structure Fields (O : Opens (Space 4)) (n : ℕ) where
  rho : SmoothCoefficient ℝ O
  pos : ∀ x ∈ (O : Set (Space 4)), 0 < rho.val x
  g : Fin 4 → Fin 4 → SmoothCoefficient ℝ O
  D : Fin 4 → Fin n → Fin n → SmoothCoefficient ℝ O
  R : Fin 4 → Fin n → Fin n → SmoothCoefficient ℝ O

namespace Fields
variable (W : Fields O n)

def weight (j k : Fin 4) := prod W.rho (W.g j k)
def invDensity : C₀ := ⟨_, W.rho.property.inv (fun x hx => (W.pos x hx).ne')⟩

theorem undo (T : T₀) : M₀ W.invDensity (M₀ W.rho T) = T := by
  ext φ
  change T (testMultiplier W.rho (testMultiplier W.invDensity φ)) = T φ
  congr 1
  ext x
  change W.rho.val x * ((W.rho.val x)⁻¹ * φ x) = φ x
  by_cases hx : x ∈ (O : Set (Space 4))
  · exact mul_inv_cancel_left₀ (W.pos x hx).ne' _
  · simp [φ.zero_on_compl hx]

def term (u : Vec) (l : Fin n) (j k : Fin 4) : T₀ :=
  -d₀ {k} (M₀ (W.weight j k) (flow W.D u l j)) +
    M₀ (W.weight j k) (∑ s, M₀ (W.R k l s) (flow W.D u s j))

def op (u : Vec) (l : Fin n) : T₀ := ∑ j, ∑ k, W.term u l j k

/-- After division by the volume density, subtracting the principal part
of the divergence operator leaves only first and zeroth derivatives. -/
theorem remainder (l : Fin n) :
    Lower (fun u => M₀ W.invDensity (W.op u l) +
      ∑ j, ∑ k, M₀ (W.g j k) (d₀ {j,k} (u l))) := by
  simp only [op,map_sum,← Finset.sum_add_distrib]
  apply Lower.sum
  intro j
  apply Lower.sum
  intro k
  have eq (u : Vec) :
      M₀ W.invDensity (W.term u l j k) + M₀ (W.g j k) (d₀ {j,k} (u l)) =
      M₀ W.invDensity (-(d₀ {k} (M₀ (W.weight j k) (flow W.D u l j)) -
        M₀ (W.weight j k) (d₀ {j,k} (u l))) +
        M₀ (W.weight j k) (∑ s, M₀ (W.R k l s) (flow W.D u s j))) := by
    unfold term
    rw [map_add,map_add,map_neg,map_neg,map_sub]
    simp only [weight,mprod,undo]
    abel
  simp only [eq]
  apply Lower.mul
  apply Lower.add (lower_div W.D l j k _).neg
  apply Lower.mul
  apply Lower.sum
  intro s
  exact (lower_flow W.D s j).mul _

end Fields

/-- Keep integrability with each pairing so that finite sums and subtraction
of the source term are justified even on an open domain. -/
def Eval (O : Opens (Space 4)) (v : ℝ) (f : Space 4 → ℝ) : Prop :=
  IntegrableOn f (O : Set (Space 4)) ∧ v = ∫ x in O, f x

theorem Eval.add {v w : ℝ} {f g : Space 4 → ℝ} (h : Eval O v f) (k : Eval O w g) :
    Eval O (v+w) (fun x => f x + g x) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1,h.2,k.2]⟩

theorem Eval.sum {ι : Type} [Fintype ι] {v : ι → ℝ} {f : ι → Space 4 → ℝ}
    (h : ∀ i, Eval O (v i) (f i)) : Eval O (∑ i, v i) (fun x => ∑ i, f i x) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

def Pairs (T : T₀) (f : Space 4 → ℝ) :=
  ∀ φ : TestSpace ℝ O, Eval O (T φ) (fun x => φ x * f x)

theorem regular_pairs {f : Space 4 → ℝ} (h : LocallyIntegrableOn f O volume) :
    Pairs (regularDistribution O f) f := by
  intro φ
  refine ⟨(φ.integrable_smul h).integrableOn,?_⟩
  rw [regular_pairing 4 ℝ O _ h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

theorem Pairs.add {S T : T₀} {f g : Space 4 → ℝ} (h : Pairs S f) (k : Pairs T g) :
    Pairs (S+T) (fun x => f x + g x) := by
  intro φ
  simp only [mul_add]
  exact (h φ).add (k φ)

theorem Pairs.mul {T : T₀} {f : Space 4 → ℝ} (h : Pairs T f) (a : C₀) :
    Pairs (M₀ a T) (fun x => a.val x * f x) := by
  intro φ
  have e : (fun x => φ x * (a.val x * f x)) = fun x => testMultiplier a φ x * f x := by
    ext x
    rw [testMultiplier_apply,mul_assoc,mul_left_comm]
  rw [e]
  exact h _

theorem Pairs.sum {ι : Type} [Fintype ι] {T : ι → T₀} {f : ι → Space 4 → ℝ}
    (h : ∀ i, Pairs (T i) (f i)) : Pairs (∑ i, T i) (fun x => ∑ i, f i x) := by
  intro φ
  simp only [Finset.mul_sum,sum_apply]
  exact Eval.sum (fun i => h i φ)

theorem flow_pairs (W : Fields O n) (u : Vec) (f : Fin n → Space 4 → ℝ)
    (df : Fin n → Fin 4 → Space 4 → ℝ)
    (h : ∀ l, Pairs (u l) (f l)) (hd : ∀ l j, Pairs (d₀ {j} (u l)) (df l j))
    (l : Fin n) (j : Fin 4) :
    Pairs (flow W.D u l j) (fun x => df l j x + ∑ s, (W.D j l s).val x * f s x) :=
  (hd l j).add (Pairs.sum (fun s => (h s).mul (W.D j l s)))

open IndexGeometry.GEO12
namespace Fields
variable (W : Fields O n)

theorem normal :
    ∃ L : InteriorLp.System O n, L.a = W.g ∧
      ∀ (u : Vec) l, L.apply u l = M₀ W.invDensity (W.op u l) := by
  choose b c h using W.remainder
  refine ⟨⟨W.g,b,c⟩,rfl,fun u l => ?_⟩
  unfold InteriorLp.System.apply
  simp only [P201Specs.distributionMultiply,P201Specs.distributionDerivative]
  rw [← h l u]
  exact (show ∀ x y : T₀, -x + (y + x) = y from fun x y => by abel) _ _

theorem term_eval (u : Vec) (F : Fin n → Fin 4 → Space 4 → ℝ)
    (hf : ∀ l j, Pairs (flow W.D u l j) (F l j))
    (l : Fin n) (φ : TestSpace ℝ O) (j k : Fin 4) :
    Eval O (W.term u l j k φ) (fun x => W.rho.val x * ((W.g j k).val x *
      (fderiv ℝ φ x (EuclideanSpace.single k 1) * F l j x +
        φ x * ∑ s, (W.R k l s).val x * F s j x))) := by
  have h := (((hf l j).mul (W.weight j k)) (testPartialWord O [k] φ)).add
    (((Pairs.sum fun s => (hf s j).mul (W.R k l s)).mul (W.weight j k)) φ)
  simp only [term,add_apply,neg_apply,distributionPartial_singleton_apply,neg_neg]
  convert h using 1
  funext x
  rw [testPartialWord_coe]
  simp only [partialWord, coordinateVector, EuclideanSpace.basisFun_apply, weight, prod]
  ring

theorem weak_eq (u : Vec) (F : Fin n → Fin 4 → Space 4 → ℝ)
    (hf : ∀ l j, Pairs (flow W.D u l j) (F l j))
    (l : Fin n) (z : Space 4 → ℝ) (hz : LocallyIntegrableOn z O volume)
    (he : ∀ φ : TestSpace ℝ O, (∫ x in O, W.rho.val x *
      ((∑ j, ∑ k, (W.g j k).val x *
        (fderiv ℝ φ x (EuclideanSpace.single k 1) * F l j x +
         φ x * ∑ s, (W.R k l s).val x * F s j x)) - φ x * z x)) = 0) :
    M₀ W.invDensity (W.op u l) = regularDistribution O z := by
  suffices W.op u l = M₀ W.rho (regularDistribution O z) by rw [this,W.undo]
  ext φ
  have a := Eval.sum (fun j => Eval.sum (fun k => W.term_eval u F hf l φ j k))
  have b := (regular_pairs hz).mul W.rho φ
  simp only [op,sum_apply]
  rw [a.2,b.2,← sub_eq_zero,← integral_sub a.1 b.1,← he φ]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [mul_sub,Finset.mul_sum]
  ring
end Fields
end Divergence
end IndexGeometry.GEO12.ASDSlice
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas Divergence
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : Presentation B p)

theorem smooth_linear_entry {a : X → Mat r}
    (ha : ∀ j k, ContDiffOn ℝ ∞ (fun x => a x j k) (Ω : Set X))
    (L : Mat r →ₗ[ℝ] ℝ) : ContDiffOn ℝ ∞ (fun x => L (a x)) (Ω : Set X) := by
  simp_rw [fun x => apply_expansion L (a x)]
  apply ContDiffOn.sum
  intro s _
  let t := (entryIndex r).symm s
  exact contDiffOn_const.mul ((projection t.1).contDiff.comp_contDiffOn (ha t.2.1 t.2.2))

theorem smooth_bracket {a : X → Mat r}
    (ha : ∀ j k, ContDiffOn ℝ ∞ (fun x => a x j k) (Ω : Set X))
    (L : Mat r →ₗ[ℝ] ℝ) (e : Mat r) :
    ContDiffOn ℝ ∞ (fun x => L (bracketMap (a x) e)) (Ω : Set X) := by
  apply (smooth_linear_entry ha (L.comp (bracketMap e))).neg.congr
  intro x _
  change L (a x * e - e * a x) = -L (e * a x - a x * e)
  rw [← map_neg, neg_sub]

theorem projected_local (s : Bool) (z : DomainLp ℂ Ω p) :
    LocallyIntegrableOn (projection s ∘ z) (Ω : Set X) volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict
    (((projection s).comp_memLp z).locallyIntegrable (Fact.out : 1 ≤ p))

theorem coord_local_integrable (z : Data P) (i : Fin P.n) (l : Fin (entryCount r)) :
    LocallyIntegrableOn (coordinates P z i l) (Ω : Set X) volume :=
  projected_local _ _

theorem jet_pairs (u : Maps P) (i : Fin P.n) (l : Fin (entryCount r)) (j : I) :
    Pairs (distributionPartial {j} (regularDistribution Ω (coordinates P (mapData P u) i l)))
      (entryJet P u i l j) := by
  let t := (entryIndex r).symm l
  have eq := component_distribution (le_refl Ω) (projection t.1) (u i t.2.1 t.2.2)
    (⟨{j},by simp⟩ : SobolevIndex 4 2)
  unfold coordinates mapData
  rw [eq]
  exact regular_pairs (projected_local _ _)

open private GaugeSpaces.Background.partIn GaugeSpaces.Background.smoothPart from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

set_option maxHeartbeats 2400000 in
/-- Interior derivative bound for the weak slice equation on each chart. -/
theorem interior_estimate : Specs.IndexGeometry.GEO12.ASDSliceEstimateInterior.estimate := by
  intro M _ r G B g o dim A hA q _ hq _ P a ha hsm hpos i y hy
  have hsub : (Ω : Set X) ⊆ (P.patch i).D :=
    Metric.ball_subset_closedBall.trans (P.patch i).large
  let a₀ := GaugeSpaces.Background.partIn A (P.patch i)
  have has (k : I) (s t : Fin r) :
      ContDiffOn ℝ ∞ (fun x => a₀ k x s t) (Ω : Set X) :=
    (GaugeSpaces.Background.smoothPart A (P.patch i) hA.1 k s t).mono hsub
  let m := metric P g i
  obtain ⟨hr,hp,hi⟩ := metric_coefficients (m := m) (hsm i) (hpos i)
  choose e he hel using fun l : Fin (entryCount r) => lie_dual_test G (entryLinear l)
  let W : Fields Ω (entryCount r) :=
    { rho := ⟨_,hr.mono hsub⟩
      pos := fun x hx => hp x (hsub hx)
      g := fun j k => ⟨_,(hi j k).mono hsub⟩
      D := fun j l s => ⟨_,smooth_bracket (has j) (entryLinear l) (entryUnit s)⟩
      R := fun k l s => ⟨_,smooth_bracket (has k) (G.inner (entryUnit s)) (e l)⟩ }
  obtain ⟨L,hg,hL⟩ := W.normal
  have hpd (x : X) (hx : x ∈ (Ω : Set X)) :
      (Matrix.of fun j k => (L.a j k).val x).PosDef := by
    rw [hg]
    exact (hpos i x (hsub hx)).inv
  have hq' : 1 < (q : ℝ≥0∞).toReal := by
    rw [ENNReal.coe_toReal]
    exact_mod_cast (show (1 : ℝ≥0) < q by exact lt_trans (by norm_num) hq)
  obtain ⟨V,C,hV,hyV,hVO,hC,est⟩ := local_system_estimate P hq' i L hpd y hy
  refine ⟨V,C,hV,hyV,hVO,hC,?_⟩
  intro u _ _ b hb hc z hz had
  apply est u z
  intro l
  rw [hL]
  let U := fun s => regularDistribution Ω (coordinates P (mapData P u) i s)
  have hf (s : Fin (entryCount r)) (j : I) :
      Pairs (flow W.D U s j) (flux P u i a₀ s j) :=
    flow_pairs W U (coordinates P (mapData P u) i) (entryJet P u i)
      (fun t => regular_pairs (coord_local_integrable P _ i t)) (jet_pairs P u i) s j
  apply W.weak_eq U (flux P u i a₀) hf l (coordinates P z i l)
    (coord_local_integrable P z i l)
  intro φ
  exact (adjoint_flux P ha.1 hb hc hz had i a₀ (ha.2 i) l (e l) (he l) (hel l) φ).2

end IndexGeometry.GEO12.ASDSlice
