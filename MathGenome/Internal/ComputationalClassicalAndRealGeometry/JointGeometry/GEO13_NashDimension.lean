import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_NashDimension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartTaylor
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_02
import MathGenome.Internal.AlgebraCore.P103.Ch06.AffineDimension
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

namespace JointGeometry.NashDimension

open Set Filter Function
open JointGeometry.Nash
open Specs.GEO13_ChartTaylor Specs.JointGeometry.RealAffine
open scoped Topology

noncomputable section

open private JointGeometry.Nash.polynomial_graph JointGeometry.Nash.semialgebraic_graph_comp
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01
open private JointGeometry.ChartTaylor.chart_germ_zero_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartTaylor

private theorem chart_coordinate_relation {n d : ℕ} {M : Set (Euclidean n)} {p : M}
    (c : CenteredChart (d := d) M p) (j : Fin n) :
    ∃ P : Poly (d + 1), P ≠ 0 ∧
      ∀ t ∈ c.image,
        MvPolynomial.eval (Fin.snoc (coordinates d t) (coordinates n (c.param t) j)) P = 0 := by
  let U := coordinates d '' c.image
  let f (x : Fin d → ℝ) := coordinates n (c.param ((coordinates d).symm x)) j
  have hU : IsOpen U := (coordinates d).toHomeomorph.isOpenMap _ c.image_open
  have hA : AnalyticOnNhd ℝ f U := by
    rintro x ⟨t, ht, rfl⟩
    have ha : AnalyticAt ℝ c.param ((coordinates d).symm (coordinates d t)) := by
      simpa using c.param_analytic t ht
    exact (((ContinuousLinearMap.proj j).comp (coordinates n).toContinuousLinearMap).analyticAt
      _).comp (ha.comp ((coordinates d).symm.analyticAt _))
  let q : Fin 1 → Poly n := fun _ => MvPolynomial.X j
  let g (x : (M ∩ c.neighborhood : Set (Euclidean n))) : (univ : Set (Euclidean 1)) :=
    ⟨polynomialMap q x.val, mem_univ _⟩
  have hg : HasSemialgebraicGraph g :=
    JointGeometry.Nash.polynomial_graph q (fun _ _ => mem_univ _) c.nash.2.2.1.2
  have hG := JointGeometry.Nash.semialgebraic_graph_comp c.nash.2.2.2.2 hg
  have hF : OrderedRing.IsSemialgebraicMap (S := U) (fun x (_ : Fin 1) => f x.val) := by
    change OrderedRing.IsSemialgebraicMap (S := U) _ at hG
    convert hG using 1
    funext x i
    have hx : (coordinates d).symm x.val ∈ c.image := by
      obtain ⟨t, ht, he⟩ := x.property
      rwa [← he, ContinuousLinearEquiv.symm_apply_apply]
    simp [f, g, polynomialMap, q, c.param_eq ⟨_, hx⟩]
  obtain ⟨P, hP, hrel⟩ :=
    (GEO13_D01_02.algebraicCharacterization f hU c.nash.2.1.2 hA).mp hF
  exact ⟨P, hP, fun t ht => by simpa [f] using hrel (coordinates d t) ⟨t, ht, rfl⟩⟩

private def shiftedCoordinate {n d : ℕ} {M : Set (Euclidean n)} {p : M}
    (c : CenteredChart (d := d) M p) (i : Fin d) : Poly n :=
  MvPolynomial.X (c.indices i) - MvPolynomial.C (coordinates n p.val (c.indices i))

private theorem chart_basis {n d : ℕ} {M : Set (Euclidean n)}
    (hM : IsAffineNashManifoldOfDim M d) (hconn : IsConnected M)
    (p : M) (c : CenteredChart (d := d) M p) :
    let W := zariskiClosure (coordinates n '' M)
    let A := coordRing W
    let mk : Poly n →ₐ[ℝ] A := Ideal.Quotient.mkₐ ℝ (vanishingIdeal W)
    IsTranscendenceBasis ℝ (fun i => mk (shiftedCoordinate c i)) := by
  dsimp only
  let W := zariskiClosure (coordinates n '' M)
  let A := coordRing W
  let mk := Ideal.Quotient.mkₐ ℝ (vanishingIdeal W)
  let t (i : Fin d) : A := mk (shiftedCoordinate c i)
  obtain ⟨T, hTinj, _, _, hT, hzero⟩ := ChartTaylor.chartTaylor hM hconn p c
  let : IsDomain (Series d) := NoZeroDivisors.to_isDomain (Series d)
  let : IsDomain A := hTinj.isDomain T.toRingHom
  let coe : Poly d →ₐ[ℝ] Series d :=
    { MvPolynomial.coeToMvPowerSeries.ringHom with
      commutes' := MvPolynomial.coe_C }
  have ht : AlgebraicIndependent ℝ t := by
    rw [algebraicIndependent_iff_injective_aeval]
    have he : T.comp (MvPolynomial.aeval t) = coe := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
      exact (hT i).trans (MvPolynomial.coe_X i).symm
    have hinj : Injective coe := MvPolynomial.coe_injective _ _
    have hf : Injective (T.comp (MvPolynomial.aeval t)) := he ▸ hinj
    exact fun _ _ h => hf (congrArg T h)
  apply ht.isTranscendenceBasis_iff_isAlgebraic.mpr
  let B := Algebra.adjoin ℝ (range t)
  have hcoord (j : Fin n) : IsAlgebraic B (mk (MvPolynomial.X j)) := by
    obtain ⟨P, hP, hrel⟩ := chart_coordinate_relation c j
    let Q : Poly n := MvPolynomial.aeval (Fin.snoc (shiftedCoordinate c) (MvPolynomial.X j)) P
    have hQ : mk Q = 0 := by
      apply hTinj
      rw [map_zero]
      apply (hzero Q).2
      apply (JointGeometry.ChartTaylor.chart_germ_zero_iff c Q).mp
      filter_upwards [c.image_open.mem_nhds c.zero_mem] with v hv
      have he (i : Fin d) :
          MvPolynomial.eval (coordinates n (c.param v)) (shiftedCoordinate c i) =
            coordinates d v i := by
        have h := c.coordinates_eq (c.equiv.symm ⟨v, hv⟩) i
        rw [c.equiv.apply_symm_apply] at h
        simpa [shiftedCoordinate, c.param_eq ⟨v, hv⟩] using h.symm
      have hev (i : Fin (d + 1)) :
          MvPolynomial.eval (coordinates n (c.param v))
            ((Fin.snoc (shiftedCoordinate c) (MvPolynomial.X j) : Fin (d + 1) → Poly n) i) =
            (Fin.snoc (coordinates d v) (coordinates n (c.param v) j) : Fin (d + 1) → ℝ) i := by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp
        · simpa using he i
      change MvPolynomial.aeval (coordinates n (c.param v))
        (MvPolynomial.aeval (Fin.snoc (shiftedCoordinate c) (MvPolynomial.X j)) P) = 0
      rw [MvPolynomial.comp_aeval_apply]
      simpa only [Function.comp_def, MvPolynomial.aeval_eq_eval, hev] using hrel v hv
    have hrel' : MvPolynomial.aeval (Fin.snoc t (mk (MvPolynomial.X j))) P = 0 := by
      change mk (MvPolynomial.aeval (Fin.snoc (shiftedCoordinate c) (MvPolynomial.X j)) P) = 0 at hQ
      rw [MvPolynomial.comp_aeval_apply] at hQ
      have eq : Fin.snoc t (mk (MvPolynomial.X j)) =
          (fun i => mk ((Fin.snoc (shiftedCoordinate c) (MvPolynomial.X j) : Fin (d + 1) → Poly n) i)) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [t]
      rw [eq]
      exact hQ
    by_contra h
    have hInd := (ht.option_iff_transcendental (mk (MvPolynomial.X j))).2 h
    have hInd' : AlgebraicIndependent ℝ (Fin.snoc t (mk (MvPolynomial.X j))) := by
      convert hInd.comp (finSuccEquiv' (Fin.last d)) (finSuccEquiv' (Fin.last d)).injective using 1
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [finSuccEquiv'_at]
      · simp [finSuccEquiv'_last_apply_castSucc]
    apply hP
    exact (algebraicIndependent_iff_injective_aeval.mp hInd') (by simpa using hrel')
  constructor
  intro a
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ (vanishingIdeal W) a
  induction P using MvPolynomial.induction_on with
  | C r =>
    exact isAlgebraic_algebraMap (⟨algebraMap ℝ A r, B.algebraMap_mem r⟩ : B)
  | add P Q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X P i hp =>
    simpa only [map_mul] using hp.mul (hcoord i)

theorem nashDimension : Specs.GEO13_NashDimension.NashDimension := by
  intro n d M hM hconn
  dsimp only
  let W := zariskiClosure (coordinates n '' M)
  let A := coordRing W
  obtain ⟨x, hx⟩ := hconn.nonempty
  let p : M := ⟨x, hx⟩
  obtain ⟨c⟩ := ChartTaylor.centeredCharts hM p
  obtain ⟨T, hT, _⟩ := ChartTaylor.chartTaylor hM hconn p c
  let : IsDomain (Series d) := NoZeroDivisors.to_isDomain (Series d)
  let : IsDomain A := hT.isDomain T.toRingHom
  let : Algebra.FiniteType ℝ A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℝ (vanishingIdeal W))
      (Ideal.Quotient.mkₐ_surjective ℝ _)
  let : Algebra.IsAlgebraic A (FractionRing A) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors A)
  have hbase (q : M) (e : CenteredChart (d := d) M q) :
      IsTranscendenceBasis ℝ (fun i => algebraMap A (FractionRing A)
        (Ideal.Quotient.mk (vanishingIdeal W) (shiftedCoordinate e i))) :=
    (chart_basis hM hconn q e).algebraMap_comp
  have hrank : Algebra.trdeg ℝ (FractionRing A) = (d : Cardinal) := by
    simpa using (hbase p c).cardinalMk_eq_trdeg.symm
  have hdim := P103.Ch06.AffineDimension.domain_dimension ℝ A
  exact ⟨inferInstance, by simpa [hrank] using hdim, hrank, hbase⟩

end

end JointGeometry.NashDimension
