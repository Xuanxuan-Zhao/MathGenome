import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0208
import MathGenome.Internal.RiemannianGeometry01.Geo0701.JacobiSegments
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.NoInteriorConjugate

set_option autoImplicit false

namespace Geo0701.C0208

open Specs.Geo0701.C0208
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.CurveConnectionData
  P202.ExponentialJacobiData P202.GeodesicData P202.IndexLemmaData P202.JacobiData
  P202.LeviCivitaData P202.MetricData P202.NoInteriorConjugateData P202.SecondVariationData
open P202.Geometry P202.Geometry.GeodesicCriticalityCorners
open Set Filter
open scoped Topology

universe u

theorem endpoint : endpointType.{u} := IndexLemma.endpoint

theorem index_lemma : indexLemmaType.{u} := IndexLemma.index_lemma

theorem positive_definite : positiveDefiniteType.{u} := IndexLemma.positive_definite

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private noncomputable def fieldAlongTrace {γ δ : ℝ → M} {U : Set ℝ}
    (h : EqOn γ δ U) (V : (t : ℝ) → TangentSpace S (γ t))
    (t : ℝ) : TangentSpace S (δ t) := by
  classical
  exact if ht : t ∈ U then cast (congrArg (TangentSpace S) (h ht)) (V t) else 0

private theorem fieldAlongTrace_heq {γ δ : ℝ → M} {U : Set ℝ}
    (h : EqOn γ δ U) (V : (t : ℝ) → TangentSpace S (γ t))
    {t : ℝ} (ht : t ∈ U) : HEq (V t) (fieldAlongTrace h V t) := by
  classical
  rw [fieldAlongTrace, dite_eq_left ht]
  exact (cast_heq _ _).symm

private theorem zero_iff {p q : M} (h : p = q)
    {v : TangentSpace S p} {w : TangentSpace S q} (hw : HEq v w) :
    v = 0 ↔ w = 0 := by
  cases h
  cases hw
  rfl

private theorem piecewiseC1_congr {γ δ : ℝ → M} {a b : ℝ}
    {V : (t : ℝ) → TangentSpace S (γ t)} {W : (t : ℝ) → TangentSpace S (δ t)}
    (hbase : EqOn γ δ (Icc a b)) (hVW : ∀ t ∈ Icc a b, HEq (V t) (W t))
    (hV : PiecewiseC1FieldOn γ V a b) : PiecewiseC1FieldOn δ W a b := by
  obtain ⟨k, node, hmono, ha, hb, hpieces⟩ := hV
  refine ⟨k, node, hmono, ha, hb, ?_⟩
  intro i
  have hsub : Icc (node i.castSucc) (node i.succ) ⊆ Icc a b := by
    apply Icc_subset_Icc
    · exact ha ▸ hmono.monotone (Fin.zero_le _)
    · exact hb ▸ hmono.monotone (Fin.le_last _)
  intro t ht
  obtain ⟨U, hU, frame, hmem, v, hv, hval, hnear⟩ := hpieces i t ht
  have hc := coefficientsAlong_congr_eqOn frame hbase hVW
  refine ⟨U, hU, frame, hbase (hsub ht) ▸ hmem, v, hv, (hc (hsub ht)).symm.trans hval, ?_⟩
  have hcoeff : coefficientsAlong frame δ W =ᶠ[𝓝[Icc (node i.castSucc) (node i.succ)] t]
      coefficientsAlong frame γ V :=
    mem_of_superset self_mem_nhdsWithin (fun s hs => (hc (hsub hs)).symm)
  exact hcoeff.trans hnear

private theorem derivative_heq {γ δ : ℝ → M} {a b t : ℝ}
    (C : Connection (tangentBundle S)) (hab : a < b) (ht : t ∈ Icc a b)
    {V : (s : ℝ) → TangentSpace S (γ s)} {W : (s : ℝ) → TangentSpace S (δ s)}
    (hbase : EqOn γ δ (Icc a b)) (hVW : ∀ s ∈ Icc a b, HEq (V s) (W s)) :
    HEq (covariantDerivativeWithin C γ V (Icc a b) t)
      (covariantDerivativeWithin C δ W (Icc a b) t) := by
  classical
  by_cases hv : ∃ D, HasCovariantDerivativeWithinAt C γ V (Icc a b) t D
  · have hd := hasCovariantDerivativeWithinAt_congr_eqOn C ht hbase hVW
      (CurveCovariantDerivative.covariantDerivativeWithin_spec C hv)
    rw [CurveCovariantDerivative.covariantDerivativeWithin_eq C ht (uniqueDiffOn_Icc hab t ht) hd]
    exact (cast_heq _ _).symm
  · have hw : ¬ ∃ D, HasCovariantDerivativeWithinAt C δ W (Icc a b) t D := by
      rintro ⟨D, hD⟩
      exact hv ⟨_, hasCovariantDerivativeWithinAt_congr_eqOn C ht hbase.symm
        (fun s hs => (hVW s hs).symm) hD⟩
    simp only [covariantDerivativeWithin, dite_eq_right hv, dite_eq_right hw]
    exact (cast_heq (congrArg (TangentSpace S) (hbase ht))
      (0 : TangentSpace S (γ t))).symm.trans
        (heq_of_eq (cast_tangent_zero (S := S) (hbase ht)))

private theorem indexIntegrand_eq_at (g : RiemannianMetric S) (R : CurvatureTensor S)
    {p q : M} (h : p = q) {v d T : TangentSpace S p} {w e U : TangentSpace S q}
    (hv : HEq v w) (hd : HEq d e) (hT : HEq T U) :
    pairing g p d d - pairing g p (R.val p v T T) v =
      pairing g q e e - pairing g q (R.val q w U U) w := by
  cases h
  cases hv
  cases hd
  cases hT
  rfl

private theorem indexForm_congr_trace (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S) {a b : ℝ} (hab : a < b)
    {γ δ : ℝ → M} (hbase : EqOn γ δ (Icc a b))
    {V : (t : ℝ) → TangentSpace S (γ t)} {W : (t : ℝ) → TangentSpace S (δ t)}
    (hVW : ∀ t ∈ Icc a b, HEq (V t) (W t)) :
    indexForm g C R γ a b V V = indexForm g C R δ a b W W := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  intro t ht
  exact indexIntegrand_eq_at g R (hbase ht) (hVW t ht)
    (derivative_heq C hab ht hbase hVW)
    (segmentVelocity_heq_of_eqOn (F := fun z => γ z.2) (G := fun z => δ z.2) hab ht hbase)

theorem segment_index_lemma : segmentIndexLemmaType.{u} := by
  intro n M _ S g C hC R hR γ b hb hγ hnc
  obtain ⟨I, q, hsub, hq, htrace⟩ := (GeodesicSegments.affine_iff_extension C γ hb).mp hγ
  let δ := fun t => (q t).1
  have hbase : EqOn γ δ (Icc 0 b) := fun _ ht => (congrArg Sigma.fst (htrace ht)).symm
  have h0 : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have hb' : b ∈ Icc 0 b := right_mem_Icc.mpr hb.le
  have hnonconj (t : ℝ) (ht : t ∈ Ioc 0 b) (htI : t ∈ I.carrier) :
      ¬ ConjugateAlong S C R I q ⟨0, hsub h0⟩ ⟨t, htI⟩ := by
    have hsmall : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
    exact fun h => hnc t ht
      ((JacobiSegments.conjugate_iff g C hC R hR I q hq ht.1
        (hsmall.trans hsub) γ (hbase.mono hsmall)).mpr h)
  constructor
  · intro z
    let z' : TangentSpace S (δ b) := cast (congrArg (TangentSpace S) (hbase hb')) z
    have hz : HEq z z' := (cast_heq _ _).symm
    obtain ⟨J', hJ', hJ'0, hJ'b, huniq, hmin⟩ :=
      index_lemma S g C hC R hR I q hq (hsub h0) b hb hsub hnonconj z'
    let J := fieldAlongTrace hbase.symm J'
    have hJtrace (t : ℝ) (ht : t ∈ Icc 0 b) : HEq (J t) (J' t) :=
      (fieldAlongTrace_heq hbase.symm J' ht).symm
    have hJ : IsSegmentJacobiField C R γ 0 b J :=
      (JacobiSegments.field_congr C R hb hbase hJtrace).mpr
        (NoInteriorConjugate.segment_jacobi_of_open C R hq hb hsub hJ')
    refine ⟨J, hJ, (zero_iff (hbase h0) (hJtrace 0 h0)).mpr hJ'0, ?_, ?_, ?_⟩
    · exact eq_of_heq ((hJtrace b hb').trans ((heq_of_eq hJ'b).trans hz.symm))
    · intro K hK hK0 hKb
      let K' := fieldAlongTrace hbase K
      have hKt (t : ℝ) (ht : t ∈ Icc 0 b) : HEq (K t) (K' t) :=
        fieldAlongTrace_heq hbase K ht
      obtain ⟨D, hKD⟩ := (JacobiSegments.field_congr C R hb hbase hKt).mp hK
      obtain ⟨L, E, hLE, htraceL, _⟩ :=
        (JacobiSegments.extension g C hC R hR I q hq hb hsub K' D).mp hKD
      have hK'0 := (zero_iff (hbase h0) (hKt 0 h0)).mp hK0
      have hK'b : K' b = z' :=
        eq_of_heq ((hKt b hb').symm.trans ((heq_of_eq hKb).trans hz))
      have hL := huniq L ⟨E, hLE⟩ ((htraceL 0 h0).1.trans hK'0)
        ((htraceL b hb').1.trans hK'b)
      intro t ht
      exact eq_of_heq ((hKt t ht).trans
        ((heq_of_eq ((htraceL t ht).1.symm.trans (hL t (hsub ht)))).trans
          (hJtrace t ht).symm))
    · intro V hV hV0 hVb
      let V' := fieldAlongTrace hbase V
      have hVt (t : ℝ) (ht : t ∈ Icc 0 b) : HEq (V t) (V' t) :=
        fieldAlongTrace_heq hbase V ht
      have hV'0 := (zero_iff (hbase h0) (hVt 0 h0)).mp hV0
      have hV'b : V' b = z' :=
        eq_of_heq ((hVt b hb').symm.trans ((heq_of_eq hVb).trans hz))
      obtain ⟨hle, heq⟩ := hmin V' (piecewiseC1_congr hbase hVt hV) hV'0 hV'b
      rw [indexForm_congr_trace g C R hb hbase hJtrace, indexForm_congr_trace g C R hb hbase hVt]
      refine ⟨hle, heq.trans ⟨?_, ?_⟩⟩
      · intro h t ht
        exact eq_of_heq ((hVt t ht).trans ((heq_of_eq (h t ht)).trans (hJtrace t ht).symm))
      · intro h t ht
        exact eq_of_heq ((hVt t ht).symm.trans ((heq_of_eq (h t ht)).trans (hJtrace t ht)))
  · intro V hV hV0 hVb hne
    let V' := fieldAlongTrace hbase V
    have hVt (t : ℝ) (ht : t ∈ Icc 0 b) : HEq (V t) (V' t) :=
      fieldAlongTrace_heq hbase V ht
    rw [indexForm_congr_trace g C R hb hbase hVt]
    apply positive_definite S g C hC R hR I q hq (hsub h0) b hb hsub hnonconj V'
      (piecewiseC1_congr hbase hVt hV) ((zero_iff (hbase h0) (hVt 0 h0)).mp hV0)
      ((zero_iff (hbase hb') (hVt b hb')).mp hVb)
    obtain ⟨t, ht, hnt⟩ := hne
    exact ⟨t, ht, hnt ∘ (zero_iff (hbase ht) (hVt t ht)).mpr⟩

end Geo0701.C0208
