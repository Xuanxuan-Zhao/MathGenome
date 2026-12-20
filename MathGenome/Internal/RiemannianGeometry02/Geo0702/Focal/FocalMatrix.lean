import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalMatrix
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.IndexParts
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionGeometry
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

noncomputable section

namespace Geo0702.Focal.FocalMatrix

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.MetricData P202.LeviCivitaData
  P202.CurvatureData P202.GeodesicData P202.GaussWeingartenData P202.Geometry
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.FocalMatrix
open Specs.Geo0702.Index.ParallelReduction

open private singlePartition from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData
open private jacobi_c1On from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.IndexParts
open private jet jet_spec jet_add jet_smul clamped_parallel
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction

universe u

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  {D : EmbeddedSubmanifold S T f g h} {b : ℝ}

private abbrev tangentProjection (D : EmbeddedSubmanifold S T f g h) :=
  Specs.Geo0702.Immersion.ImmersionData.tangentProjection
    D.immersion D.geometry.ambientMetric D.geometry.splitting

private abbrev normalProjection (D : EmbeddedSubmanifold S T f g h) :=
  Specs.Geo0702.Immersion.ImmersionData.normalProjection
    D.immersion D.geometry.ambientMetric D.geometry.splitting

private theorem represents : RepresentsCurvature D.geometry.ambientLeviCivita (ambientCurvature D) :=
  CurvatureAlgebra.curvatureFiber_apply D.geometry.ambientLeviCivita

private theorem phase_transport (q r : Phase T) (e : q = r)
    (v w : TangentSpace T q.1) :
    let E : TangentSpace T q.1 ≃ₗ[ℝ] TangentSpace T r.1 :=
      Eq.rec (motive := fun p _ => TangentSpace T q.1 ≃ₗ[ℝ] TangentSpace T p)
        (LinearEquiv.refl ℝ _) (congrArg (fun z : Phase T => z.1) e)
    pairing h r.1 (E v) (E w) = pairing h q.1 v w ∧ E q.2 = r.2 := by
  cases e
  exact ⟨rfl, rfl⟩

variable (c : NormalSegment D b)

private theorem initial_isometry (v w : TangentSpace T (c.segment.phase c.segment.left).1) :
    pairing h (f c.point) (c.initialFiber v) (c.initialFiber w) =
      pairing h (c.segment.phase c.segment.left).1 v w :=
  (phase_transport _ _ c.starts v w).1

private theorem initial_velocity :
    c.initialFiber (c.segment.phase c.segment.left).2 = c.normal.val :=
  (phase_transport (h := h) _ _ c.starts 0 0).2

private theorem pairing_projection (z : TangentSpace T (f c.point))
    (v : TangentSpace S c.point) :
    pairing h (f c.point) z (D.immersion.differential c.point v) = pairing g c.point (tangentProjection D c.point z) v := by
  letI := (Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion).space.topology
  have hp := GaussWeingarten.pairing_tangentProjection D.immersion
    (Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion)
    D.geometry.ambientMetric D.geometry.splitting g
    (fun p x y => by rw [D.geometry.ambientForm]; exact D.geometry.isometric p x y)
    c.point z v
  rw [D.geometry.ambientForm] at hp
  exact hp

private theorem projection_split (z : TangentSpace T (f c.point)) :
    D.immersion.differential c.point (tangentProjection D c.point z) + (normalProjection D c.point z).val = z :=
  GaussWeingarten.projection_decomposition D.immersion
    (Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion)
    D.geometry.ambientMetric D.geometry.splitting c.point z

private theorem projection_image (v : TangentSpace S c.point) :
    tangentProjection D c.point (D.immersion.differential c.point v) = v :=
  GaussWeingarten.tangentProjection_image D.immersion
    (Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion)
    D.geometry.ambientMetric D.geometry.splitting c.point v

private theorem projection_normal
    (v : Specs.Geo0702.Immersion.ImmersionData.NormalFiber D.immersion
      D.geometry.ambientMetric c.point) :
    tangentProjection D c.point v.val = 0 :=
  GaussWeingarten.tangentProjection_normal D.immersion
    (Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion)
    D.geometry.ambientMetric D.geometry.splitting c.point v

private theorem pairing_neg_left (g : RiemannianMetric S) (p : M) (x y : TangentSpace S p) :
    pairing g p (-x) y = -pairing g p x y := by
  letI : AddCommGroup (TangentSpace S p) :=
    Submodule.addCommGroup (pointDerivations (germEvaluation S p))
  exact LinearMap.BilinForm.neg_left (R₁ := ℝ) (M₁ := TangentSpace S p)
    (B₁ := pairing g p) x y

theorem focalGreen : FocalGreen.{u} := by
  intro n m M N _ _ S T f g h D b c J V hJV
  have hreg := jacobi_c1On c.segment h D.geometry.isAmbientLeviCivita (ambientCurvature D) (represents (D := D)) J V hJV.1
  let P := singlePartition c.segment.ordered
  have hJ : J ∈ piecewiseC1Fields c.segment := by
    apply (mem_piecewiseC1Fields c.segment J).mpr
    refine ⟨P.interiorNodes, P.node, P.strictMono, P.first, P.last, ?_⟩
    intro i
    have hi : i = (0 : Fin (P.interiorNodes + 1)) :=
      Fin.ext (Nat.lt_one_iff.mp (show i.val < 1 from i.isLt))
    subst i
    exact hreg
  let U : c.admissibleFields := ⟨⟨J, hJ⟩, hJV.2.1⟩
  refine ⟨U, rfl, fun W => ?_⟩
  have hW : W.val.val ∈ c.normalFields := W.property
  obtain ⟨x, hx⟩ :=
    ((Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c W.val.val).mp hW).2
  have hproj : c.initialProjection W.val.val = x := by
    change tangentProjection D c.point (c.initialValue W.val.val) = x
    rw [← hx, projection_image]
  have hpair : pairing h (c.segment.phase c.segment.left).1
      (V c.segment.left) (W.val.val c.segment.left) =
      -pairing g c.point (D.geometry.shape c.point c.normal (c.initialProjection J))
        (c.initialProjection W.val.val) := by
    rw [← initial_isometry c]
    change pairing h (f c.point) (c.initialValue V) (c.initialValue W.val.val) = _
    rw [← hx, pairing_projection c]
    change pairing g c.point (c.initialProjection V) x = _
    rw [hJV.2.2]
    change pairing g c.point (-(D.geometry.shape c.point c.normal (c.initialProjection J))) x = _
    rw [hproj]
    exact pairing_neg_left g c.point _ _
  have hgreen := Geo0702.Index.IndexParts.jacobiGreen h D.geometry.isAmbientLeviCivita
    (ambientCurvature D) (represents (D := D)) le_rfl J V W.val hJV.1
  have ha : projIcc 0 b c.segment.ordered.le 0 = c.segment.left :=
    projIcc_of_mem c.segment.ordered.le c.segment.left.property
  have hb : projIcc 0 b c.segment.ordered.le b = c.segment.right :=
    projIcc_of_mem c.segment.ordered.le c.segment.right.property
  rw [Geo0702.Focal.FocalData.NormalSegment.focalIndexForm_apply]
  change indexIntegral h (ambientCurvature D) c.segment J W.val.val - _ = _
  rw [hgreen]
  dsimp only [baseCurve, extendField]
  rw [ite_eq_left (show 0 ≤ b ∧ b ≤ b from ⟨c.segment.ordered.le, le_rfl⟩),
    ite_eq_left (show (0 : ℝ) ≤ 0 ∧ 0 ≤ b from ⟨le_rfl, c.segment.ordered.le⟩)]
  let trace := fun t : Icc (0 : ℝ) b =>
    pairing h (c.segment.phase t).1 (V t) (W.val.val t)
  change trace (projIcc 0 b c.segment.ordered.le b) -
    trace (projIcc 0 b c.segment.ordered.le 0) -
      pairing g c.point (D.geometry.shape c.point c.normal (c.initialProjection J))
        (c.initialProjection W.val.val) = trace c.segment.right
  rw [ha, hb]
  change trace c.segment.left = _ at hpair
  rw [hpair]
  ring


private theorem const_on_interval {s : ℝ → ℝ} (hb : 0 < b)
    (hs : ∀ t ∈ Icc 0 b, HasDerivWithinAt s 0 (Icc 0 b) t) :
    ∀ t ∈ Icc 0 b, s t = s 0 :=
  constant_of_derivWithin_zero (fun t ht => (hs t ht).differentiableWithinAt)
    (fun t ht => (hs t (mem_Icc_of_Ico ht)).derivWithin
      (uniqueDiffOn_Icc hb t (mem_Icc_of_Ico ht)))

private theorem dot_derivative {x y : ℝ → Euclidean m} {x' y' : Euclidean m}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' s t)
    (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun r => dot (x r) (y r))
      (dot x' (y t) + dot (x t) y') s t := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ =>
    (hasDerivWithinAt_pi.mp hx i).mul (hasDerivWithinAt_pi.mp hy i)

private theorem dot_neg_left (x y : Euclidean m) : dot (-x) y = -dot x y := by
  simp [dot, neg_mul, Finset.sum_neg_distrib]

private theorem dot_neg_right (x y : Euclidean m) : dot x (-y) = -dot x y := by
  simp [dot, mul_neg, Finset.sum_neg_distrib]

private theorem jet_unique (J V W : c.segment.Field)
    (hV : c.segment.IsJacobiJet (ambientCurvature D) J V) (hW : c.segment.IsJacobiJet (ambientCurvature D) J W) : V = W := by
  funext t
  have he := CurveCovariantDerivative.covariantDerivative_unique D.geometry.ambientLeviCivita t.property
    (uniqueDiffOn_Icc c.segment.ordered t.val t.property)
    (hV t.val t.property).1 (hW t.val t.property).1
  change V (projIcc 0 b c.segment.ordered.le t.val) =
    W (projIcc 0 b c.segment.ordered.le t.val) at he
  rwa [projIcc_of_mem c.segment.ordered.le t.property] at he

private def jetMap : jacobiFields c.segment (ambientCurvature D) →ₗ[ℝ] c.segment.Field where
  toFun := jet c.segment
  map_add' J K := jet_unique c _ _ _ (jet_spec c.segment (J + K)) (jet_add c.segment J K)
  map_smul' a J := jet_unique c _ _ _ (jet_spec c.segment (a • J)) (jet_smul c.segment a J)

private theorem tangent_perpendicular (x : TangentSpace S c.point) :
    pairing h (f c.point) c.normal.val (D.immersion.differential c.point x) = 0 := by
  rw [pairing_projection c, projection_normal c, LinearMap.BilinForm.zero_left]

theorem focalMatrix : FocalMatrix.{u} := by
  classical
  intro n m M N _ _ S T f g h D b c
  rcases c with ⟨p, ν, γ, starts, unit⟩
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  have hγ : γ = restrictSegmentValue D.geometry.ambientLeviCivita I q hq γ.ordered hsub := by
    cases γ with
    | mk ordered phase hext =>
      dsimp [restrictSegmentValue] at heq ⊢
      congr 1
      exact funext (fun t => (heq t).symm)
  generalize γ.ordered = hb at *
  subst γ
  let γ := restrictSegmentValue D.geometry.ambientLeviCivita I q hq hb hsub
  let c : NormalSegment D b := ⟨p, ν, γ, starts, unit⟩
  have hC := D.geometry.isAmbientLeviCivita
  have h0 : (0 : ℝ) ∈ Icc 0 b := γ.left.property
  have h0I := hsub h0
  obtain ⟨F, hF⟩ := Geo0702.Index.ParallelReduction.exists_adaptedFrame h hC I q hq h0I
  obtain ⟨i, hi⟩ := hF (unit γ.left)
  let P := fun t : Icc (0 : ℝ) b => F.atTime t.val
  let E := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).ker
  let X := fun J : γ.Field => clampCoordinates γ (coordinates γ P J)
  let rad := radial (ambientCurvature D) q F.atTime
  have X_at (J : γ.Field) (t : Icc (0 : ℝ) b) : X J t.val = (P t).symm (J t) := by
    show (P (projIcc 0 b hb.le t.val)).symm (J (projIcc 0 b hb.le t.val)) = _
    rw [projIcc_of_mem hb.le t.property]
  have orth (t : Icc (0 : ℝ) b) (x : Euclidean m) :
      (pairing h (γ.phase t).1 (γ.phase t).2 (P t x) = 0 ↔ x i = 0) ∧
        rad t.val x i = 0 := by
    change (pairing h (q t.val).1 (q t.val).2 (P t x) = 0 ↔ x i = 0) ∧ _
    rw [show pairing h (q t.val).1 (q t.val).2 (P t x) =
      pairing h (q t.val).1 (P t x) (q t.val).2 from h.symmetric _ _ _]
    exact Geo0702.Index.ParallelReduction.radial_normal h hC (ambientCurvature D) (represents (D := D)) F
      (hsub t.property) i (hi _ (hsub t.property)) x
  have ode (J V : γ.Field) (hJV : γ.IsJacobiJet (ambientCurvature D) J V) (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivWithinAt (X J) (X V t) (Icc 0 b) t ∧
        HasDerivWithinAt (X V) (-(rad t (X J t))) (Icc 0 b) t :=
    (Geo0702.Index.ParallelReduction.jacobi_jet_iff h hq hb hsub F hC (ambientCurvature D) J V).mp hJV t ht
  have normal_jet (J V : γ.Field) (hJV : γ.IsJacobiJet (ambientCurvature D) J V)
      (hJ : X J 0 i = 0) (hV : X V 0 i = 0) :
      ∀ t ∈ Icc 0 b, X J t i = 0 ∧ X V t i = 0 := by
    have dV (t : ℝ) (ht : t ∈ Icc 0 b) :
        HasDerivWithinAt (fun s => X V s i) 0 (Icc 0 b) t := by
      have hd := hasDerivWithinAt_pi.mp (ode J V hJV t ht).2 i
      have hz := (orth ⟨t, ht⟩ (X J t)).2
      simpa only [Pi.neg_apply, hz, neg_zero] using hd
    have vzero (t : ℝ) (ht : t ∈ Icc 0 b) : X V t i = 0 :=
      (const_on_interval hb dV t ht).trans hV
    have dJ (t : ℝ) (ht : t ∈ Icc 0 b) :
        HasDerivWithinAt (fun s => X J s i) 0 (Icc 0 b) t :=
      vzero t ht ▸ hasDerivWithinAt_pi.mp (ode J V hJV t ht).1 i
    exact fun t ht => ⟨(const_on_interval hb dJ t ht).trans hJ, vzero t ht⟩
  have jet_perp (J V : γ.Field) (hJV : γ.IsJacobiJet (ambientCurvature D) J V)
      (hJ : ∀ t : Icc (0 : ℝ) b, (P t).symm (J t) i = 0) :
      ∀ t : Icc (0 : ℝ) b, (P t).symm (V t) i = 0 := by
    intro t
    have hX : EqOn (fun s => X J s i) (fun _ => 0) (Icc 0 b) := by
      intro s hs
      exact (congrFun (X_at J ⟨s, hs⟩) i).trans (hJ ⟨s, hs⟩)
    have hD := (hasDerivWithinAt_const t.val (Icc 0 b) (0 : ℝ)).congr hX (hX t.property)
    rw [← X_at V t]
    have hd := hasDerivWithinAt_pi.mp (ode J V hJV t.val t.property).1 i
    have hu := uniqueDiffOn_Icc hb t.val t.property
    exact (hd.derivWithin hu).symm.trans (hD.derivWithin hu)
  let K := (P γ.left).trans c.initialFiber
  let T₀ := (tangentProjection D p).comp (K.toLinearMap.comp E.subtype)
  let Z₀ := (normalProjection D p).comp (K.toLinearMap.comp E.subtype)
  let x₀ := (D.immersion.differential p).comp T₀
  letI : AddCommGroup (TangentSpace T (f p)) :=
    Submodule.addCommGroup (pointDerivations (germEvaluation T (f p)))
  let y₀ : E →ₗ[ℝ] TangentSpace T (f p) := -((D.immersion.differential p).comp ((D.geometry.shape p ν).comp T₀)) +
    (Specs.Geo0702.Immersion.ImmersionData.NormalFiber D.immersion
      D.geometry.ambientMetric p).subtype.comp Z₀
  have complete₀ (v : E) : x₀ v + (Z₀ v).val = K v.val :=
    projection_split c (K v.val)
  have perp_K (v : E) : pairing h (f p) ν.val (K v.val) = 0 := by
    change pairing h (f c.point) c.normal.val (c.initialFiber (P γ.left v.val)) = 0
    rw [← initial_velocity c, initial_isometry c]
    exact (orth γ.left v.val).1.mpr v.property
  have perp_x (v : E) : pairing h (f p) ν.val (x₀ v) = 0 :=
    tangent_perpendicular c (T₀ v)
  have perp_y (v : E) : pairing h (f p) ν.val (y₀ v) = 0 := by
    have hz := congrArg (pairing h (f p) ν.val) (complete₀ v)
    rw [map_add, perp_x v, zero_add, perp_K v] at hz
    change pairing h (f p) ν.val (-(D.immersion.differential p (D.geometry.shape p ν (T₀ v))) + (Z₀ v).val) = 0
    rw [map_add, map_neg, tangent_perpendicular c, hz, neg_zero, add_zero]
  obtain ⟨e, hdata⟩ := Geo0702.Index.ParallelReduction.jacobiInitialData h D.geometry.ambientLeviCivita hC (ambientCurvature D) (represents (D := D)) γ
  let data := ((c.initialFiber.symm.toLinearMap).comp x₀).prod
    ((c.initialFiber.symm.toLinearMap).comp y₀)
  let sol := e.symm.toLinearMap.comp data
  let vel := (jetMap c).comp sol
  have solJet (v : E) : γ.IsJacobiJet (ambientCurvature D) (sol v).val (vel v) :=
    jet_spec γ (sol v)
  have solData (v : E) :
      c.initialValue (sol v).val = x₀ v ∧ c.initialValue (vel v) = y₀ v := by
    have hJ := hdata (sol v) (vel v) (solJet v)
    change e (e.symm (data v)) = _ at hJ
    rw [e.apply_symm_apply] at hJ
    have h₁ := congrArg (fun z => c.initialFiber z.1) hJ
    have h₂ := congrArg (fun z => c.initialFiber z.2) hJ
    exact ⟨h₁.symm.trans (c.initialFiber.apply_symm_apply _),
      h₂.symm.trans (c.initialFiber.apply_symm_apply _)⟩
  have start_perp (U : γ.Field)
      (hU : pairing h (f p) ν.val (c.initialValue U) = 0) : X U 0 i = 0 := by
    change X U γ.left.val i = 0
    rw [X_at U γ.left]
    apply (orth γ.left _).1.mp
    rw [LinearEquiv.apply_symm_apply, ← initial_isometry c, initial_velocity c]
    exact hU
  have solPerp (v : E) (t : Icc (0 : ℝ) b) :
      (P t).symm ((sol v).val t) i = 0 ∧ (P t).symm (vel v t) i = 0 := by
    have hJ := start_perp (sol v).val ((solData v).1.symm ▸ perp_x v)
    have hV := start_perp (vel v) ((solData v).2.symm ▸ perp_y v)
    rw [← X_at (sol v).val t, ← X_at (vel v) t]
    exact normal_jet _ _ (solJet v) hJ hV t.val t.property
  let ev (t : Icc (0 : ℝ) b) : γ.Field →ₗ[ℝ] TangentSpace T (γ.phase t).1 :=
    LinearMap.proj t
  let A (t : Icc (0 : ℝ) b) : E →ₗ[ℝ] E :=
    (((P t).symm.toLinearMap.comp (ev t)).comp
      ((jacobiFields γ (ambientCurvature D)).subtype.comp sol)).codRestrict E (fun v => by
        change (P t).symm ((sol v).val t) i = 0
        exact (solPerp v t).1)
  let B (t : Icc (0 : ℝ) b) : E →ₗ[ℝ] E :=
    (((P t).symm.toLinearMap.comp (ev t)).comp vel).codRestrict E (fun v => by
      change (P t).symm (vel v t) i = 0
      exact (solPerp v t).2)
  have evalA (v : E) (t : Icc (0 : ℝ) b) : P t (A t v).val = (sol v).val t :=
    (P t).apply_symm_apply _
  have evalB (v : E) (t : Icc (0 : ℝ) b) : P t (B t v).val = vel v t :=
    (P t).apply_symm_apply _
  have normalSol (v : E) : c.IsNormalJacobiJet (sol v).val (vel v) := by
    refine ⟨solJet v, (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c _).mpr
      ⟨fun t => ?_, ?_⟩, ?_⟩
    · rw [← evalA v t]
      exact (orth t _).1.mpr (A t v).property
    · exact ⟨T₀ v, (solData v).1.symm⟩
    · change tangentProjection D p (c.initialValue (vel v)) =
        -D.geometry.shape p ν (tangentProjection D p (c.initialValue (sol v).val))
      rw [(solData v).1, (solData v).2]
      change tangentProjection D p (-(D.immersion.differential p (D.geometry.shape p ν (T₀ v))) + (Z₀ v).val) =
        -D.geometry.shape p ν (tangentProjection D p (D.immersion.differential p (T₀ v)))
      rw [map_add, map_neg, projection_image c, projection_image c, projection_normal c, add_zero]
  have reconstruct (J V : γ.Field) (hJV : c.IsNormalJacobiJet J V) :
      ∃ v : E, (sol v).val = J ∧ vel v = V := by
    obtain ⟨hperp, x, hx⟩ :=
      (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c J).mp hJV.2.1
    have hx' : c.initialValue J = D.immersion.differential p x := hx.symm
    have hV := jet_perp J V hJV.1 (fun t => (orth t _).1.mp (by
      simpa only [LinearEquiv.apply_symm_apply] using hperp t))
    let v₀ := (P γ.left).symm (J γ.left) + (P γ.left).symm (V γ.left) -
      (P γ.left).symm (c.initialFiber.symm (D.immersion.differential p (tangentProjection D p (c.initialValue V))))
    have htanzero : (P γ.left).symm
        (c.initialFiber.symm (D.immersion.differential p (tangentProjection D p (c.initialValue V)))) i = 0 := by
      apply (orth γ.left _).1.mp
      rw [LinearEquiv.apply_symm_apply, ← initial_isometry c, initial_velocity c,
        LinearEquiv.apply_symm_apply]
      exact tangent_perpendicular c _
    let v : E := ⟨v₀, by
      change (P γ.left).symm (J γ.left) i + (P γ.left).symm (V γ.left) i -
        (P γ.left).symm (c.initialFiber.symm (D.immersion.differential p (tangentProjection D p (c.initialValue V)))) i = 0
      have hz : (P γ.left).symm (J γ.left) i = 0 :=
        (orth γ.left _).1.mp (by
          simpa only [LinearEquiv.apply_symm_apply] using hperp γ.left)
      rw [hz, hV γ.left, htanzero, zero_add, sub_zero]⟩
    have hv : K v.val = D.immersion.differential p x + (normalProjection D p (c.initialValue V)).val := by
      change c.initialFiber (P γ.left v₀) = _
      dsimp only [v₀]
      simp only [map_add, map_sub, LinearEquiv.apply_symm_apply]
      change c.initialValue J + c.initialValue V - D.immersion.differential p (tangentProjection D p (c.initialValue V)) = _
      rw [hx']
      have hs := projection_split c (c.initialValue V)
      calc
        _ = D.immersion.differential p x + (D.immersion.differential p (tangentProjection D p (c.initialValue V)) + (normalProjection D p (c.initialValue V)).val) -
            D.immersion.differential p (tangentProjection D p (c.initialValue V)) :=
          congrArg (fun z => D.immersion.differential p x + z - D.immersion.differential p (tangentProjection D p (c.initialValue V))) hs.symm
        _ = _ := by abel
    have hT : T₀ v = x := by
      change tangentProjection D p (K v.val) = x
      rw [hv, map_add, projection_image c, projection_normal c, add_zero]
    have hx₀ : x₀ v = c.initialValue J := by
      change D.immersion.differential p (T₀ v) = c.initialValue J
      rw [hT, hx']
    have hZ : (Z₀ v).val = (normalProjection D p (c.initialValue V)).val := by
      apply add_left_cancel (a := D.immersion.differential p x)
      have hs := complete₀ v
      rwa [show x₀ v = D.immersion.differential p x from hx₀.trans hx', hv] at hs
    have hy₀ : y₀ v = c.initialValue V := by
      change -(D.immersion.differential p (D.geometry.shape p ν (T₀ v))) + (Z₀ v).val = _
      rw [hT, hZ, ← map_neg]
      have hpro := hJV.2.2
      change tangentProjection D p (c.initialValue V) = -D.geometry.shape p ν (tangentProjection D p (c.initialValue J)) at hpro
      rw [hx', projection_image c] at hpro
      rw [← hpro]
      exact projection_split c _
    let J' : jacobiFields γ (ambientCurvature D) := ⟨J, V, hJV.1⟩
    have hs : sol v = J' := by
      apply e.injective
      rw [hdata _ _ (solJet v), hdata J' V hJV.1]
      refine Prod.ext (c.initialFiber.injective ((solData v).1.trans hx₀))
        (c.initialFiber.injective ((solData v).2.trans hy₀))
    refine ⟨v, congrArg Subtype.val hs, ?_⟩
    apply jet_unique c J
    · have hfield : (sol v).val = J := congrArg Subtype.val hs
      rw [← hfield]
      exact solJet v
    · exact hJV.1
  have sol_inj : Function.Injective sol := by
    intro v w hsol
    have hp : x₀ v = x₀ w := (solData v).1.symm.trans ((congrArg (fun J : jacobiFields γ (ambientCurvature D) => c.initialValue J.val) hsol).trans
      (solData w).1)
    have hv : vel v = vel w := congrArg (jetMap c) hsol
    have hq : y₀ v = y₀ w := (solData v).2.symm.trans ((congrArg c.initialValue hv).trans (solData w).2)
    have hT : T₀ v = T₀ w := by
      calc
        T₀ v = tangentProjection D p (x₀ v) := (projection_image c _).symm
        _ = tangentProjection D p (x₀ w) := congrArg (tangentProjection D p) hp
        _ = T₀ w := projection_image c _
    have hZ : (Z₀ v).val = (Z₀ w).val := by
      change -(D.immersion.differential p (D.geometry.shape p ν (T₀ v))) + (Z₀ v).val =
        -(D.immersion.differential p (D.geometry.shape p ν (T₀ w))) + (Z₀ w).val at hq
      rw [hT] at hq
      exact add_left_cancel hq
    apply Subtype.ext
    apply K.injective
    rw [← complete₀ v, ← complete₀ w, hp, hZ]
  have col_deriv (v : E) (t : Icc (0 : ℝ) b) :
      HasDerivWithinAt (clampCoordinates γ (fun s => (A s v).val)) (B t v).val
          (Icc 0 b) t.val ∧
        HasDerivWithinAt (clampCoordinates γ (fun s => (B s v).val))
          (-(rad t.val (A t v).val)) (Icc 0 b) t.val := by
    have hd := ode _ _ (solJet v) t.val t.property
    rw [X_at (vel v) t, X_at (sol v).val t] at hd
    exact hd
  refine ⟨P, i, A, B, fun t => F.orthonormal t.val (hsub t.property),
    fun t => hi t.val (hsub t.property), ?_, ?_, col_deriv, ?_, ?_, ?_⟩
  · intro x t ht
    exact clamped_parallel h hq hb hsub F Subset.rfl ht x
  · intro v
    change c.initialFiber (P γ.left (A γ.left v).val) = x₀ v ∧
      c.initialFiber (P γ.left (B γ.left v).val) = y₀ v
    rw [evalA v γ.left, evalB v γ.left]
    exact solData v
  · intro J V
    constructor
    · intro hJV
      obtain ⟨v, hJ, hV⟩ := reconstruct J V hJV
      refine ⟨v, ⟨fun t => (congrFun hJ t).symm.trans (evalA v t).symm,
        fun t => (congrFun hV t).symm.trans (evalB v t).symm⟩, ?_⟩
      intro w hw
      apply sol_inj
      apply Subtype.ext
      funext t
      exact (evalA w t).symm.trans ((hw.1 t).symm.trans (congrFun hJ t).symm)
    · rintro ⟨v, ⟨hJ, hV⟩, _⟩
      have hJ' : J = (sol v).val := funext fun t => (hJ t).trans (evalA v t)
      have hV' : V = vel v := funext fun t => (hV t).trans (evalB v t)
      simpa only [hJ', hV'] using normalSol v
  · intro t ht
    constructor
    · rintro hinj ⟨_, J, ⟨V, hJV⟩, hne, hzero⟩
      obtain ⟨v, hJ, _⟩ := reconstruct J V hJV
      have hz : A t v = 0 := by
        apply Subtype.ext
        apply (P t).injective
        simpa only [evalA, hJ, Submodule.coe_zero, map_zero] using hzero
      have hv : v = 0 := hinj.1 (hz.trans (map_zero _).symm)
      apply hne
      rw [← hJ, hv, map_zero]
      rfl
    · intro hn
      have hinj : Function.Injective (A t) := by
        apply LinearMap.ker_eq_bot.mp
        apply LinearMap.ker_eq_bot'.mpr
        intro v hv
        by_contra hne
        apply hn
        refine ⟨ht, (sol v).val, ⟨vel v, normalSol v⟩, ?_, ?_⟩
        · intro hz
          apply hne
          apply sol_inj
          rw [map_zero]
          exact Subtype.ext hz
        · rw [← evalA, hv, Submodule.coe_zero, map_zero]
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · intro t v w
    let x := fun v : E => clampCoordinates γ (fun s => (A s v).val)
    let y := fun v : E => clampCoordinates γ (fun s => (B s v).val)
    have hx (v : E) (r : Icc (0 : ℝ) b) : x v r.val = (A r v).val := by
      change (A (projIcc 0 b hb.le r.val) v).val = _
      rw [projIcc_of_mem hb.le r.property]
    have hy (v : E) (r : Icc (0 : ℝ) b) : y v r.val = (B r v).val := by
      change (B (projIcc 0 b hb.le r.val) v).val = _
      rw [projIcc_of_mem hb.le r.property]
    let W := fun s : ℝ => dot (x v s) (y w s) - dot (y v s) (x w s)
    have dW (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivWithinAt W 0 (Icc 0 b) s := by
      let r : Icc (0 : ℝ) b := ⟨s, hs⟩
      have hv := col_deriv v r
      have hw := col_deriv w r
      have hd := (dot_derivative hv.1 hw.2).sub (dot_derivative hv.2 hw.1)
      change HasDerivWithinAt W
        (dot (B r v).val (y w r.val) + dot (x v r.val) (-(rad r.val (A r w).val)) -
          (dot (-(rad r.val (A r v).val)) (x w r.val) +
            dot (y v r.val) (B r w).val)) (Icc 0 b) r.val at hd
      have hr : dot (rad r.val (A r v).val) (A r w).val =
          dot (A r v).val (rad r.val (A r w).val) :=
        Geo0702.Index.ParallelReduction.radial_symmetric h hC (ambientCurvature D)
          (represents (D := D)) F (hsub hs) _ _
      rw [hx v r, hx w r, hy v r, hy w r, dot_neg_right, dot_neg_left, hr] at hd
      convert hd using 1
      ring
    have initial (v w : E) :
        dot (B γ.left v).val (A γ.left w).val =
        -pairing g p (D.geometry.shape p ν (T₀ v)) (T₀ w) := by
      have hpairs : dot (B γ.left v).val (A γ.left w).val =
          pairing h (f p) (c.initialFiber (P γ.left (B γ.left v).val))
            (c.initialFiber (P γ.left (A γ.left w).val)) :=
        (F.orthonormal _ h0I _ _).symm.trans (initial_isometry c _ _).symm
      rw [hpairs]
      rw [evalA, evalB]
      change pairing h (f p) (c.initialValue (vel v)) (c.initialValue (sol w).val) = _
      rw [(solData v).2, (solData w).1]
      change pairing h (f p) (-(D.immersion.differential p (D.geometry.shape p ν (T₀ v))) + (Z₀ v).val)
        (D.immersion.differential p (T₀ w)) = _
      rw [pairing_projection c, map_add, map_neg, projection_image c, projection_normal c,
        add_zero]
      exact pairing_neg_left g p _ _
    have init_zero : W 0 = 0 := by
      change dot (x v γ.left.val) (y w γ.left.val) -
        dot (y v γ.left.val) (x w γ.left.val) = 0
      simp only [hx, hy, sub_eq_zero]
      have symm_dot (a b : Euclidean m) : dot a b = dot b a :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [symm_dot (A γ.left v).val _, initial w v, initial v w, neg_inj]
      exact (Geo0702.Immersion.ImmersionGeometry.shape_selfAdjoint D.geometry p ν _ _).trans
        (g.symmetric _ _ _)
    have hz := (const_on_interval hb dW t.val t.property).trans init_zero
    change dot (x v t.val) (y w t.val) - dot (y v t.val) (x w t.val) = 0 at hz
    simpa only [hx, hy, sub_eq_zero] using hz

end Geo0702.Focal.FocalMatrix
