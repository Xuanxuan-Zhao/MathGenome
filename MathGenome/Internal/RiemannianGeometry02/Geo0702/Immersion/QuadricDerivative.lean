import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.QuadricDerivative
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Models
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PullbackConnections

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Geo0702.QuadricDerivative

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.SpaceFormData P202.MetricData P202.LeviCivitaData
open P202.Geometry P202.PullbackData
open Specs.Geo0702.Core.Models Specs.Geo0702.Immersion.QuadricDerivative
open Filter
open scoped Topology

/-- Extend a scalar derivative identity to pullback sections by expanding their
germs in pulled-back global sections with smooth coefficients on the source. -/
private theorem scalarConnectionFormula_along
    {n m : ℕ} {N M : Type} [TopologicalSpace N] [TopologicalSpace M]
    {T : SmoothManifold n .euclidean N} {S : SmoothManifold m .euclidean M}
    (C : Connection (tangentBundle T))
    (L : ∀ q, TangentSpace T q →ₗ[ℝ] ℝ)
    (H : ∀ q, LinearMap.BilinForm ℝ (TangentSpace T q))
    (l : Field T → GlobalSmooth T) (hl : ∀ Y q, (l Y).val q = L q (Y.val q))
    (h : ∀ A Y q, (act T A (l Y)).val q =
      L q ((C.cov A Y).val q) + H q (A.val q) (Y.val q))
    (f : M → N) (hf : IsSmoothMap S T f)
    (P : PullbackBundle (tangentBundle T) S f) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle), IsPullback (tangentBundle T) C f hf P D →
    ∀ (X : Field S) (s : Section P.space.bundle) (p : M),
      scalarDerivative S (fun z => L (f z) (s.val z)) p (X.val p) =
        L (f p) ((D.cov X s).val p) +
          H (f p) (SmoothManifolds.differential S T f hf p (X.val p)) (s.val p) := by
  classical
  let := P.space.topology
  intro D hD X s p
  let df := SmoothManifolds.differential S T f hf p (X.val p)
  obtain ⟨A, hA⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle T) (f p) df
  obtain ⟨g, e, he⟩ := PullbackConnections.section_germ_expansion (tangentBundle T) f hf P s p
  let eP := fun j => PullbackConnections.pullSection (tangentBundle T) f hf P (e j)
  let b := fun j => PullbackConnections.pullScalar f hf (l (e j))
  let k : GlobalSmooth S := ∑ j, g j * b j
  change ∀ᶠ z in 𝓝 p, s.val z = (∑ j, mulSection (g j) (eP j)).val z at he
  have hnear : k.val =ᶠ[𝓝 p] (fun z => L (f z) (s.val z)) := by
    filter_upwards [he] with z hz
    rw [hz]
    simp only [k, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Subalgebra.coe_mul,
      Pi.mul_apply, ConnectionForms.mulSection_apply, map_sum, map_smul,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (b j).val z = (l (e j)).val (f z) from rfl, hl]
    rfl
  have hb (j : Fin n) :
      (act S X (b j)).val p =
        L (f p) ((D.cov X (eP j)).val p) + H (f p) df ((eP j).val p) := by
    rw [PullbackConnections.scalar_chain f hf]
    change scalarDerivative T (l (e j)).val (f p) df = _
    rw [← hA, ConnectionForms.scalarDerivative_global, h A (e j) (f p)]
    rw [hD X (e j) (eP j) (fun _ => rfl) p]
    change _ = L (f p) (pointDerivative C (e j).val (f p) df) + _
    rw [← hA, ConnectionForms.pointDerivative_global (tangentBundle T) C]
    rfl
  have hep : s.val p = (∑ j, mulSection (g j) (eP j)).val p :=
    @mem_of_mem_nhds M _ p {z | s.val z = (∑ j, mulSection (g j) (eP j)).val z} he
  rw [ConnectionForms.scalarDerivative_representative _ k p hnear,
    ← ConnectionForms.act_apply X k p,
    ConnectionForms.locality_section P.space.bundle D X s _ p he,
    hep]
  change (act S X k).val p =
    L (f p) ((D.cov X (∑ j, mulSection (g j) (eP j))).val p) +
      H (f p) df ((∑ j, mulSection (g j) (eP j)).val p)
  rw [ConnectionForms.finite_expansion P.space.bundle D]
  simp only [k, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    PullbackConnections.act_mul_apply, hb, ConnectionForms.section_add_apply,
    ConnectionForms.mulSection_apply, map_add, map_smul, smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (b j).val p = L (f p) ((eP j).val p) from hl (e j) (f p)]
  ring

private def radialForm {n : ℕ} {N : Type} [TopologicalSpace N]
    {T : SmoothManifold n .euclidean N} (g : RiemannianMetric T)
    (c : ℝ) (r : N → ℝ) (q : N) : LinearMap.BilinForm ℝ (TangentSpace T q) :=
  (-c * r q) • pairing g q

private theorem spherical_projection {d : ℕ} (c : ℝ) (y w t : E d) (k : ℝ)
    (hc : c ≠ 0) (hy : inner ℝ y y = 1 / c) (ht : inner ℝ y t = 0)
    (hw : w = t + k • y) :
    t = w - (c * inner ℝ y w) • y := by
  rw [hw, inner_add_right, real_inner_smul_right, ht, zero_add, hy]
  have hk : c * (k * (1 / c)) = k := by field_simp
  rw [hk, add_sub_cancel_right]

open P202.Geometry.HyperboloidModel hiding lorentz in
open P202.HyperboloidData HyperboloidAdapter in
theorem hyperbolic_formula : HyperbolicFormula := by
  intro n m c hc B C hC M _ S f hf P
  let := P.space.topology
  intro D hD X s p
  dsimp only
  have ha : 0 < radiusValue c :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hc.ne))
  have ha2 : (radiusValue c)^2 = (-c)⁻¹ := by
    rw [radiusValue, div_pow, one_pow, Real.sq_sqrt (abs_nonneg c), abs_of_neg hc, one_div]
  obtain ⟨chart, hchart, hs, _, hp⟩ := B.chart
  let F := ambientField ha B.manifold chart hchart hs hp
  let J := hyperboloidDifferentialValue B.manifold
  have hF (Y : Field B.manifold) (q) : evaluateAmbient (F Y) q = J q (Y.val q) :=
    evaluate_ambientField ha B.manifold chart hchart hs hp Y q
  have hintr (A Y : Field B.manifold) (q) :
      evaluateAmbient (ordinaryDerivative A (F Y)) q =
        J q ((C.cov A Y).val q) + (-c * pairing B.metric q (A.val q) (Y.val q)) • q.val := by
    have he := covariant_ambient_formula ha B.manifold chart hchart hs hp B.metric B.induced C hC A Y q
    change J q ((C.cov A Y).val q) = _ at he
    rw [eq_sub_iff_add_eq] at he
    rw [← he]
    congr 2
    rw [ha2, div_eq_mul_inv, inv_inv]
    ring
  let df := SmoothManifolds.differential S B.manifold f hf p (X.val p)
  let y := f p
  let v := J y (s.val p)
  let u := J y df
  let t := J y ((D.cov X s).val p)
  let w : Ambient n :=
    (fun i => scalarDerivative S (fun q => (J (f q) (s.val q)).1 i) p (X.val p),
      scalarDerivative S (fun q => (J (f q) (s.val q)).2) p (X.val p))
  have hmetric : pairing B.metric y df (s.val p) = lorentz u v := B.induced _ _ _
  have hw : w = t + (-c * lorentz u v) • y.val := by
    rw [← hmetric]
    apply Prod.ext
    · funext i
      let L (q) := (LinearMap.proj i).comp ((LinearMap.fst ℝ (Fin n → ℝ) ℝ).comp (J q))
      have h := scalarConnectionFormula_along C L (radialForm B.metric c (fun q => q.val.1 i))
        (fun Y => (F Y).1 i) (fun Y q => congrArg (fun z : Ambient n => z.1 i) (hF Y q))
        (fun A Y q => by
          have he := congrArg (fun z : Ambient n => z.1 i) (hintr A Y q)
          exact he.trans (by
            change (J q ((C.cov A Y).val q)).1 i +
              (-c * pairing B.metric q (A.val q) (Y.val q)) * q.val.1 i =
              (J q ((C.cov A Y).val q)).1 i +
                (-c * q.val.1 i) * pairing B.metric q (A.val q) (Y.val q)
            ring))
        f hf P D hD X s p
      change _ = t.1 i + (-c * y.val.1 i) * pairing B.metric y df (s.val p) at h
      change _ = t.1 i + (-c * pairing B.metric y df (s.val p)) * y.val.1 i
      exact h.trans (by ring)
    · let L (q) := (LinearMap.snd ℝ (Fin n → ℝ) ℝ).comp (J q)
      have h := scalarConnectionFormula_along C L (radialForm B.metric c (fun q => q.val.2))
        (fun Y => (F Y).2) (fun Y q => congrArg (fun z : Ambient n => z.2) (hF Y q))
        (fun A Y q => by
          have he := congrArg (fun z : Ambient n => z.2) (hintr A Y q)
          exact he.trans (by
            change (J q ((C.cov A Y).val q)).2 +
              (-c * pairing B.metric q (A.val q) (Y.val q)) * q.val.2 =
              (J q ((C.cov A Y).val q)).2 +
                (-c * q.val.2) * pairing B.metric q (A.val q) (Y.val q)
            ring))
        f hf P D hD X s p
      change _ = t.2 + (-c * y.val.2) * pairing B.metric y df (s.val p) at h
      change _ = t.2 + (-c * pairing B.metric y df (s.val p)) * y.val.2
      exact h.trans (by ring)
  refine ⟨hw, ?_⟩
  have ht : lorentz y.val t = 0 := by
    have hm : t ∈ tangentPlane y.val := by
      rw [← (B.tangent y).2]
      exact ⟨_, rfl⟩
    exact hm
  have hy : lorentz y.val y.val = 1 / c :=
    ((Geo0702.Models.futureQuadric n c hc y.val).mp y.property).1
  change t = w - (c * lorentz y.val w) • y.val
  let k := -c * lorentz u v
  have hadd : lorentz y.val (t + k • y.val) = lorentz y.val t + lorentz y.val (k • y.val) :=
    lorentz_add_right _ _ _
  have hsmul : lorentz y.val (k • y.val) = k * lorentz y.val y.val :=
    lorentz_smul_right _ _ _
  have hk : c * (k * (1 / c)) = k := by
    calc
      _ = k * (c * (1 / c)) := by ring
      _ = k := by rw [mul_one_div, div_self hc.ne, mul_one]
  change w = t + k • y.val at hw
  rw [hw, hadd, hsmul, ht, zero_add, hy, hk, add_sub_cancel_right]


section Sphere
open P202.Geometry.EuclideanSphericalModels
open HyperboloidAdapter
open P202.TorsionMetricData (bracket)
open SmoothManifolds.FrameData

variable {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
  (B : SphericalModel n a A)

private def sphereCoordinate (i : Fin (n + 1)) : GlobalSmooth B.manifold :=
  PullbackConnections.pullScalar Subtype.val B.inclusion.smooth
    ⟨fun p => p i, (SmoothManifolds.mem_globalSmoothAlgebra_iff A.manifold _).mpr (by
      intro p
      have h := (SmoothManifolds.mem_globalSmoothAlgebra_iff (euclideanManifold (n + 1)) _).mp
        (euclideanScalarCoordinate (n + 1) i).property p
      change SmoothManifolds.PartitionData.ScalarContDiffAt _ A.manifold.smoothStructure.val _ _
      rw [A.standard]
      exact h)⟩

private theorem sphereCoordinate_derivative (ha : 0 < a)
    (Y : Field B.manifold) (q : Sphere n a) (i : Fin (n + 1)) :
    (act B.manifold Y (sphereCoordinate B i)).val q = sphericalDifferentialValue B q (Y.val q) i := by
  obtain ⟨γ, hγ, hvel, hcurve⟩ := spherical_phase_exists_with_velocity ha B q (Y.val q)
  have hs := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff B.manifold _).mp
      (sphereCoordinate B i).property (γ 0).1)
  have hd := CurveCovariantDerivative.scalar_chain (hvel 0) (sphereCoordinate B i).val hs
  rw [hasDerivWithinAt_univ] at hd
  have he := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin (n + 1) => ℝ) i).hasFDerivAt
    |>.comp_hasDerivAt 0 (hcurve 0).2.2.2.1
  have hh := hd.unique he
  rw [hγ] at hh
  exact (ConnectionForms.scalarDerivative_global (sphereCoordinate B i) Y q).symm.trans hh

/-- The zero time component lets the Euclidean calculation use the same
coordinate product and bracket identities as the Lorentz calculation. -/
private def spherePosition : SmoothAmbient B.manifold (n + 1) :=
  (sphereCoordinate B, 0)

private def sphereField (X : Field B.manifold) : SmoothAmbient B.manifold (n + 1) :=
  ordinaryDerivative X (spherePosition B)

private def sphereEvaluate (U : SmoothAmbient B.manifold (n + 1)) (p : Sphere n a) : E (n + 1) :=
  WithLp.toLp 2 (evaluateAmbient U p).1

private theorem sphereField_eval (ha : 0 < a) (X : Field B.manifold) (p : Sphere n a) :
    sphereEvaluate B (sphereField B X) p = sphericalDifferentialValue B p (X.val p) := by
  ext i
  exact sphereCoordinate_derivative B ha X p i

private theorem sphereField_bracket (X Y : Field B.manifold) :
    sphereField B (bracket X Y) =
      ordinaryDerivative X (sphereField B Y) - ordinaryDerivative Y (sphereField B X) := by
  apply Prod.ext
  · funext i
    apply Subtype.ext
    funext p
    exact LeviCivita.bracket_action X Y (sphereCoordinate B i) p
  · change act B.manifold (bracket X Y) 0 =
      act B.manifold X (act B.manifold Y 0) - act B.manifold Y (act B.manifold X 0)
    simp only [map_zero, sub_zero]

private theorem sphere_pairing_eval (U V : SmoothAmbient B.manifold (n + 1))
    (p : Sphere n a) (hU : U.2 = 0) (hV : V.2 = 0) :
    (functionLorentz U V).val p = inner ℝ (sphereEvaluate B U p) (sphereEvaluate B V p) := by
  rw [functionLorentz_evaluate, PiLp.inner_apply]
  simp [sphereEvaluate, evaluateAmbient, hU, hV, mul_comm]

private theorem sphereField_pairing (ha : 0 < a) (X Y : Field B.manifold) :
    LeviCivita.fieldPairing B.metric X Y = functionLorentz (sphereField B X) (sphereField B Y) := by
  apply Subtype.ext
  funext p
  rw [LeviCivita.fieldPairing_apply, sphere_pairing_eval, sphereField_eval B ha,
    sphereField_eval B ha]
  exact (Geo0702.Models.sphericalDifferential_spec B p).2.2 _ _
  all_goals simp [sphereField, spherePosition, ordinaryDerivative]

private theorem spherical_intrinsic (ha : 0 < a) (X Y : Field B.manifold) (p : Sphere n a) :
    sphereEvaluate B (ordinaryDerivative X (sphereField B Y)) p =
      sphericalDifferentialValue B p ((B.connection.cov X Y).val p) +
        (-(pairing B.metric p (X.val p) (Y.val p)) / a^2) • p.val := by
  let F := sphereField B
  let J := sphericalDifferentialValue B p
  let w := sphereEvaluate B (ordinaryDerivative X (F Y)) p
  let t := J ((B.connection.cov X Y).val p)
  have hpair (Z : Field B.manifold) : inner ℝ w (J (Z.val p)) =
      pairing B.metric p ((B.connection.cov X Y).val p) (Z.val p) := by
    have hk := LeviCivita.koszul_formula B.metric B.connection B.leviCivita X Y Z p
    change 2 * pairing B.metric p ((B.connection.cov X Y).val p) (Z.val p) =
      scalarDerivative B.manifold (LeviCivita.fieldPairing B.metric Y Z).val p (X.val p) +
      scalarDerivative B.manifold (LeviCivita.fieldPairing B.metric Z X).val p (Y.val p) -
      scalarDerivative B.manifold (LeviCivita.fieldPairing B.metric X Y).val p (Z.val p) -
      (LeviCivita.fieldPairing B.metric X (bracket Y Z)).val p +
      (LeviCivita.fieldPairing B.metric Y (bracket Z X)).val p +
      (LeviCivita.fieldPairing B.metric Z (bracket X Y)).val p at hk
    simp only [ConnectionForms.scalarDerivative_global, sphereField_pairing B ha] at hk
    have hh := congrArg (fun s : GlobalSmooth B.manifold => s.val p)
      (ordinaryKoszul F X Y Z (bracket X Y) (bracket Y Z) (bracket Z X)
        (sphereField_bracket B X Y) (sphereField_bracket B Y Z) (sphereField_bracket B Z X))
    change (act B.manifold X (functionLorentz (F Y) (F Z))).val p +
      (act B.manifold Y (functionLorentz (F Z) (F X))).val p -
      (act B.manifold Z (functionLorentz (F X) (F Y))).val p -
      (functionLorentz (F X) (F (bracket Y Z))).val p +
      (functionLorentz (F Y) (F (bracket Z X))).val p +
      (functionLorentz (F Z) (F (bracket X Y))).val p =
      2 * (functionLorentz (ordinaryDerivative X (F Y)) (F Z)).val p at hh
    rw [sphere_pairing_eval B (ordinaryDerivative X (F Y)) (F Z) p,
      show sphereEvaluate B (F Z) p = J (Z.val p) from sphereField_eval B ha Z p] at hh
    · exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (hh.symm.trans hk.symm)
    · change act B.manifold X (act B.manifold Y 0) = 0
      simp only [map_zero]
    · exact map_zero (act B.manifold Z)
  have htan (v : TangentSpace B.manifold p) : inner ℝ p.val (J v) = 0 :=
    (B.tangent_range p (J v)).mp ⟨v, rfl⟩
  -- Koszul identifies the tangential component. Differentiating orthogonality
  -- to the position identifies the coefficient of the remaining radial vector.
  have hnormal (v : TangentSpace B.manifold p) : inner ℝ (B.ambientVector p v) (w - t) = 0 := by
    obtain ⟨Z, hZ⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle B.manifold) p v
    change inner ℝ (J v) (w - t) = 0
    rw [real_inner_comm, inner_sub_left, ← hZ, hpair]
    rw [← (Geo0702.Models.sphericalDifferential_spec B p).2.2]
    exact sub_self _
  have hzero : functionLorentz (spherePosition B) (F Y) = 0 := by
    apply Subtype.ext
    funext q
    rw [sphere_pairing_eval B]
    · rw [show sphereEvaluate B (spherePosition B) q = q.val from rfl,
        show sphereEvaluate B (F Y) q = sphericalDifferentialValue B q (Y.val q) from
          sphereField_eval B ha Y q]
      exact (B.tangent_range q _).mp ⟨Y.val q, rfl⟩
    · rfl
    · exact map_zero (act B.manifold Y)
  have hd := ordinaryDerivative_pairing X (spherePosition B) (F Y)
  rw [hzero, map_zero] at hd
  have he := congrArg (fun s : GlobalSmooth B.manifold => s.val p) hd
  change 0 = (functionLorentz (F X) (F Y)).val p +
    (functionLorentz (spherePosition B) (ordinaryDerivative X (F Y))).val p at he
  rw [← sphereField_pairing B ha, LeviCivita.fieldPairing_apply, sphere_pairing_eval B] at he
  · change 0 = _ + inner ℝ p.val w at he
    have hn := ambient_normal_eq ha B p (w - t) hnormal
    rw [inner_sub_right, htan, sub_zero, show inner ℝ p.val w =
      -pairing B.metric p (X.val p) (Y.val p) by linarith] at hn
    exact sub_eq_iff_eq_add'.mp hn
  · rfl
  · change act B.manifold X (act B.manifold Y 0) = 0
    simp only [map_zero]

end Sphere

open HyperboloidAdapter in
theorem spherical_formula : SphericalFormula := by
  intro n m c hc A B M _ S f hf P
  let := P.space.topology
  intro D hD X s p
  dsimp only
  have ha : 0 < radiusValue c :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hc.ne'))
  have ha2 : (radiusValue c)^2 = c⁻¹ := by
    rw [radiusValue, div_pow, one_pow, Real.sq_sqrt (abs_nonneg c), abs_of_pos hc, one_div]
  let J := sphericalDifferentialValue B
  let df := SmoothManifolds.differential S B.manifold f hf p (X.val p)
  let y := f p
  let v := J y (s.val p)
  let u := J y df
  let t := J y ((D.cov X s).val p)
  let w : E (n + 1) := WithLp.toLp 2
    (fun i => scalarDerivative S (fun q => J (f q) (s.val q) i) p (X.val p))
  have hmetric : pairing B.metric y df (s.val p) = inner ℝ u v :=
    (Geo0702.Models.sphericalDifferential_spec B y).2.2 _ _
  have hw : w = t + (-c * inner ℝ u v) • y.val := by
    rw [← hmetric]
    ext i
    let L (q) := (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => ℝ) i).comp (J q)
    have h := scalarConnectionFormula_along B.connection L (radialForm B.metric c (fun q => q.val i))
      (fun Y => (sphereField B Y).1 i) (fun Y q => sphereCoordinate_derivative B ha Y q i)
      (fun U Y q => by
        have he := congrArg (fun z : E (n + 1) => z i) (spherical_intrinsic B ha U Y q)
        exact he.trans (by
          change J q ((B.connection.cov U Y).val q) i +
            (-pairing B.metric q (U.val q) (Y.val q) / (radiusValue c)^2) * q.val i =
            J q ((B.connection.cov U Y).val q) i +
              (-c * q.val i) * pairing B.metric q (U.val q) (Y.val q)
          rw [ha2, div_eq_mul_inv, inv_inv]
          ring))
      f hf P D hD X s p
    change _ = t i + (-c * y.val i) * pairing B.metric y df (s.val p) at h
    change _ = t i + (-c * pairing B.metric y df (s.val p)) * y.val i
    exact h.trans (by ring)
  refine ⟨hw, ?_⟩
  exact spherical_projection c y.val w t _ hc.ne'
    ((Geo0702.Models.sphericalQuadric n c hc y.val).mp y.property)
    ((B.tangent_range y t).mp ⟨_, rfl⟩) hw

end Geo0702.QuadricDerivative
