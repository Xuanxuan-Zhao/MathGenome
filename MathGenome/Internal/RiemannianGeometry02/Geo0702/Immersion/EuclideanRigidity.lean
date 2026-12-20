import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.EuclideanRigidity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.FundamentalData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionGeometry
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ModelPolarDomains
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.LocalPrimitiveHomotopy

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
noncomputable section

namespace Geo0702.Immersion.EuclideanRigidity

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.MetricSplittingData SmoothManifolds.ConstantRankData SmoothManifolds.FrameData
  SmoothManifolds.SectionExtensionData P202.ConnectionData P202.MetricData
  P202.LeviCivitaData P202.SpaceFormData
open P202.Geometry P202.Geometry.EuclideanSphericalModels
open P202.Geometry.ConnectionForms (section_ext section_evaluation_surjective pointDerivative_global
  scalarDerivative_global section_zero_apply section_smul_apply section_add_apply act_apply
  frameMember_apply frameCoefficient_apply)
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData
open Specs.Geo0702.Immersion.EuclideanRigidity
open Geo0702.Immersion.FundamentalData (tangentPart normalPart pairSection tangentPart_val normalPart_val pairSection_val)
open Set

universe v w

variable {n k : ℕ} {M : Type} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {W : M → Type w}
  [∀ p, AddCommGroup (W p)] [∀ p, Module ℝ (W p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) W)]
  {B : SmoothVectorBundle S k ι W} {g : RiemannianMetric S} {N : NormalData B}

local notation "Q" => euclideanModel (n + k)

abbrev trivialization : TrivializationType.{v,w} := @trivializationValue

private def ambientEquiv (R : Realization g (Q).metric N) (p : M) :
    (TangentSpace S p × W p) ≃ₗ[ℝ] TangentSpace (Q).manifold (R.map p) := by
  letI := (ambientBundle R.immersion).space.topology
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean (n + k - n))
      (fun p => NormalFiber R.immersion R.geometry.ambientMetric p)) :=
    (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  letI := R.geometry.splitting.orthogonal.right.topology
  letI := R.geometry.splitting.sum.space.topology
  exact ((LinearEquiv.refl ℝ (TangentSpace S p)).prodCongr (R.normalIso.equiv p)).trans
    (R.geometry.splitting.iso.equiv p)

private theorem ambientEquiv_apply (R : Realization g (Q).metric N) (p : M) (z : TangentSpace S p × W p) :
    letI := (ambientBundle R.immersion).space.topology
    letI : TopologicalSpace (Bundle.TotalSpace (Euclidean (n + k - n))
      (fun p => NormalFiber R.immersion R.geometry.ambientMetric p)) :=
    (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
    (ambientEquiv R p) z =
      R.immersion.differential p z.1 + (R.normalIso.equiv p z.2).val := by
  letI := (ambientBundle R.immersion).space.topology
  letI := R.geometry.splitting.orthogonal.right.topology
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  exact R.geometry.splitting.canonical p (z.1, R.normalIso.equiv p z.2)

private theorem trivialization_apply (R : Realization g (Q).metric N) (p : M) (z : TangentSpace S p × W p) :
    trivializationValue R p z = (Q).coordinates (R.map p) (ambientEquiv R p z) := by
  rw [ambientEquiv_apply]
  rfl

private theorem trivialization_metric (R : Realization g (Q).metric N) (p : M) (x y : TangentSpace S p × W p) :
    inner ℝ (trivializationValue R p x) (trivializationValue R p y) =
      sumPairingValue g N p x y := by
  letI := (ambientBundle R.immersion).space.topology
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean (n + k - n))
      (fun p => NormalFiber R.immersion R.geometry.ambientMetric p)) :=
    (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  let G := R.geometry
  let a := R.immersion.differential p x.1
  let b := R.immersion.differential p y.1
  let u := R.normalIso.equiv p x.2
  let v := R.normalIso.equiv p y.2
  have hu : G.ambientMetric.form p a v.val = 0 :=
    v.property a ⟨x.1, rfl⟩
  have hv : G.ambientMetric.form p u.val b = 0 := by
    rw [G.ambientMetric.symmetric]
    exact u.property b ⟨y.1, rfl⟩
  have ht : G.ambientMetric.form p a b = pairing g p x.1 y.1 := by
    rw [G.ambientForm]
    exact G.isometric p x.1 y.1
  have hn : G.ambientMetric.form p u.val v.val = N.metric.form p x.2 y.2 := by
    rw [G.ambientForm, ← G.normalForm]
    exact R.isometricNormal p x.2 y.2
  rw [trivialization_apply, trivialization_apply, ambientEquiv_apply, ambientEquiv_apply,
    ← (Q).metric_standard]
  change (Q).metric.form (R.map p) (a + u.val) (b + v.val) = _
  rw [← G.ambientForm]
  simp only [map_add, LinearMap.add_apply, hu, hv, ht, hn, add_zero, zero_add,
    sumPairingValue]
  rfl

private def liftAmbient (V : SumBundle B) (R : Realization g (Q).metric N) :
    letI := V.space.topology
    letI := (ambientBundle R.immersion).space.topology
    Section (ambientBundle R.immersion).space.bundle → Section V.space.bundle := by
  letI := V.space.topology
  letI := (ambientBundle R.immersion).space.topology
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean (n + k - n))
      (fun p => NormalFiber R.immersion R.geometry.ambientMetric p)) :=
    (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  letI := R.geometry.splitting.orthogonal.right.topology
  let U := R.geometry.splitting.sum
  letI := U.space.topology
  intro s
  let t : Section U.space.bundle :=
    ⟨fun p => (R.geometry.splitting.iso.equiv p).symm (s.val p), fun p =>
      SmoothManifolds.manifoldContDiffAt_comp
        (ambientBundle R.immersion).space.bundle.totalManifold.smoothStructure.property.1.1
        (s.property p) (R.geometry.splitting.iso.inverse_smooth ⟨p, s.val p⟩)⟩
  let η := normalPart U t
  let ξ : Section B :=
    ⟨fun p => (R.normalIso.equiv p).symm (η.val p), fun p =>
      SmoothManifolds.manifoldContDiffAt_comp
        (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).bundle.totalManifold.smoothStructure.property.1.1
        (η.property p) (R.normalIso.inverse_smooth ⟨p, η.val p⟩)⟩
  exact pairSection V (tangentPart U t) ξ

private theorem liftAmbient_val (V : SumBundle B) (R : Realization g (Q).metric N) :
    letI := V.space.topology
    letI := (ambientBundle R.immersion).space.topology
    ∀ (s : Section (ambientBundle R.immersion).space.bundle) p,
      ambientEquiv R p ((liftAmbient V R s).val p) = s.val p := by
  letI := V.space.topology
  letI := (ambientBundle R.immersion).space.topology
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean (n + k - n))
      (fun p => NormalFiber R.immersion R.geometry.ambientMetric p)) :=
    (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  letI := R.geometry.splitting.orthogonal.right.topology
  letI := R.geometry.splitting.sum.space.topology
  intro s p
  let e := R.geometry.splitting.iso.equiv p
  let a := e.symm (s.val p)
  let L := R.normalIso.equiv p
  change e (a.1, L (L.symm a.2)) = s.val p
  have h : (a.1, L (L.symm a.2)) = a :=
    Prod.ext rfl (L.apply_symm_apply a.2)
  exact (congrArg (fun z => e z) h).trans (e.apply_symm_apply (s.val p))

private theorem realization_shape (R : Realization g (Q).metric N)
    (p : M) (ξ : W p) (x : TangentSpace S p) :
    letI := (ambientBundle R.immersion).space.topology
    letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
    R.geometry.shape p (R.normalIso.equiv p ξ) x = shapeValue g N p ξ x := by
  letI := (ambientBundle R.immersion).space.topology
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  apply LeviCivita.pairing_ext g p
  intro Z
  have h := R.geometry.shape_pairing p (R.normalIso.equiv p ξ) x (Z.val p)
  rw [← R.preservesForm, R.isometricNormal] at h
  exact h.trans (FundamentalData.shape_pairing g N p ξ x (Z.val p)).symm

private theorem ambient_derivative (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (V : SumBundle B) (R : Realization g (Q).metric N) :
    letI := V.space.topology
    letI := (ambientBundle R.immersion).space.topology
    ∀ (D : Connection V.space.bundle), connectionFormulaValue g C N V D →
    ∀ (s : Section V.space.bundle), ∃ t : Section (ambientBundle R.immersion).space.bundle,
      (∀ p, t.val p = ambientEquiv R p (s.val p)) ∧
      ∀ (X : Field S) p, (R.geometry.ambientConnection.cov X t).val p =
        ambientEquiv R p ((D.cov X s).val p) := by
  letI := V.space.topology
  letI := (ambientBundle R.immersion).space.topology
  let J := normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting
  letI := J.topology
  intro D hD s
  let Y := tangentPart V s
  let ξ := normalPart V s
  let L : SmoothBundleMorphism B J.bundle := isoMorphism (G := R.geometry) R.normalIso
  let η : Section J.bundle := Geo0702.BundleData.mapBundleSection L ξ
  have hGW : Specs.Geo0702.Immersion.ImmersionGeometry.GaussWeingarten R.geometry C :=
    Geo0702.Immersion.ImmersionGeometry.gaussWeingarten R.geometry C hC
  obtain ⟨t, ht, _⟩ := hGW (0 : Field S) Y η
  have hval p : t.val p = ambientEquiv R p (s.val p) :=
    (ht p).trans (ambientEquiv_apply R p (s.val p)).symm
  refine ⟨t, hval, ?_⟩
  intro X p
  obtain ⟨t', ht', hd'⟩ := hGW X Y η
  have hEq : t' = t := section_ext fun q => (ht' q).trans (ht q).symm
  have hN : (R.geometry.normalConnection.cov X η).val p =
      R.normalIso.equiv p ((N.connection.cov X ξ).val p) :=
    congrArg (fun σ : Section J.bundle => σ.val p) (R.intertwines X ξ)
  have hA := realization_shape R p (ξ.val p) (X.val p)
  have hB := R.preservesForm p (X.val p) (Y.val p)
  let a := (C.cov X Y).val p - shapeValue g N p (ξ.val p) (X.val p)
  let b := (N.connection.cov X ξ).val p
  let c := N.form p (X.val p) (Y.val p)
  have hComponents : (D.cov X s).val p = (a, b + c) :=
    hD X Y ξ s (fun q => (Prod.eta (s.val q)).symm) p
  calc
    (R.geometry.ambientConnection.cov X t).val p =
        (R.geometry.ambientConnection.cov X t').val p :=
      congrArg (fun u : Section (ambientBundle R.immersion).space.bundle =>
        (R.geometry.ambientConnection.cov X u).val p) hEq.symm
    _ = R.immersion.differential p a + (R.normalIso.equiv p c).val +
          (R.normalIso.equiv p b).val := by
      have hT : R.immersion.differential p
          ((C.cov X Y).val p - R.geometry.shape p (η.val p) (X.val p)) =
          R.immersion.differential p a :=
        congrArg (fun v => R.immersion.differential p ((C.cov X Y).val p - v)) hA
      exact (hd' p).trans (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) hT (congrArg Subtype.val hB.symm))
        (congrArg Subtype.val hN))
    _ = ambientEquiv R p (a, b + c) := by
      rw [ambientEquiv_apply]
      change _ = R.immersion.differential p a + (R.normalIso.equiv p (b + c)).val
      let x := R.immersion.differential p a
      let y := (R.normalIso.equiv p b).val
      let z := (R.normalIso.equiv p c).val
      have hsum : (R.normalIso.equiv p (b + c)).val = y + z :=
        congrArg Subtype.val ((R.normalIso.equiv p).map_add b c)
      calc
        x + z + y = x + y + z := add_right_comm x z y
        _ = x + (y + z) := add_assoc x y z
        _ = x + (R.normalIso.equiv p (b + c)).val :=
          congrArg (fun v => x + v) hsum.symm
    _ = ambientEquiv R p ((D.cov X s).val p) :=
      congrArg (fun z => ambientEquiv R p z) hComponents.symm

private def constantField {r : ℕ} (z : E r) : Field (euclideanManifold r) :=
  ∑ j, z j • frameMember (euclideanGlobalFrame r) j

private theorem constantField_coordinates {r : ℕ} (z : E r) (p : E r) :
    euclideanCoordinates r p ((constantField z).val p) = z := by
  classical
  apply (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).injective
  change WithLp.ofLp (euclideanCoordinates r p ((constantField z).val p)) = WithLp.ofLp z
  rw [← euclideanGlobalFrame_coordinates]
  ext j
  simp [constantField, Finset.sum_apply, ← (euclideanGlobalFrame r).basis_eq, Finsupp.single_apply]

private theorem constantField_parallel {r : ℕ} (z : E r) (p : E r)
    (v : TangentSpace (euclideanManifold r) p) :
    pointDerivative (euclideanConnection r) (constantField z).val p v = 0 := by
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle (euclideanManifold r)) p v
  rw [← hX, pointDerivative_global]
  let b := euclideanGlobalFrame r
  apply (b.basis ⟨p, mem_univ p⟩).equivFun.injective
  ext j
  have hc : (frameCoefficient (euclideanGlobalFrame r) (constantField z) j).val =
      (fun _ => z j) := by
    funext q
    rw [frameCoefficient_apply, euclideanGlobalFrame_coordinates, constantField_coordinates]
  change (frameCoefficient b ((euclideanConnection r).cov X (constantField z)) j).val p = _
  rw [euclidean_covariant_coefficient, ← scalarDerivative_global, hc, scalarDerivative_const]
  simp

private theorem ambient_pullback (R : Realization g (Q).metric N) :
    letI := (ambientBundle R.immersion).space.topology
    P202.PullbackData.IsPullback (tangentBundle (Q).manifold) (Q).connection
      R.map R.immersion.smooth (ambientBundle R.immersion) R.geometry.ambientConnection := by
  letI := (ambientBundle R.immersion).space.topology
  have h := R.geometry.isPullback
  rwa [LeviCivita.uniqueness (Q).metric _ _ R.geometry.isAmbientLeviCivita (Q).leviCivita] at h

private def constantAlong (R : Realization g (Q).metric N) (z : E (n + k)) :
    letI := (ambientBundle R.immersion).space.topology
    Section (ambientBundle R.immersion).space.bundle :=
  letI := (ambientBundle R.immersion).space.topology
  PullbackConnections.pullSection (tangentBundle (Q).manifold) R.map R.immersion.smooth
    (ambientBundle R.immersion) (constantField z)

private theorem constantAlong_coordinates (R : Realization g (Q).metric N) (z : E (n + k))
    (p : M) : (Q).coordinates (R.map p) ((constantAlong R z).val p) = z :=
  constantField_coordinates z (R.map p)

private theorem constantAlong_cov (R : Realization g (Q).metric N) (z : E (n + k))
    (X : Field S) (p : M) :
    letI := (ambientBundle R.immersion).space.topology
    (R.geometry.ambientConnection.cov X (constantAlong R z)).val p = 0 := by
  letI := (ambientBundle R.immersion).space.topology
  rw [ambient_pullback R X (constantField z) (constantAlong R z) (fun _ => rfl) p]
  exact constantField_parallel z _ _

private theorem ambient_coordinate_derivative (R : Realization g (Q).metric N)
    (t : letI := (ambientBundle R.immersion).space.topology
      Section (ambientBundle R.immersion).space.bundle)
    (j : Fin (n + k)) :
    letI := (ambientBundle R.immersion).space.topology
    ∃ f : GlobalSmooth S,
      (∀ p, f.val p = (Q).coordinates (R.map p) (t.val p) j) ∧
      ∀ (X : Field S) p, (act S X f).val p =
        (Q).coordinates (R.map p) ((R.geometry.ambientConnection.cov X t).val p) j := by
  letI := (ambientBundle R.immersion).space.topology
  let G := R.geometry
  let e := EuclideanSpace.basisFun (Fin (n + k)) ℝ j
  let u := constantAlong R e
  let f : M → ℝ := fun p => G.ambientMetric.form p (t.val p) (u.val p)
  have hf : f ∈ globalSmoothAlgebra S := by
    apply (SmoothManifolds.mem_globalSmoothAlgebra_iff S f).mpr
    intro p
    exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
      (TorsionAndMetric.metricPairing_smooth (ambientBundle R.immersion).space.bundle
        G.ambientMetric t u p)
  have hpair (p : M) (v : TangentSpace (Q).manifold (R.map p)) :
      G.ambientMetric.form p v (u.val p) = (Q).coordinates (R.map p) v j := by
    rw [G.ambientForm]
    change pairing (Q).metric (R.map p) v (u.val p) = _
    rw [(Q).metric_standard, constantAlong_coordinates]
    exact EuclideanSpace.inner_basisFun_real (Fin (n + k)) _ j
  refine ⟨⟨f, hf⟩, fun p => hpair p _, ?_⟩
  intro X p
  rw [← scalarDerivative_global]
  change scalarDerivative S f p (X.val p) = _
  have h := TorsionAndMetric.metric_map_product (tangentBundle (Q).manifold)
    (Q).metric (Q).connection (Q).leviCivita.2 R.map R.immersion.smooth
    (ambientBundle R.immersion) G.ambientConnection (ambient_pullback R) X t u p
  rw [← G.ambientForm] at h
  have hu : (G.ambientConnection.cov X u).val p = 0 := constantAlong_cov R e X p
  rw [hu, map_zero, add_zero] at h
  have hf' : f = fun z => (Q).metric.form (R.map z) (t.val z) (u.val z) :=
    funext fun q => congrArg (fun a => a (t.val q) (u.val q)) (G.ambientForm q)
  rw [hf']
  exact h.trans (hpair p _)

theorem realization_parallel : ParallelTrivializationType.{v,w} := by
  intro n k M _ S ι W _ _ _ B g N C hC V R
  letI := V.space.topology
  letI := (ambientBundle R.immersion).space.topology
  intro D hD
  refine ⟨?_, trivialization_metric R, ?_, ?_⟩
  · intro p
    let L := (ambientEquiv R p).trans ((euclideanModel (n + k)).coordinates (R.map p))
    have hL : (trivializationValue R p : _ → _) = (L : _ → _) :=
      funext (trivialization_apply R p)
    rw [hL]
    exact L.bijective
  · intro z
    refine ⟨liftAmbient V R (constantAlong R z), ?_⟩
    intro p
    rw [trivialization_apply, liftAmbient_val V R, constantAlong_coordinates]
  · intro s j
    obtain ⟨t, ht, hdt⟩ := ambient_derivative C hC V R D hD s
    obtain ⟨f, hf, hdf⟩ := ambient_coordinate_derivative R t j
    refine ⟨f, ?_, ?_⟩
    · intro p
      rw [hf, ht, trivialization_apply]
    · intro X p
      rw [hdf, hdt, trivialization_apply]


private theorem coordinates_constant [PreconnectedSpace M] (f : GlobalSmooth S)
    (hzero : ∀ (X : Field S) p, (act S X f).val p = 0) (p q : M) :
    f.val p = f.val q := by
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S f.val).mp f.property
  have hd (x : M) : SmoothManifolds.CovectorData.dFunction S f.val hf x = 0 := by
    ext v
    obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) x v
    change v.val (SmoothManifolds.globalToGerm S x f) = 0
    rw [← hX, ← act_apply]
    exact hzero X x
  have hl := SmoothManifolds.LocalPrimitiveHomotopy.locallyConstantOn_of_dFunction_zero
    S f.val hf Set.univ isOpen_univ (fun x _ => hd x)
  letI : PreconnectedSpace (Set.univ : Set M) := Subtype.preconnectedSpace isPreconnected_univ
  exact hl.apply_eq_of_preconnectedSpace ⟨p, mem_univ p⟩ ⟨q, mem_univ q⟩

private theorem parallel_coordinates_constant [PreconnectedSpace M]
    (C : Connection (tangentBundle S)) (V : SumBundle B) (R : Realization g (Q).metric N) :
    letI := V.space.topology
    ∀ (D : Connection V.space.bundle),
    connectionFormulaValue g C N V D → ParallelTrivialization C V R →
    ∀ (s : Section V.space.bundle), (∀ X : Field S, D.cov X s = 0) →
    ∀ p q, trivializationValue R p (s.val p) = trivializationValue R q (s.val q) := by
  letI := V.space.topology
  intro D hD hR s hs p q
  ext j
  obtain ⟨f, hf, hdf⟩ := (hR D hD).2.2.2 s j
  rw [← hf, ← hf]
  exact coordinates_constant f (fun X x => by simp [hdf, hs X, section_zero_apply]) p q

/-- The lift of the position vector has adapted derivative `(X, 0)`. -/
private theorem position_section (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (V : SumBundle B) (R : Realization g (Q).metric N) :
    letI := V.space.topology
    ∀ (D : Connection V.space.bundle), connectionFormulaValue g C N V D →
    ∃ s : Section V.space.bundle,
      (∀ p, trivializationValue R p (s.val p) = R.map p) ∧
      ∀ (X : Field S), D.cov X s = pairSection V X 0 := by
  letI := V.space.topology
  letI := (ambientBundle R.immersion).space.topology
  intro D hD
  obtain ⟨t, ht, hdt⟩ := euclidean_position_pullback_exists S R.map R.immersion.smooth
    (ambientBundle R.immersion) R.geometry.ambientConnection (ambient_pullback R)
  let s := liftAmbient V R t
  refine ⟨s, fun p => ?_, ?_⟩
  · rw [trivialization_apply, liftAmbient_val V R]
    exact ht p
  · intro X
    obtain ⟨u, hu, hdu⟩ := ambient_derivative C hC V R D hD s
    have hut : u = t := section_ext fun p => (hu p).trans (liftAmbient_val V R t p)
    subst u
    apply section_ext
    intro p
    apply (ambientEquiv R p).injective
    rw [← hdu]
    have hpos := (euclideanCoordinates (n + k) (R.map p)).injective (hdt X p)
    refine hpos.trans ?_
    have hi := GaussWeingarten.immersion_differential_eq R.immersion p
    erw [pairSection_val, ambientEquiv_apply]
    simp only [section_zero_apply, map_zero, Submodule.coe_zero, add_zero]
    exact congrArg (fun L => L (X.val p)) hi.symm

private theorem rigid_motion [PreconnectedSpace M]
    (R₁ R₂ : Realization g (Q).metric N) : RigidMotion R₁ R₂ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨LinearEquiv.refl ℝ _, 0, fun _ _ => rfl,
      fun p => (hM.false p).elim, fun p => (hM.false p).elim⟩
  obtain ⟨p₀⟩ := hM
  obtain ⟨C, hC, _⟩ := LeviCivita.exists_unique g
  let V := FundamentalData.sumBundle B
  letI := V.space.topology
  let D := FundamentalData.adaptedConnection V g C N
  have hD := FundamentalData.adaptedConnection_formula V g C N
  have h₁ := realization_parallel C hC V R₁
  have h₂ := realization_parallel C hC V R₂
  let L₁ := LinearEquiv.ofBijective (trivializationValue R₁ p₀) ((h₁ D hD).1 p₀)
  let L₂ := LinearEquiv.ofBijective (trivializationValue R₂ p₀) ((h₂ D hD).1 p₀)
  let A := L₁.symm.trans L₂
  have hA x y : inner ℝ (A x) (A y) = inner ℝ x y := by
    change inner ℝ (trivializationValue R₂ p₀ (L₁.symm x))
      (trivializationValue R₂ p₀ (L₁.symm y)) = _
    rw [(h₂ D hD).2.1, ← (h₁ D hD).2.1]
    change inner ℝ (L₁ (L₁.symm x)) (L₁ (L₁.symm y)) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hcompare (p : M) (z : TangentSpace S p × W p) :
      trivializationValue R₂ p z = A (trivializationValue R₁ p z) := by
    obtain ⟨s, hs⟩ := (h₁ D hD).2.2.1 (trivializationValue R₁ p z)
    have hsz : s.val p = z := ((h₁ D hD).1 p).1 (hs p)
    have hpar (X : Field S) : D.cov X s = 0 := by
      apply section_ext
      intro q
      apply ((h₁ D hD).1 q).1
      rw [section_zero_apply, map_zero]
      ext j
      obtain ⟨f, hf, hdf⟩ := (h₁ D hD).2.2.2 s j
      have he : f.val = (fun _ => trivializationValue R₁ p z j) :=
        funext fun x => (hf x).trans (congrArg (fun u : E (n + k) => u j) (hs x))
      rw [← hdf, ← scalarDerivative_global, he, scalarDerivative_const]
      rfl
    have h0 : s.val p₀ = L₁.symm (trivializationValue R₁ p z) := by
      apply L₁.injective
      rw [LinearEquiv.apply_symm_apply]
      exact hs p₀
    rw [← hsz, parallel_coordinates_constant C V R₂ D hD h₂ s hpar p p₀, h0]
    change _ = L₂ (L₁.symm _)
    rw [hsz]
    rfl
  obtain ⟨s₁, hs₁, hd₁⟩ := position_section C hC V R₁ D hD
  obtain ⟨s₂, hs₂, hd₂⟩ := position_section C hC V R₂ D hD
  let s := s₂ + (-1 : ℝ) • s₁
  have hds (X : Field S) : D.cov X s = 0 := by
    dsimp only [s]
    rw [map_add, map_smul, hd₁, hd₂]
    apply section_ext
    intro p
    simp [section_add_apply, section_smul_apply, section_zero_apply]
  have hpos (p : M) : trivializationValue R₂ p (s.val p) = R₂.map p - A (R₁.map p) := by
    dsimp only [s]
    rw [section_add_apply, section_smul_apply, map_add, map_smul, hs₂, hcompare, hs₁,
      neg_one_smul, sub_eq_add_neg]
  let b := R₂.map p₀ - A (R₁.map p₀)
  refine ⟨A, b, hA, ?_, hcompare⟩
  intro p
  have hb := parallel_coordinates_constant C V R₂ D hD h₂ s hds p p₀
  rw [hpos, hpos] at hb
  exact (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)

private theorem coordinates_cast {r : ℕ} {p q : E r} (h : p = q)
    (v : TangentSpace (euclideanManifold r) p) :
    euclideanCoordinates r q (cast (congrArg (TangentSpace (euclideanManifold r)) h) v) =
      euclideanCoordinates r p v := by
  subst q
  rfl

private theorem congruent_of_rigid_motion (R₁ R₂ : Realization g (Q).metric N)
    (h : RigidMotion R₁ R₂) : Congruent R₁ R₂ := by
  obtain ⟨A, b, horth, hmaps, htriv⟩ := h
  let e : E (n + k) ≃ E (n + k) := A.toEquiv.trans (Equiv.addRight b)
  let L : E (n + k) →L[ℝ] E (n + k) := A.toLinearMap.toContinuousLinearMap
  have he' : ContDiff ℝ (⊤ : ℕ∞) e := L.contDiff.add contDiff_const
  have hi' : ContDiff ℝ (⊤ : ℕ∞) e.symm :=
    A.symm.toLinearMap.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have he := ModelPolarDomains.euclidean_contDiff_smooth Q Q e he'
  have hi := ModelPolarDomains.euclidean_contDiff_smooth Q Q e.symm hi'
  let I : SmoothManifolds.MapData.Diffeomorph (Q).manifold.smoothStructure.val
      (Q).manifold.smoothStructure.val := ⟨e, he, hi⟩
  have hcoord (p : E (n + k)) (v : TangentSpace (Q).manifold p) :
      (Q).coordinates (I.toEquiv p)
        (SmoothManifolds.differential (Q).manifold (Q).manifold I.toEquiv I.contDiff_toFun p v) =
      A ((Q).coordinates p v) := by
    have hderiv : HasFDerivAt e L p := L.hasFDerivAt.add_const b
    exact ModelPolarDomains.euclidean_differential_coordinates Q Q e he p _
      (SmoothManifolds.differential_spec _ _ _ he p) L hderiv v
  have hp (p : M) : I.toEquiv (R₁.map p) = R₂.map p := (hmaps p).symm
  use I
  refine ⟨?_, hp, ?_⟩
  · intro p x y
    rw [(Q).metric_standard, (Q).metric_standard, hcoord, hcoord, horth]
  · letI := (ambientBundle R₁.immersion).space.topology
    letI := (ambientBundle R₂.immersion).space.topology
    letI := (normalSpace R₁.immersion R₁.geometry.ambientMetric R₁.geometry.splitting).topology
    letI := (normalSpace R₂.immersion R₂.geometry.ambientMetric R₂.geometry.splitting).topology
    intro p ξ
    apply ((Q).coordinates (R₂.map p)).injective
    have hc := htriv p (0, ξ)
    have hnormal := (coordinates_cast (hp p) _).trans
      (hcoord (R₁.map p) (R₁.normalIso.equiv p ξ).val)
    refine hnormal.trans ?_
    simpa only [trivializationValue, LinearMap.comp_apply, LinearMap.coprod_apply,
      LinearEquiv.coe_coe, map_zero, zero_add, Submodule.subtype_apply] using hc.symm

theorem euclidean_rigidity : EuclideanRigidityType.{v,w} := by
  intro n k M _ _ S ι W _ _ _ B g N R₁ R₂
  have h := rigid_motion R₁ R₂
  exact ⟨h, congruent_of_rigid_motion R₁ R₂ h⟩

end Geo0702.Immersion.EuclideanRigidity
