import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.ParallelReduction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.SegmentExtension
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Transport
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.JacobiIVP
import Mathlib.Analysis.InnerProductSpace.PiL2
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.Index.ParallelReduction

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.FrameData SmoothManifolds.BundleData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData
  P202.GeodesicData P202.LeviCivitaData P202.MetricData P202.JacobiData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
open Specs.Geo0702.Index.ParallelReduction
open P202.Geometry

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)} {a b : ℝ}

private theorem jet_left_unique (γ : Segment C a b) {R : CurvatureTensor S}
    {J V W : γ.Field} (hV : γ.IsJacobiJet R J V) (hW : γ.IsJacobiJet R J W) :
    V γ.left = W γ.left := by
  have ha : a ∈ Icc a b := γ.left.property
  have h := CurveCovariantDerivative.covariantDerivative_unique C ha
    (uniqueDiffOn_Icc γ.ordered a ha) (hV a ha).1 (hW a ha).1
  change V (projIcc a b γ.ordered.le a) = W (projIcc a b γ.ordered.le a) at h
  rwa [projIcc_of_mem γ.ordered.le ha] at h

private noncomputable def jet (γ : Segment C a b) {R : CurvatureTensor S}
    (J : jacobiFields γ R) : γ.Field :=
  Classical.choose (show γ.IsJacobi R J.val from J.property)

private theorem jet_spec (γ : Segment C a b) {R : CurvatureTensor S} (J : jacobiFields γ R) :
    γ.IsJacobiJet R J.val (jet γ J) :=
  Classical.choose_spec (show γ.IsJacobi R J.val from J.property)

private def jacobiAcceleration (R : CurvatureTensor S) (p : M) (T : TangentSpace S p) :
    TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
  letI : AddCommGroup (TangentSpace S p) :=
    Submodule.addCommGroup (pointDerivations (germEvaluation S p))
  Neg.neg ((LinearMap.applyₗ T).comp ((LinearMap.applyₗ T).comp (R.val p)))

private theorem jet_add (γ : Segment C a b) {R : CurvatureTensor S}
    (J K : jacobiFields γ R) :
    γ.IsJacobiJet R (J + K).val (jet γ J + jet γ K) := by
  intro t ht
  have hJ := jet_spec γ J t ht
  have hK := jet_spec γ K t ht
  have hU := uniqueDiffOn_Icc γ.ordered t ht
  refine ⟨CurveCovariantDerivative.derivative_add C ht hU hJ.1 hK.1, ?_⟩
  let q := γ.phaseRepresentative
  change HasCovariantDerivativeWithinAt C (fun s => (q s).1)
    (fun s => γ.fieldRepresentative (jet γ J) s + γ.fieldRepresentative (jet γ K) s)
    (Icc a b) t (jacobiAcceleration R (q t).1 (q t).2
      (γ.fieldRepresentative J.val t + γ.fieldRepresentative K.val t))
  rw [map_add]
  exact CurveCovariantDerivative.derivative_add C ht hU hJ.2 hK.2

private theorem jet_smul (γ : Segment C a b) {R : CurvatureTensor S}
    (c : ℝ) (J : jacobiFields γ R) :
    γ.IsJacobiJet R (c • J).val (c • jet γ J) := by
  intro t ht
  have h := jet_spec γ J t ht
  refine ⟨CurveCovariantDerivative.derivative_const_smul C h.1 c, ?_⟩
  let q := γ.phaseRepresentative
  change HasCovariantDerivativeWithinAt C (fun s => (q s).1)
    (fun s => c • γ.fieldRepresentative (jet γ J) s)
    (Icc a b) t (jacobiAcceleration R (q t).1 (q t).2 (c • γ.fieldRepresentative J.val t))
  rw [map_smul]
  exact CurveCovariantDerivative.derivative_const_smul C h.2 c

private noncomputable def initialJet (γ : Segment C a b) (R : CurvatureTensor S) :
    jacobiFields γ R →ₗ[ℝ]
      (TangentSpace S (γ.phase γ.left).1 × TangentSpace S (γ.phase γ.left).1) where
  toFun J := (J.val γ.left, jet γ J γ.left)
  map_add' J K := Prod.ext rfl (jet_left_unique γ (jet_spec γ (J + K)) (jet_add γ J K))
  map_smul' c J := Prod.ext rfl (jet_left_unique γ (jet_spec γ (c • J)) (jet_smul γ c J))

private theorem initialJet_bijective (g : RiemannianMetric S)
    (hC : IsLeviCivita g C) (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) (hab : a < b) (hsub : Icc a b ⊆ I.carrier) :
    Function.Bijective (initialJet (restrictSegmentValue C I q hq hab hsub) R) := by
  let γ := restrictSegmentValue C I q hq hab hsub
  have ha : a ∈ I.carrier := hsub γ.left.property
  have extend := Geo0702.jacobiJet_extends g C hC R hR I q hq hab hsub
  constructor
  · intro J K hJK
    obtain ⟨j, v, hj, hjv⟩ := (extend J.val (jet γ J)).mp (jet_spec γ J)
    obtain ⟨k, w, hk, hkw⟩ := (extend K.val (jet γ K)).mp (jet_spec γ K)
    change (J.val γ.left, jet γ J γ.left) = (K.val γ.left, jet γ K γ.left) at hJK
    have hja := hjv γ.left
    have hka := hkw γ.left
    have hpos : k a = j a := hka.1.trans ((congrArg Prod.fst hJK).symm.trans hja.1.symm)
    have hvel : w a = v a := hka.2.trans ((congrArg Prod.snd hJK).symm.trans hja.2.symm)
    obtain ⟨l, _, _, _, huniq⟩ :=
      Geo0701.C0205.exists_unique S g C hC R hR I q hq a ha (j a) (v a)
    apply Subtype.ext
    funext t
    have hjt := huniq j ⟨v, hj⟩ rfl (hj a ha).1 t.val (hsub t.property)
    have hkt := huniq k ⟨w, hk⟩ hpos (hvel ▸ (hk a ha).1) t.val (hsub t.property)
    exact (hjv t).1.symm.trans (hjt.trans (hkt.symm.trans (hkw t).1))
  · rintro ⟨x, y⟩
    obtain ⟨j, ⟨v, hj⟩, hjx, hjy, _⟩ :=
      Geo0701.C0205.exists_unique S g C hC R hR I q hq a ha x y
    have hvy : v a = y := CurveCovariantDerivative.covariantDerivative_unique C
      (mem_univ a) uniqueDiffWithinAt_univ (hj a ha).1 hjy
    let J : γ.Field := fun t => j t.val
    let V : γ.Field := fun t => v t.val
    have hJV : γ.IsJacobiJet R J V :=
      (extend J V).mpr ⟨j, v, hj, fun _ => ⟨rfl, rfl⟩⟩
    let J' : jacobiFields γ R := ⟨J, V, hJV⟩
    refine ⟨J', Prod.ext hjx ?_⟩
    exact (jet_left_unique γ (jet_spec γ J') hJV).trans hvy

theorem jacobiInitialData : JacobiInitialData.{u} := by
  intro n M _ S g C hC R hR a b γ
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  have hγ : γ = restrictSegmentValue C I q hq γ.ordered hsub := by
    cases γ with
    | mk ordered phase hext =>
      dsimp [restrictSegmentValue] at heq ⊢
      congr 1
      exact funext (fun t => (heq t).symm)
  revert hγ
  generalize γ.ordered = hab at *
  intro hγ
  subst γ
  refine ⟨LinearEquiv.ofBijective _ (initialJet_bijective g hC R hR I q hq hab hsub), ?_⟩
  intro J V hV
  exact Prod.ext rfl (jet_left_unique _ (jet_spec _ J) hV)

theorem endpointMultiplicity : EndpointMultiplicity.{u} := by
  intro n M _ S g C hC R hR t γ
  obtain ⟨e, he⟩ := jacobiInitialData g C hC R hR γ
  have eval_left (J : jacobiFields γ R) : (e J).1 = J.val γ.left :=
    congrArg Prod.fst (he J (jet γ J) (jet_spec γ J))
  have init_zero (J : fixedEndpoints γ (jacobiFields γ R)) : e J.val = (0, (e J.val).2) :=
    Prod.ext ((eval_left J.val).trans J.property.1) rfl
  have terminal (J : fixedEndpoints γ (jacobiFields γ R)) :
      terminalValue γ e (e J.val).2 = 0 := by
    change (e.symm (0, (e J.val).2)).val γ.right = 0
    rw [← init_zero J, e.symm_apply_apply]
    exact J.property.2
  let e₀ : fixedEndpoints γ (jacobiFields γ R) ≃ₗ[ℝ] (terminalValue γ e).ker :=
    { toFun := fun J => ⟨(e J.val).2, terminal J⟩
      invFun := fun w => ⟨e.symm (0, w.val),
        (eval_left _).symm.trans (congrArg Prod.fst (e.apply_symm_apply (0, w.val))),
        w.property⟩
      left_inv := fun J => Subtype.ext (by
        change e.symm (0, (e J.val).2) = J.val
        rw [← init_zero J, e.symm_apply_apply])
      right_inv := fun w => Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (0, w.val)))
      map_add' := fun J K => Subtype.ext (congrArg Prod.snd (e.map_add J.val K.val))
      map_smul' := fun c J => Subtype.ext (congrArg Prod.snd (e.map_smul c J.val)) }
  have hr : multiplicity γ R = Module.rank ℝ (terminalValue γ e).ker := e₀.rank_eq
  refine ⟨e, he, ⟨e₀⟩, hr, ?_⟩
  rw [hr]
  refine (Submodule.rank_le _).trans ?_
  obtain ⟨O, hO, hp, ⟨frame⟩⟩ :=
    SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) (γ.phase γ.left).1
  have hd := (frame.basis ⟨_, hp⟩).mk_eq_rank
  simpa using hd.symm.le

private theorem dot_single (x : Euclidean n) (i : Fin n) : dot x (Pi.single i 1) = x i := by
  classical
  simp [dot, Pi.single_apply, mul_ite, Finset.sum_ite_eq']

private theorem pairing_of_basis (g : RiemannianMetric S) (p : M)
    (E : Euclidean n ≃ₗ[ℝ] TangentSpace S p)
    (hE : ∀ i j : Fin n, pairing g p (E (Pi.single i 1)) (E (Pi.single j 1)) =
      if i = j then 1 else 0) (x y : Euclidean n) :
    pairing g p (E x) (E y) = dot x y := by
  classical
  rw [JacobiIVP.equivalence_expansion E x, JacobiIVP.equivalence_expansion E y]
  simp only [dot, pairing, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  change (∑ j, y j * ∑ i, x i * pairing g p (E (Pi.single i 1)) (E (Pi.single j 1))) = _
  simp [hE, mul_ite, Finset.sum_ite_eq', mul_comm]

private theorem initialOrthonormalFrame (g : RiemannianMetric S) (p : M)
    (T : TangentSpace S p) :
    ∃ E : Euclidean n ≃ₗ[ℝ] TangentSpace S p,
      (∀ x y, pairing g p (E x) (E y) = dot x y) ∧
      (pairing g p T T = 1 → ∃ i : Fin n, E (Pi.single i 1) = T) := by
  classical
  let : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  have hdim := (SmoothManifolds.tangent_dimension S p).2
  let preCore : PreInnerProductSpace.Core ℝ (TangentSpace S p) :=
    { inner := fun x y => pairing g p x y
      conj_inner_symm := fun x y => RCLike.conj_to_real.trans (g.symmetric p y x)
      re_inner_nonneg := fun x => by
        change 0 ≤ g.form p x x
        by_cases hx : x = 0
        · simp [hx]
        · exact (g.positive p x hx).le
      add_left := fun x y z => (pairing g p).map_add₂ x y z
      smul_left := fun x y c => by
        change pairing g p (c • x) y = c * pairing g p x y
        exact LinearMap.BilinForm.smul_left (B := pairing g p) c x y }
  let core : InnerProductSpace.Core ℝ (TangentSpace S p) :=
    { __ := preCore
      definite := fun x hx => by
        by_contra h
        exact (g.positive p x h).ne' hx }
  let : NormedAddCommGroup (TangentSpace S p) := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ (TangentSpace S p) := InnerProductSpace.ofCore preCore
  have hBasis (e : OrthonormalBasis (Fin n) ℝ (TangentSpace S p)) :
      ∀ x y, pairing g p (e.toBasis.equivFun.symm x) (e.toBasis.equivFun.symm y) = dot x y := by
    apply pairing_of_basis
    intro i j
    have hsingle (k : Fin n) : e.toBasis.equivFun.symm (Pi.single k 1) = e k := by
      simp only [Module.Basis.equivFun_symm_apply, Pi.single_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    rw [hsingle, hsingle]
    exact (orthonormal_iff_ite.mp e.orthonormal) i j
  by_cases hT : pairing g p T T = 1
  · have hn : 0 < n := by
      have hne : T ≠ 0 := fun h => by simp [h] at hT
      have : Nontrivial (TangentSpace S p) := ⟨⟨T, 0, hne⟩⟩
      rw [← hdim]
      exact Module.finrank_pos
    let i : Fin n := ⟨0, hn⟩
    let v : Fin n → TangentSpace S p := fun _ => T
    have hv : Orthonormal ℝ (({i} : Set (Fin n)).domRestrict v) := by
      rw [orthonormal_iff_ite]
      intro j k
      have hjk : j = k := Subtype.ext (j.property.trans k.property.symm)
      rw [hjk, ite_eq_left rfl]
      exact hT
    obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simpa using hdim)
    refine ⟨e.toBasis.equivFun.symm, hBasis e, fun _ => ⟨i, ?_⟩⟩
    calc
      _ = e i := by
        simp only [Module.Basis.equivFun_symm_apply, Pi.single_apply, ite_smul, one_smul,
          zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rfl
      _ = T := he i (mem_singleton i)
  · let e := (stdOrthonormalBasis ℝ (TangentSpace S p)).reindex (finCongr hdim)
    exact ⟨e.toBasis.equivFun.symm, hBasis e, fun h => (hT h).elim⟩

/-- Propagate an initial orthonormal basis, taking its first vector to be the
velocity when the initial speed is one. -/
theorem exists_adaptedFrame (g : RiemannianMetric S) (hC : IsLeviCivita g C)
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) {s : ℝ} (hs : s ∈ I.carrier) :
    ∃ F : Frame g C I q,
      pairing g (q s).1 (q s).2 (q s).2 = 1 →
        ∃ i : Fin n, ∀ t ∈ I.carrier, F.atTime t (Pi.single i 1) = (q t).2 := by
  classical
  obtain ⟨E, hE, hT⟩ := initialOrthonormalFrame g (q s).1 (q s).2
  let P (t : ℝ) : Euclidean n ≃ₗ[ℝ] TangentSpace S (q t).1 :=
    if ht : t ∈ I.carrier then E.trans
      (LinearEquiv.ofBijective (JacobiIVP.parallelEvolutionLinearMap C I q hq s hs t ht)
        (JacobiIVP.parallelEvolutionLinearMap_bijective C I q hq s hs t ht))
    else JacobiIVP.tangentCoordinates (q t).1
  have hPapp (x : Euclidean n) (t : ℝ) (ht : t ∈ I.carrier) :
      P t x = JacobiIVP.globalParallelField C I q hq s hs (E x) t := by
    simp only [P, dite_eq_left ht, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
    rfl
  have hP0 (x : Euclidean n) : P s x = E x :=
    (hPapp x s hs).trans (JacobiIVP.globalParallelField_initial C I q hq s hs (E x))
  have hP (x : Euclidean n) (t : ℝ) (ht : t ∈ I.carrier) :
      HasCovariantDerivativeAt C (fun s => (q s).1) (fun s => P s x) t 0 := by
    apply ParallelTransport.derivative_field_congr C (mem_univ t) _
      (JacobiIVP.globalParallelField_parallel C I q hq s hs (E x) t ht)
    rw [nhdsWithin_univ]
    filter_upwards [I.isOpen.mem_nhds ht] with r hr using (hPapp x r hr).symm
  have hprod (x y : Euclidean n) (t : ℝ) (ht : t ∈ I.carrier) :
      HasDerivAt (fun r => pairing g (q r).1 (P r x) (P r y)) 0 t := by
    have hd := ParallelTransport.metric_pairing_deriv C g hC.2
      (mem_univ t) uniqueDiffWithinAt_univ (hP x t ht) (hP y t ht)
    change HasDerivWithinAt (fun r => pairing g (q r).1 (P r x) (P r y))
      (pairing g (q t).1 0 (P t y) + pairing g (q t).1 (P t x) 0) univ t at hd
    rw [LinearMap.BilinForm.zero_left, LinearMap.BilinForm.zero_right, zero_add] at hd
    exact hasDerivWithinAt_univ.mp hd
  refine ⟨⟨P, hP, ?_⟩, ?_⟩
  · intro t ht x y
    obtain ⟨c, hc⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero I.ordConnected.isPreconnected
      (fun r hr => (hprod x y r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hprod x y r hr).deriv)
    have heq := (hc t ht).trans (hc s hs).symm
    change pairing g (q t).1 (P t x) (P t y) = pairing g (q s).1 (P s x) (P s y) at heq
    rw [heq, hP0, hP0, hE]
  · intro hunit
    obtain ⟨i, hi⟩ := hT hunit
    refine ⟨i, fun t ht => (hPapp _ t ht).trans ?_⟩
    exact (JacobiIVP.globalParallelField_unique C I q hq s hs (E (Pi.single i 1))
      (fun r => (q r).2) hi.symm (fun r hr => (hq r hr).2) t ht).symm

theorem radial_symmetric (g : RiemannianMetric S) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S} (F : Frame g C I q)
    {t : ℝ} (ht : t ∈ I.carrier) (x y : Euclidean n) :
    dot (radial R q F.atTime t x) y = dot x (radial R q F.atTime t y) := by
  rw [← F.orthonormal t ht, ← F.orthonormal t ht]
  simp only [radial, LinearEquiv.apply_symm_apply]
  let p := (q t).1
  let v := (q t).2
  rw [show pairing g p (F.atTime t x) (R.val p (F.atTime t y) v v) =
      pairing g p (R.val p (F.atTime t y) v v) (F.atTime t x) from g.symmetric p _ _]
  change P202.CurvatureData.curvatureForm g R p (F.atTime t x) v v (F.atTime t y) =
    P202.CurvatureData.curvatureForm g R p (F.atTime t y) v v (F.atTime t x)
  have he := CurvatureAlgebra.form_pair_exchange C g hC R hR p
    (F.atTime t x) v v (F.atTime t y)
  have hf := CurvatureAlgebra.form_skew_first C g R hR p
    v (F.atTime t y) (F.atTime t x) v
  have hl := CurvatureAlgebra.form_skew_last C g hC.2 R hR p
    (F.atTime t y) v (F.atTime t x) v
  exact he.trans (hf.trans ((congrArg Neg.neg hl).trans (neg_neg _)))

theorem radial_normal (g : RiemannianMetric S) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S} (F : Frame g C I q)
    {t : ℝ} (ht : t ∈ I.carrier) (i : Fin n)
    (hi : F.atTime t (Pi.single i 1) = (q t).2) (x : Euclidean n) :
    (pairing g (q t).1 (F.atTime t x) (q t).2 = 0 ↔ x i = 0) ∧
      radial R q F.atTime t x i = 0 := by
  constructor
  · rw [← hi, F.orthonormal t ht, dot_single]
  · rw [← dot_single (radial R q F.atTime t x) i, ← F.orthonormal t ht, hi]
    simpa only [radial, LinearEquiv.apply_symm_apply] using
      JacobiIVP.curvature_radial_orthogonal g C hC R hR (q t).1 (F.atTime t x) (q t).2

section ClosedInterval

set_option quotPrecheck false

variable (g : RiemannianMetric S) {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
  (hq : IsGeodesicOn S C I.carrier q) (hab : a < b) (hsub : Icc a b ⊆ I.carrier)
  (F : Frame g C I q)

local notation "γ" => restrictSegmentValue C I q hq hab hsub
local notation "c" => baseCurve γ
local notation "P" => F.atTime
local notation "P₀" => (fun t : ℝ => P (projIcc a b hab.le t).val)
local notation "X" => (fun (V : (γ).Field) (t : ℝ) =>
  (P₀ t).symm ((γ).fieldRepresentative V t))

private theorem clamped_parallel {J : Set ℝ} (hJ : J ⊆ Icc a b)
    {t : ℝ} (ht : t ∈ J) (x : Euclidean n) :
    HasCovariantDerivativeWithinAt C c (fun r => P₀ r x) J t 0 := by
  have ht' := hsub (hJ ht)
  have he : EqOn (fun r => (q r).1) c J := by
    intro r hr
    change (q r).1 = (q (projIcc a b hab.le r).val).1
    rw [projIcc_of_mem hab.le (hJ hr)]
  have hf (r : ℝ) (hr : r ∈ J) : HEq (P r x) (P₀ r x) := by
    change HEq (P r x) (P (projIcc a b hab.le r).val x)
    have htime := congrArg Subtype.val (projIcc_of_mem hab.le (hJ hr))
    exact (show ∀ {z : ℝ}, z = r → HEq (P r x) (P z x) from
      fun {z} hz => by cases hz; rfl) htime
  have h := GeodesicCriticalityCorners.hasCovariantDerivativeWithinAt_congr_eqOn
    C ht he hf (SecondVariation.hasCovariantDerivativeWithinAt_mono C
      (F.parallel x t ht') (subset_univ J))
  rw [GeodesicCriticalityCorners.cast_tangent_zero (he ht)] at h
  exact h

/-- Covariant differentiation in parallel coordinates, including one-sided
derivatives at the ends of any piece. -/
theorem closed_derivative_iff (hC : IsLeviCivita g C) (V : (γ).Field)
    {J : Set ℝ} (hJ : J ⊆ Icc a b) {t : ℝ} (ht : t ∈ J)
    (hD : UniqueDiffWithinAt ℝ J t) (w : Euclidean n) :
    HasDerivWithinAt (X V) w J t ↔
      HasCovariantDerivativeWithinAt C c (extendField γ V) J t (P₀ t w) := by
  have hrepair : ∀ s ∈ J, P₀ s (X V s) = extendField γ V s := by
    intro s hs
    have hs' : a ≤ s ∧ s ≤ b := hJ hs
    rw [extendField, ite_eq_left hs']
    exact (P₀ s).apply_symm_apply _
  have hder (i : Fin n) := clamped_parallel g hq hab hsub F hJ ht (Pi.single i 1)
  constructor
  · intro hd
    obtain ⟨v, hv, _⟩ := clamped_parallel g hq hab hsub F hJ ht 0
    have hf := ParallelTransport.derivative_field_finset_sum C ht hD hv Finset.univ
      (fun (i : Fin n) s => (X V s i) • P₀ s (Pi.single i 1))
      (fun i => w i • P₀ t (Pi.single i 1))
      (fun i _ => by
        have hh := CurveCovariantDerivative.derivative_smul C (hder i)
          (hasDerivWithinAt_pi.mp hd i)
        rw [smul_zero, add_zero] at hh
        exact hh)
    have heq : (fun s => ∑ i : Fin n, X V s i • P₀ s (Pi.single i 1)) =
        fun s => P₀ s (X V s) :=
      funext fun s => (JacobiIVP.equivalence_expansion (P₀ s) (X V s)).symm
    have hf' : HasCovariantDerivativeWithinAt C c (fun s => P₀ s (X V s)) J t (P₀ t w) :=
      (JacobiIVP.equivalence_expansion (P₀ t) w).symm ▸ heq ▸ hf
    exact SecondVariation.hasCovariantDerivativeWithinAt_congr_field C ht hf'
      (fun s hs => (hrepair s hs).symm)
  · intro hd
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hpair (s : ℝ) (hs : s ∈ J) :
        pairing g (c s) (extendField γ V s) (P₀ s (Pi.single i 1)) = X V s i := by
      rw [← hrepair s hs]
      exact (F.orthonormal _ (hsub (projIcc a b hab.le s).property) _ _).trans (dot_single _ i)
    have vpair : pairing g (c t) (P₀ t w) (P₀ t (Pi.single i 1)) = w i :=
      (F.orthonormal _ (hsub (projIcc a b hab.le t).property) _ _).trans (dot_single _ i)
    have hf := ParallelTransport.metric_pairing_deriv C g hC.2 ht hD hd (hder i)
    change HasDerivWithinAt (fun s => pairing g (c s) (extendField γ V s) (P₀ s (Pi.single i 1)))
      (pairing g (c t) (P₀ t w) (P₀ t (Pi.single i 1)) +
        pairing g (c t) (extendField γ V t) 0) J t at hf
    rw [LinearMap.BilinForm.zero_right, add_zero, vpair] at hf
    exact hf.congr (fun s hs => (hpair s hs).symm) (hpair t ht).symm

/-- The Jacobi equation and its first derivative witness in a parallel frame. -/
theorem jacobi_jet_iff (hC : IsLeviCivita g C) (R : CurvatureTensor S)
    (J V : (γ).Field) :
    (γ).IsJacobiJet R J V ↔
      ∀ t ∈ Icc a b, HasDerivWithinAt (X J) (X V t) (Icc a b) t ∧
        HasDerivWithinAt (X V) (-(radial R q P t (X J t))) (Icc a b) t := by
  have hfield (W : (γ).Field) : ∀ s ∈ Icc a b,
      extendField γ W s = (γ).fieldRepresentative W s :=
    fun s hs => ite_eq_left (show a ≤ s ∧ s ≤ b from hs)
  have hv (W : (γ).Field) (t : ℝ) : P₀ t (X W t) = (γ).fieldRepresentative W t :=
    (P₀ t).apply_symm_apply _
  have hcurv (t : ℝ) (ht : t ∈ Icc a b) :
      P₀ t (-(radial R q P t (X J t))) =
        -(R.val (c t) ((γ).fieldRepresentative J t)
          ((γ).phaseRepresentative t).2 ((γ).phaseRepresentative t).2) := by
    rw [← hv J t, map_neg]
    change -(P (projIcc a b hab.le t).val (radial R q P t (X J t))) =
      -(R.val (q (projIcc a b hab.le t).val).1
        (P (projIcc a b hab.le t).val (X J t))
        (q (projIcc a b hab.le t).val).2 (q (projIcc a b hab.le t).val).2)
    rw [projIcc_of_mem hab.le ht]
    simp only [radial, LinearEquiv.apply_symm_apply]
  have hder (W : (γ).Field) (t : ℝ) (ht : t ∈ Icc a b) (w : Euclidean n) :
      HasDerivWithinAt (X W) w (Icc a b) t ↔
        HasCovariantDerivativeWithinAt C c ((γ).fieldRepresentative W) (Icc a b) t (P₀ t w) := by
    rw [closed_derivative_iff g hq hab hsub F hC W Subset.rfl ht
      (uniqueDiffOn_Icc hab t ht) w]
    exact ⟨fun h => SecondVariation.hasCovariantDerivativeWithinAt_congr_field C ht h
      (fun s hs => (hfield W s hs).symm),
      fun h => SecondVariation.hasCovariantDerivativeWithinAt_congr_field C ht h
        (fun s hs => hfield W s hs)⟩
  change (∀ t ∈ Icc a b, _) ↔ _
  apply forall₂_congr
  intro t ht
  rw [hder J t ht, hder V t ht, hv V t, hcurv t ht]

open P202.SecondVariationData
open private base_smooth fieldRegular_c1 from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData

private theorem clamped_velocity {t : ℝ} (ht : t ∈ Icc a b) :
    segmentTangent S c a b t = ((γ).phaseRepresentative t).2 := by
  have hd := (hq t (hsub ht)).1
  obtain ⟨hc, d, hd, hp, hv⟩ := hd
  have h₀ : HasVelocityWithinAt S (fun r => (q r).1) (Icc a b) t (q t).2 :=
    ⟨hc.mono (subset_univ _), d, hd, hp, hv.mono (subset_univ _)⟩
  have he : EqOn (fun r => (q r).1) c (Icc a b) := by
    intro r hr
    change (q r).1 = (q (projIcc a b hab.le r).val).1
    rw [projIcc_of_mem hab.le hr]
  have hw := GeodesicCriticalityCorners.hasVelocityWithinAt_congr_eqOn ht he h₀
  have hT : cast (congrArg (TangentSpace S) (he ht)) (q t).2 =
      ((γ).phaseRepresentative t).2 := by
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    change HEq (q t).2 (q (projIcc a b hab.le t).val).2
    have htime := congrArg Subtype.val (projIcc_of_mem hab.le ht)
    exact (show ∀ {z : ℝ}, z = t → HEq (q t).2 (q z).2 from
      fun {z} hz => by cases hz; rfl) htime
  exact CurveCovariantDerivative.velocity_unique ht (uniqueDiffOn_Icc hab t ht)
    (FirstVariation.segmentVelocity_spec (base_smooth γ) (by norm_num) ht) (hT ▸ hw)

private theorem covariantDerivative_piecewise {m : ℕ∞} (hm : 1 ≤ m) (V : (γ).Field)
    (Q : Partition a b) (hQ : ∀ i, FieldRegularOn m γ V (Q.piece i))
    {t : ℝ} (ht : t ∈ Ioo a b) (hn : ∀ i, t ≠ Q.node i) :
    ∃ D, HasCovariantDerivativeWithinAt C c (extendField γ V) (Icc a b) t D := by
  have hbase := base_smooth γ
  have hbase' : P202.FirstVariationData.SmoothVariationOn S (fun z => c z.2) 1
      (Q.node 0) (Q.node (Fin.last (Q.interiorNodes + 1))) := by
    rw [Q.first, Q.last]
    exact hbase
  have ht' : t ∈ Ioo (Q.node 0) (Q.node (Fin.last (Q.interiorNodes + 1))) := by
    rwa [Q.first, Q.last]
  have h := SecondVariation.piecewise_exists_covariantDerivative C Q.node Q.strictMono
    hbase' (fun i => fieldRegular_c1 hm (hQ i)) ht' hn
  rwa [Q.first, Q.last] at h

/-- Rewriting the integral avoids all partition nodes, where ordinary
derivatives of the piecewise regular field need not exist. -/
theorem index_integral_coordinates (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (V W : (γ).Field)
    {m : ℕ∞} (hm : 1 ≤ m) (hV : IsPiecewiseRegular m γ V)
    (hW : IsPiecewiseRegular m γ W) :
    indexIntegral g R γ V W = ∫ t in a..b,
      (dot (deriv (X V) t) (deriv (X W) t) - dot (radial R q P t (X V t)) (X W t)) := by
  classical
  obtain ⟨Q, hQ⟩ := hV
  obtain ⟨L, hL⟩ := hW
  let N : Finset ℝ := Finset.univ.image Q.node ∪ Finset.univ.image L.node
  unfold indexIntegral P202.SecondVariationData.indexForm
  apply PiecewiseCurves.integral_eq_of_eqOn_off_finite N
  intro t ht hn
  have hQn (i) : t ≠ Q.node i := fun h => hn
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
  have hLn (i) : t ≠ L.node i := fun h => hn
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
  have htb : t ≠ b := Q.last ▸ hQn _
  rw [uIoc_of_le hab.le] at ht
  have ht₀ : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  have ht₁ := Ioo_subset_Icc_self ht₀
  have hD := uniqueDiffOn_Icc hab t ht₁
  have d_formula (Z : (γ).Field)
      (hZ : ∃ D, HasCovariantDerivativeWithinAt C c (extendField γ Z) (Icc a b) t D) :
      covariantDerivativeWithin C c (extendField γ Z) (Icc a b) t = P₀ t (deriv (X Z) t) := by
    obtain ⟨D, hDZ⟩ := hZ
    have hZ' := (closed_derivative_iff g hq hab hsub F hC Z Subset.rfl ht₁ hD
      ((P₀ t).symm D)).mpr (by simpa only [LinearEquiv.apply_symm_apply] using hDZ)
    rw [(hZ'.hasDerivAt (Icc_mem_nhds ht₀.1 ht₀.2)).deriv,
      LinearEquiv.apply_symm_apply]
    exact CurveCovariantDerivative.covariantDerivativeWithin_eq C ht₁ hD hDZ
  have field_value (Z : (γ).Field) : extendField γ Z t = P₀ t (X Z t) :=
    (ite_eq_left (show a ≤ t ∧ t ≤ b from ht₁)).trans ((P₀ t).apply_symm_apply _).symm
  have curvature_value :
      R.val (c t) (P₀ t (X V t)) ((γ).phaseRepresentative t).2
        ((γ).phaseRepresentative t).2 = P₀ t (radial R q P t (X V t)) := by
    let z := X V t
    change R.val (q (projIcc a b hab.le t).val).1 (P (projIcc a b hab.le t).val z)
      (q (projIcc a b hab.le t).val).2 (q (projIcc a b hab.le t).val).2 =
        P (projIcc a b hab.le t).val (radial R q P t z)
    rw [projIcc_of_mem hab.le ht₁]
    exact ((P t).apply_symm_apply _).symm
  unfold indexIntegrand
  rw [d_formula V (covariantDerivative_piecewise hq hab hsub hm V Q hQ ht₀ hQn),
    d_formula W (covariantDerivative_piecewise hq hab hsub hm W L hL ht₀ hLn),
    field_value V, field_value W, clamped_velocity hq hab hsub ht₁, curvature_value]
  have hort := F.orthonormal _ (hsub (projIcc a b hab.le t).property)
  exact congrArg₂ (· - ·) (hort _ _) (hort _ _)

end ClosedInterval

private theorem smooth_of_linear_equation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} (hU : IsOpen U) {A : ℝ → E →L[ℝ] E}
    (hA : ContDiffOn ℝ ∞ A U) {f : ℝ → E}
    (hf : ∀ t ∈ U, HasDerivAt f (A t (f t)) t) :
    ContDiffOn ℝ ∞ f U := by
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero =>
    exact contDiffOn_zero.mpr fun t ht => (hf t ht).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun t ht => (hf t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((hA.of_le (by simp)).clm_apply ih).congr (fun t ht => (hf t ht).deriv)

set_option maxHeartbeats 600000 in
/-- The fundamental solution operator of the smooth first-order system is
smooth in time. Evaluating it gives joint smoothness in time and initial data. -/
theorem smooth_coordinate_solutions (I : D13Unified.OpenTimeInterval)
    (A : ℝ → Euclidean n →L[ℝ] Euclidean n)
    (hA : ContDiffOn ℝ ∞ A I.carrier) {a : ℝ} (ha : a ∈ I.carrier) :
    ∃ U : (Euclidean n × Euclidean n) → ℝ → Euclidean n,
      ContDiffOn ℝ ∞ (fun z : ℝ × (Euclidean n × Euclidean n) => U z.2 z.1)
        (I.carrier ×ˢ univ) ∧
      ∀ d, U d a = d.1 ∧ deriv (U d) a = d.2 ∧
        ∀ t ∈ I.carrier, HasDerivAt (deriv (U d)) (-(A t (U d t))) t := by
  let E := Euclidean n × Euclidean n
  let B : ℝ → E →L[ℝ] E := fun t => JacobiIVP.secondOrderOperator (A t)
  have hB : ContDiffOn ℝ ∞ B I.carrier := by
    let L : ((E →L[ℝ] Euclidean n) × (E →L[ℝ] Euclidean n)) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearMap
    have h₁ : ContDiffOn ℝ ∞ (fun _ : ℝ => ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean n))
        I.carrier := contDiffOn_const
    have h₂ : ContDiffOn ℝ ∞ (fun t => -((A t).comp
        (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean n)))) I.carrier :=
      (hA.clm_comp contDiffOn_const).neg
    exact L.contDiff.comp_contDiffOn (h₁.prodMk h₂)
  obtain ⟨Y, _, hYa, hY', _, _, _⟩ :=
    D13Unified.Ch07.LinearSystemExistence.algebra_existence I.toTimeInterval B a 1 ha hB.continuousOn
  have hY (t : ℝ) (ht : t ∈ I.carrier) : HasDerivAt Y (B t * Y t) t :=
    (hY' t ht).hasDerivAt (I.isOpen.mem_nhds ht)
  have hYcd : ContDiffOn ℝ ∞ Y I.carrier := by
    rw [contDiffOn_infty]
    intro k
    induction k with
    | zero => exact contDiffOn_zero.mpr fun t ht => (hY t ht).continuousAt.continuousWithinAt
    | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen I.isOpen]
      refine ⟨fun t ht => (hY t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact ((hB.of_le (by simp)).mul ih).congr (fun t ht => (hY t ht).deriv)
  let U : E → ℝ → Euclidean n := fun d t => (Y t d).1
  let V : E → ℝ → Euclidean n := fun d t => (Y t d).2
  refine ⟨U, ((hYcd.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).clm_apply
    contDiff_snd.contDiffOn).fst, ?_⟩
  intro d
  have hy (t : ℝ) (ht : t ∈ I.carrier) :
      HasDerivAt (fun r => Y r d) (V d t, -(A t (U d t))) t := by
    change HasDerivAt (fun r => Y r d) (B t (Y t d)) t
    have hh := (hY t ht).clm_apply (hasDerivAt_const t d)
    rw [map_zero, add_zero] at hh
    exact hh
  have hU (t : ℝ) (ht : t ∈ I.carrier) : HasDerivAt (U d) (V d t) t :=
    (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean n)).hasFDerivAt.comp_hasDerivAt t (hy t ht)
  have hV (t : ℝ) (ht : t ∈ I.carrier) : HasDerivAt (V d) (-(A t (U d t))) t :=
    (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean n)).hasFDerivAt.comp_hasDerivAt t (hy t ht)
  refine ⟨by simp [U, hYa], by rw [(hU a ha).deriv]; simp [V, hYa], ?_⟩
  intro t ht
  apply (hV t ht).congr_of_eventuallyEq
  filter_upwards [I.isOpen.mem_nhds ht] with r hr using (hU r hr).deriv

open SmoothManifolds.MapData
open P202.CurveData
open private matrixAlong_chart connectionFormCoordinates connectionFormCoordinates_smooth contDiffOn_vectorAction
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Transport

private theorem position_coordinates_smooth
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) {t : ℝ} (ht : t ∈ I.carrier)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (hp : (q t).1 ∈ d.source) :
    ContDiffAt ℝ ∞ (fun r => (d (q r).1).val) t := by
  obtain ⟨G, _, hbridge⟩ := GeodesicIVP.spray_exists S C
  have hqi := (hbridge I q).mpr hq
  have hπ := SmoothManifolds.TangentBundle.projection_smooth S (tangentStructure S)
  obtain ⟨e, he, heq⟩ := (phaseManifold S).smoothStructure.property.1.1 (q t)
  obtain ⟨U, hU, hpU, f, hf, hrep⟩ := (hπ (q t)).2 e he d hd heq hp
  have hqcoord := (hqi.2 t ht e he heq).1
  exact ((hf.contDiffAt (hU.mem_nhds hpU)).comp t hqcoord).congr_of_eventuallyEq
    (hrep.comp_tendsto (hqi.1.continuousAt (I.isOpen.mem_nhds ht))).symm

private theorem parallel_frame_smooth (g : RiemannianMetric S)
    {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
    (hq : IsGeodesicOn S C I.carrier q) (F : Frame g C I q)
    (x : Euclidean n) (O : Set M) (hO : IsOpen O) (f : LocalFrame (tangentBundle S) O hO) :
    ContDiffOn ℝ ∞ (coefficientsAlong f (fun t => (q t).1) (fun t => F.atTime t x))
      (I.carrier ∩ {t | (q t).1 ∈ O}) := by
  let c := fun t => (q t).1
  let K := I.carrier ∩ c ⁻¹' O
  have hc : ContinuousOn c I.carrier := fun t ht => (hq t ht).1.1.mono (subset_univ _)
  have hK : IsOpen K := hc.isOpen_inter_preimage I.isOpen hO
  have hcK : ContinuousOn c K := hc.mono inter_subset_left
  have hc₁ := PiecewiseCurves.CoordinateC1On.mono (JacobiIVP.geodesic_coordinateC1 C I q hq)
    (show K ⊆ I.carrier from inter_subset_left)
  let D := ParallelTransport.matrixAlong C f c K
  have hD : ContDiffOn ℝ ∞ D K := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j t ht
    obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 (c t)
    have hCt := hcK.continuousAt (hK.mem_nhds ht)
    have hsd := position_coordinates_smooth I q hq ht.1 d hd hp
    obtain ⟨U, hU, hpU, G, hG, hrep⟩ :=
      (connectionFormCoordinates_smooth C f hd i j ht.2 hp).2 d hd hp
    have hcomp := (hG.contDiffAt (hU.mem_nhds hpU)).comp t hsd
    have hcomp' := hcomp.congr_of_eventuallyEq (hrep.comp_tendsto hCt).symm
    have hder := hsd.derivWithin (m := ∞) (by simp)
    have hsm : ContDiffAt ℝ ∞ (fun s => ∑ k : Fin n,
        connectionFormCoordinates C f d hd i j (c s) k *
          deriv (fun u => (d (c u)).val) s k) t := by
      apply ContDiffAt.sum
      intro k _
      exact ((ContinuousLinearMap.proj k).contDiff.contDiffAt.comp t hcomp').mul
        ((ContinuousLinearMap.proj k).contDiff.contDiffAt.comp t hder)
    apply (hsm.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hK.mem_nhds ht, hCt.eventually (d.open_source.mem_nhds hp)] with s hs hps
    rw [show D s i j = _ from matrixAlong_chart C f hc₁ hcK hK.uniqueDiffOn hd hs hs.2 hps i j]
    rw [derivWithin_of_mem_nhds (hK.mem_nhds hs)]
  let v := coefficientsAlong f c (fun t => F.atTime t x)
  apply smooth_of_linear_equation hK (contDiffOn_vectorAction hD).neg
  intro t ht
  have hpd := SecondVariation.hasCovariantDerivativeWithinAt_mono C
    (F.parallel x t ht.1) (subset_univ K)
  obtain ⟨w, hw⟩ := CurveCovariantDerivative.exists_coefficients_deriv C ht hpd f ht.2
  have hvel := PiecewiseCurves.withinVelocity_spec hc₁ hcK ht
  have heq := CurveCovariantDerivative.local_formula C ht (hK.uniqueDiffOn t ht)
    hpd f ht.2 hvel hw
  have heq' := congrArg (f.basis ⟨c t, ht.2⟩).equivFun heq
  dsimp only [c, frameDerivative] at heq'
  rw [map_zero, LinearEquiv.apply_symm_apply] at heq'
  have hsum : 0 = w + (D t).mulVec (v t) := by
    have hsO : c t ∈ O := ht.2
    simpa only [D, ParallelTransport.matrixAlong, dite_eq_left hsO, v] using heq'
  have hwval : w = -(D t).mulVec (v t) := (eq_neg_of_add_eq_zero_left hsum.symm)
  change HasDerivAt v (-(D t).mulVec (v t)) t
  exact hwval ▸ hw.hasDerivAt (hK.mem_nhds ht)

private theorem smooth_frame_operator (g : RiemannianMetric S)
    {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
    (hq : IsGeodesicOn S C I.carrier q) (F : Frame g C I q)
    {O : Set M} {hO : IsOpen O} (f : LocalFrame (tangentBundle S) O hO)
    {t : ℝ} (ht : t ∈ I.carrier) (hp : (q t).1 ∈ O) :
    ContDiffAt ℝ ∞ (fun s => JacobiIVP.frameCoordinateOperator f F.atTime s) t := by
  have hc : ContinuousAt (fun s => (q s).1) t :=
    (continuousWithinAt_univ _ _).mp (hq t ht).1.1
  have hK : I.carrier ∩ {t | (q t).1 ∈ O} ∈ 𝓝 t :=
    inter_mem (I.isOpen.mem_nhds ht) (hc.eventually (hO.mem_nhds hp))
  unfold JacobiIVP.frameCoordinateOperator JacobiIVP.columnOperator
  apply ContDiffAt.sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ (Euclidean n) (Euclidean n)
    (ContinuousLinearMap.proj i)).contDiff.contDiffAt.comp t
      ((parallel_frame_smooth g hq F (Pi.single i 1) O hO f).contDiffAt hK)

section Regularity

variable (g : RiemannianMetric S) {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
  (hq : IsGeodesicOn S C I.carrier q) (hab : a < b) (hsub : Icc a b ⊆ I.carrier)
  (F : Frame g C I q)
set_option quotPrecheck false
local notation "γ" => restrictSegmentValue C I q hq hab hsub
local notation "c" => baseCurve γ
local notation "X" => (fun (V : (γ).Field) (s : ℝ) =>
  (F.atTime (projIcc a b hab.le s).val).symm ((γ).fieldRepresentative V s))

/-- Changes between the ordinary local bundle frames and the parallel
frame preserve extensions of any specified differentiability order. -/
theorem field_regular_iff (m : ℕ∞) (V : (γ).Field) {J : Set ℝ} (hJ : J ⊆ Icc a b) :
    FieldRegularOn m γ V J ↔ HasCoordinateRegularity m (X V) J := by
  have hc : ContinuousOn c (Icc a b) := fun t ht => by
    have hb : EqOn c (fun s => (q s).1) (Icc a b) := by
      intro s hs
      change (q (projIcc a b hab.le s).val).1 = (q s).1
      rw [projIcc_of_mem hab.le hs]
    exact ((hq t (hsub ht)).1.1.mono (subset_univ _)).congr hb (hb ht)
  have hformula {O : Set M} {hO : IsOpen O} (f : LocalFrame (tangentBundle S) O hO)
      (s : ℝ) (hs : s ∈ J) (hp : c s ∈ O) :
      JacobiIVP.frameCoordinateOperator f F.atTime s (X V s) =
        coefficientsAlong f c (extendField γ V) s := by
    have hs' : a ≤ s ∧ s ≤ b := hJ hs
    have htime := congrArg Subtype.val (projIcc_of_mem hab.le (hJ hs))
    calc
      _ = JacobiIVP.frameCoordinateOperator f F.atTime (projIcc a b hab.le s).val (X V s) :=
        congrArg (fun r => JacobiIVP.frameCoordinateOperator f F.atTime r (X V s)) htime.symm
      _ = (f.basis ⟨c s, hp⟩).equivFun ((γ).fieldRepresentative V s) :=
        (JacobiIVP.frameCoordinateOperator_apply f F.atTime hp _).trans
          (congrArg _ ((F.atTime (projIcc a b hab.le s).val).apply_symm_apply _))
      _ = _ := by
        rw [CurveCovariantDerivative.coefficientsAlong_of_mem f c (extendField γ V) s hp,
          extendField, ite_eq_left hs']
  constructor
  · intro h t ht
    obtain ⟨O, hO, hp, ⟨f⟩⟩ :=
      SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) (c t)
    obtain ⟨v, hv, he⟩ := h t ht O hO f hp
    let Q := fun s => JacobiIVP.frameCoordinateOperator f F.atTime s
    have htQ := hsub (hJ ht)
    have hp' : (q t).1 ∈ O := by
      change (q (projIcc a b hab.le t).val).1 ∈ O at hp
      rwa [projIcc_of_mem hab.le (hJ ht)] at hp
    have hu := JacobiIVP.frameCoordinateOperator_isUnit f F.atTime hp'
    have hQc := (smooth_frame_operator g hq F f htQ hp').of_le (show (m : ℕ∞ω) ≤ ∞ by simp)
    have hInv : ContDiffAt ℝ m Ring.inverse (Q t) := by
      simpa only [IsUnit.unit_spec] using (contDiffAt_ringInverse (𝕜 := ℝ) (n := m) hu.unit)
    have hv' : ContDiffAt ℝ m (fun s => Ring.inverse (Q s) (v s)) t :=
      ((hInv.comp t hQc).clm_apply hv)
    refine ⟨_, hv', ?_⟩
    filter_upwards [he, self_mem_nhdsWithin, ((hc.mono hJ) t ht).eventually (hO.mem_nhds hp)]
      with s heq hs hsO
    have hsO' : (q s).1 ∈ O := by
      change (q (projIcc a b hab.le s).val).1 ∈ O at hsO
      rwa [projIcc_of_mem hab.le (hJ hs)] at hsO
    have hh := congrArg (fun L : Euclidean n →L[ℝ] Euclidean n => L (X V s))
      (Ring.inverse_mul_cancel (Q s) (JacobiIVP.frameCoordinateOperator_isUnit f F.atTime hsO'))
    change Ring.inverse (Q s) (Q s (X V s)) = X V s at hh
    rw [hformula f s hs hsO, heq] at hh
    exact hh.symm
  · intro h t ht O hO f hp
    obtain ⟨v, hv, he⟩ := h t ht
    have hp' : (q t).1 ∈ O := by
      change (q (projIcc a b hab.le t).val).1 ∈ O at hp
      rwa [projIcc_of_mem hab.le (hJ ht)] at hp
    have hQc := (smooth_frame_operator g hq F f (hsub (hJ ht)) hp').of_le
      (show (m : ℕ∞ω) ≤ ∞ by simp)
    refine ⟨_, hQc.clm_apply hv, ?_⟩
    filter_upwards [he, self_mem_nhdsWithin, ((hc.mono hJ) t ht).eventually (hO.mem_nhds hp)]
      with s heq hs hsO using (hformula f s hs hsO).symm.trans (congrArg _ heq)

end Regularity

private theorem radial_eq_operator (R : CurvatureTensor S) (q : ℝ → Phase S)
    (P : (t : ℝ) → Euclidean n ≃ₗ[ℝ] TangentSpace S (q t).1)
    (t : ℝ) (x : Euclidean n) :
    radial R q P t x = JacobiIVP.radialCoordinateOperator R q P t x := by
  symm
  simpa only [radial, LinearEquiv.symm_apply_apply] using
    JacobiIVP.radialCoordinateOperator_coordinates R q P t (P t x)

private theorem smooth_radial_columns (g : RiemannianMetric S)
    {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
    (hq : IsGeodesicOn S C I.carrier q) (F : Frame g C I q) (R : CurvatureTensor S)
    (x : Euclidean n) : ContDiffOn ℝ ∞ (fun r => radial R q F.atTime r x) I.carrier := by
  classical
  intro t ht
  let c := fun s => (q s).1
  let B := tangentBundle S
  let X := fun s => F.atTime s x
  let T := fun s => (q s).2
  obtain ⟨d, hd, hpd⟩ := S.smoothStructure.property.1.1 (c t)
  let i : SmoothManifolds.BundleOperationsData.TangentIndex S := ⟨d, hd⟩
  have hp : c t ∈ B.baseSet i := (tangentRealization S).baseSet i ▸ hpd
  have hi := GeodesicIVP.tangent_baseSet_isOpen i
  let f := SmoothManifolds.ConstantRankBundles.trivializationFrame B i
  have hc : ContinuousAt c t := (continuousWithinAt_univ _ _).mp (hq t ht).1.1
  have hK : I.carrier ∩ c ⁻¹' B.baseSet i ∈ 𝓝 t :=
    inter_mem (I.isOpen.mem_nhds ht) (hc.eventually (hi.mem_nhds hp))
  have hframe (Y : (s : ℝ) → TangentSpace S (c s))
      (hY : ∀ s ∈ I.carrier, HasCovariantDerivativeAt C c Y s 0) :
      ContDiffAt ℝ ∞ (coefficientsAlong f c Y) t := by
    let y : Euclidean n := (F.atTime t).symm (Y t)
    have hYe : ∀ s ∈ I.carrier, Y s = F.atTime s y := by
      intro s hs
      have h0 : F.atTime t y = Y t := (F.atTime t).apply_symm_apply (Y t)
      exact (JacobiIVP.globalParallelField_unique C I q hq t ht (Y t) Y rfl hY s hs).trans
        (JacobiIVP.globalParallelField_unique C I q hq t ht (Y t) (fun s => F.atTime s y)
          h0 (F.parallel y) s hs).symm
    apply ((parallel_frame_smooth g hq F y _ hi f).contDiffAt hK).congr_of_eventuallyEq
    filter_upwards [I.isOpen.mem_nhds ht] with s hs
    simp only [c, B, coefficientsAlong, hYe s hs]
  let Z := fun s => R.val (c s) (X s) (T s) (T s)
  let u := coefficientsAlong f c X
  let v := coefficientsAlong f c T
  have hu : ContDiffAt ℝ ∞ u t := hframe X (F.parallel x)
  have hv : ContDiffAt ℝ ∞ v t := hframe T (fun s hs => (hq s hs).2)
  let A (j k l : Fin n) (p : M) : Euclidean n :=
    ((B.trivialization i) ⟨p, R.val p
      ((B.trivialization i).symm p (Pi.single j 1))
      ((B.trivialization i).symm p (Pi.single k 1))
      ((B.trivialization i).symm p (Pi.single l 1))⟩).2
  have hA (j k l : Fin n) : ContDiffAt ℝ ∞ (fun s => A j k l (c s)) t := by
    obtain ⟨U, hU, hdt, z, hz, he⟩ :=
      (CurvatureAlgebra.tensor_coordinates_smooth R i j k l (c t) hp).2 d hd hpd
    exact ((hz.contDiffAt (hU.mem_nhds hdt)).comp t
      (position_coordinates_smooth I q hq ht d hd hpd)).congr_of_eventuallyEq
      (he.comp_tendsto hc).symm
  have hZ : ContDiffAt ℝ ∞ (coefficientsAlong f c Z) t := by
    have hsum : ContDiffAt ℝ ∞
        (fun s => ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (u s j * (v s k * v s l)) • A j k l (c s)) t := by
      apply ContDiffAt.sum
      intro j _
      apply ContDiffAt.sum
      intro k _
      apply ContDiffAt.sum
      intro l _
      have hU := (ContinuousLinearMap.proj j : Euclidean n →L[ℝ] ℝ).contDiff.contDiffAt.comp t hu
      have hV (r : Fin n) :=
        (ContinuousLinearMap.proj r : Euclidean n →L[ℝ] ℝ).contDiff.contDiffAt.comp t hv
      exact (hU.mul ((hV k).mul (hV l))).smul (hA j k l)
    apply hsum.congr_of_eventuallyEq
    filter_upwards [hc.eventually (hi.mem_nhds hp)] with s hs
    let D := B.fiberCoordinates i (c s) hs
    have hcoef (Y : (s : ℝ) → TangentSpace S (c s)) :
        coefficientsAlong f c Y s = D (Y s) :=
      (CurveCovariantDerivative.coefficientsAlong_of_mem f c Y s hs).trans
        (GeodesicIVP.trivializationFrame_equivFun i ⟨c s, hs⟩ (Y s))
    have hAc (j k l : Fin n) :
        A j k l (c s) = D (R.val (c s) (D.symm (Pi.single j 1)) (D.symm (Pi.single k 1))
          (D.symm (Pi.single l 1))) := by
      simp only [A, D, SmoothVectorBundle.fiberCoordinates_apply,
        SmoothVectorBundle.fiberCoordinates_symm_apply]
    change coefficientsAlong f c Z s = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (coefficientsAlong f c X s j * (coefficientsAlong f c T s k *
        coefficientsAlong f c T s l)) • A j k l (c s)
    simp_rw [hcoef, hAc]
    simpa only [map_sum, map_smul] using congrArg D
      (JacobiIVP.trilinear_coordinates D (R.val (c s)) (X s) (T s) (T s))
  let Q := fun s => JacobiIVP.frameCoordinateOperator f F.atTime s
  have hQ := smooth_frame_operator g hq F f ht hp
  have hQu := JacobiIVP.frameCoordinateOperator_isUnit f F.atTime hp
  have hInv : ContDiffAt ℝ ∞ Ring.inverse (Q t) := by
    simpa only [IsUnit.unit_spec] using (contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) hQu.unit)
  exact (((hInv.comp t hQ).clm_apply hZ).congr_of_eventuallyEq
    (JacobiIVP.inverse_coordinates_eventuallyEq f F.atTime Z hp hc)).contDiffWithinAt

private theorem smooth_radial_operator (g : RiemannianMetric S)
    {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
    (hq : IsGeodesicOn S C I.carrier q) (F : Frame g C I q) (R : CurvatureTensor S) :
    ContDiffOn ℝ ∞ (JacobiIVP.radialCoordinateOperator R q F.atTime) I.carrier := by
  unfold JacobiIVP.radialCoordinateOperator JacobiIVP.columnOperator
  apply ContDiffOn.sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ (Euclidean n) (Euclidean n)
    (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn (smooth_radial_columns g hq F R _)

theorem parallelReduction : ParallelReductionStatement.{u} := by
  intro n M _ S g C hC R hR I q hq a b hab hsub
  dsimp only
  have ha := hsub (left_mem_Icc.mpr hab.le)
  obtain ⟨F, hF⟩ := exists_adaptedFrame g hC I q hq ha
  refine ⟨F, parallel_frame_smooth g hq F, ?_,
    fun t ht => radial_symmetric g hC R hR F ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (ContinuousLinearMap.proj i : Euclidean n →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (smooth_radial_columns g hq F R (Pi.single j 1))
  · intro m V J hJ
    exact field_regular_iff g hq hab hsub F m V hJ
  · intro V J hJ t ht hD w
    exact closed_derivative_iff g hq hab hsub F hC V hJ ht hD w
  · intro V W m hm hV hW
    exact index_integral_coordinates g hq hab hsub F hC R V W hm hV hW
  · exact jacobi_jet_iff g hq hab hsub F hC R
  · simpa only [← radial_eq_operator R q F.atTime] using
      smooth_coordinate_solutions I (JacobiIVP.radialCoordinateOperator R q F.atTime)
        (smooth_radial_operator g hq F R) ha
  · intro hunit
    obtain ⟨i, hi⟩ := hF hunit
    exact ⟨i, hi, fun t ht x => radial_normal g hC R hR F ht i (hi t ht) x⟩

end Geo0702.Index.ParallelReduction
