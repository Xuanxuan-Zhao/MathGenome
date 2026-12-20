import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.RadialJacobi
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Normal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.CurveConnectionData P202.CurvatureData
  P202.GeodesicData P202.ExponentialJacobiData
open P202.Geometry.JacobiIVP
open Specs.Geo0702.Holonomy.RadialJacobi

universe u v

section Coordinates

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem parallelEquiv_velocity (C : Connection (tangentBundle S))
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) (hI : 0 ∈ I.carrier)
    (t : ℝ) (ht : t ∈ I.carrier) :
    let P := intervalParallelEquiv C I q hq 0 hI
    P t ((P 0).symm (q 0).2) = (q t).2 := by
  dsimp only
  let P := intervalParallelEquiv C I q hq 0 hI
  let x := (P 0).symm (q 0).2
  have hstart : tangentCoordinates (q 0).1 x = (q 0).2 := by
    calc
      tangentCoordinates (q 0).1 x = P 0 x := by
        rw [intervalParallelEquiv_apply C I q hq 0 hI 0 hI, globalParallelField_initial]
      _ = (q 0).2 := (P 0).apply_symm_apply _
  rw [intervalParallelEquiv_apply C I q hq 0 hI t ht, hstart]
  exact (globalParallelField_unique C I q hq 0 hI _ (fun s => (q s).2) rfl
    (fun s hs => (hq s hs).2) t ht).symm

private theorem derivative_in_parallelCoordinates (C : Connection (tangentBundle S))
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) (hI : 0 ∈ I.carrier)
    {J : (t : ℝ) → TangentSpace S (q t).1}
    {t : ℝ} (ht : t ∈ I.carrier) {W : TangentSpace S (q t).1}
    (hd : HasCovariantDerivativeAt C (fun s => (q s).1) J t W) :
    let P := intervalParallelEquiv C I q hq 0 hI
    HasDerivAt (fun s => (P s).symm (J s)) ((P t).symm W) t := by
  dsimp only
  let P := intervalParallelEquiv C I q hq 0 hI
  apply (derivative_parallel_equiv C P (hq t ht).1
    (fun i => intervalParallelEquiv_parallel C I q hq 0 hI (Pi.single i 1) t ht)
    (fun s => (P s).symm (J s)) ((P t).symm W)).2
  simpa only [LinearEquiv.apply_symm_apply] using hd

private theorem phase_cast_velocity (x y : Phase S) (h : x = y) :
    castTangent S (congrArg Sigma.fst h) x.2 = y.2 := by
  subst y
  rfl

end Coordinates

private theorem jacobi_eq_of_curvature_intertwining
    {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T))
    (R : CurvatureTensor S) (U : CurvatureTensor T)
    (I K : D13Unified.OpenTimeInterval) (q : ℝ → Phase S) (r : ℝ → Phase T)
    (hq : IsGeodesicOn S C I.carrier q) (hr : IsGeodesicOn T D K.carrier r)
    (hI : Icc (0 : ℝ) 1 ⊆ I.carrier) (hK : Icc (0 : ℝ) 1 ⊆ K.carrier)
    (A : TangentSpace S (q 0).1 ≃ₗ[ℝ] TangentSpace T (r 0).1)
    (hvel : A (q 0).2 = (r 0).2)
    (J : (t : ℝ) → TangentSpace S (q t).1) (H : (t : ℝ) → TangentSpace T (r t).1)
    (hJ : IsJacobiField C R I.carrier q J) (hH : IsJacobiField D U K.carrier r H)
    (hJ0 : J 0 = 0) (hH0 : H 0 = 0) (w : TangentSpace S (q 0).1)
    (hw : HasCovariantDerivativeAt C (fun t => (q t).1) J 0 w)
    (hw' : HasCovariantDerivativeAt D (fun t => (r t).1) H 0 (A w)) :
    let h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    let L := transportedMap C D I K q r hq hr (hI h0) (hK h0) A
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y z : TangentSpace S (q t).1,
      L t (R.val (q t).1 x y z) = U.val (r t).1 (L t x) (L t y) (L t z)) →
    ∀ t ∈ Icc (0 : ℝ) 1, H t = L t (J t) := by
  intro h0 L hcurv
  let P := intervalParallelEquiv C I q hq 0 (hI h0)
  let Q := intervalParallelEquiv D K r hr 0 (hK h0)
  let B : Euclidean n →L[ℝ] Euclidean m :=
    (((P 0).trans A).trans (Q 0).symm).toLinearMap.toContinuousLinearMap
  have hB (t : ℝ) (x : TangentSpace S (q t).1) :
      Q t (B ((P t).symm x)) = L t x := rfl
  have hLvel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : L t (q t).2 = (r t).2 := by
    have hp := parallelEquiv_velocity C I q hq (hI h0) t (hI ht)
    have hs := parallelEquiv_velocity D K r hr (hK h0) t (hK ht)
    change P t ((P 0).symm (q 0).2) = (q t).2 at hp
    change Q t ((Q 0).symm (r 0).2) = (r t).2 at hs
    rw [← hB, ← hp, LinearEquiv.symm_apply_apply]
    change Q t ((Q 0).symm (A (P 0 ((P 0).symm (q 0).2)))) = _
    rw [LinearEquiv.apply_symm_apply, hvel, hs]
  obtain ⟨V, hV⟩ := hJ
  obtain ⟨W, hW⟩ := hH
  have hv0 : V 0 = w := P202.Geometry.CurveCovariantDerivative.covariantDerivative_unique
    C (mem_univ 0) uniqueDiffWithinAt_univ (hV 0 (hI h0)).1 hw
  have hw0 : W 0 = A w := P202.Geometry.CurveCovariantDerivative.covariantDerivative_unique
    D (mem_univ 0) uniqueDiffWithinAt_univ (hW 0 (hK h0)).1 hw'
  let j : ℝ → Euclidean m := fun t => B ((P t).symm (J t))
  let d : ℝ → Euclidean m := fun t => B ((P t).symm (V t))
  let k : ℝ → Euclidean m := fun t => (Q t).symm (H t)
  let e : ℝ → Euclidean m := fun t => (Q t).symm (W t)
  let E := radialCoordinateOperator U r Q
  have hE : ContinuousOn E (Icc (0 : ℝ) 1) :=
    (radialCoordinateOperator_continuousOn D U K.carrier r hr Q
      (fun t ht i => intervalParallelEquiv_parallel D K r hr 0 (hK h0)
        (Pi.single i 1) t ht)).mono hK
  have hdj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt j (d t) t :=
    B.hasFDerivAt.comp_hasDerivAt t
      (derivative_in_parallelCoordinates C I q hq (hI h0) (hI ht) (hV t (hI ht)).1)
  have hdd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt d (-(E t (j t))) t := by
    have hd := B.hasFDerivAt.comp_hasDerivAt t
      (derivative_in_parallelCoordinates C I q hq (hI h0) (hI ht) (hV t (hI ht)).2)
    have hcoeff : B ((P t).symm (R.val (q t).1 (J t) (q t).2 (q t).2)) = E t (j t) := by
      apply (Q t).injective
      rw [hB, radialCoordinateOperator_apply]
      rw [hcurv t ht, hLvel t ht]
      rfl
    change HasDerivAt d
      (B ((P t).symm (-(R.val (q t).1 (J t) (q t).2 (q t).2)))) t at hd
    rwa [map_neg (P t).symm, B.map_neg, hcoeff] at hd
  have hdk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt k (e t) t :=
    derivative_in_parallelCoordinates D K r hr (hK h0) (hK ht) (hW t (hK ht)).1
  have hde (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt e (-(E t (k t))) t := by
    have hd := derivative_in_parallelCoordinates D K r hr (hK h0) (hK ht) (hW t (hK ht)).2
    change HasDerivAt e ((Q t).symm (-(U.val (r t).1 (H t) (r t).2 (r t).2))) t at hd
    rw [map_neg (Q t).symm] at hd
    simpa only [k, E, radialCoordinateOperator_coordinates] using hd
  have hjk : j 0 = k 0 := by simp only [j, k, hJ0, hH0, map_zero]
  have hde0 : d 0 = e 0 := by
    dsimp only [d, e]
    rw [hv0, hw0]
    change (Q 0).symm (A (P 0 ((P 0).symm w))) = _
    rw [LinearEquiv.apply_symm_apply]
  obtain ⟨Y, _, _, _, _, hu⟩ :=
    P202.Geometry.ParallelTransport.linear_ode_on_compact zero_le_one
      (fun t => secondOrderOperator (E t))
      (secondOrderOperator_continuousOn _ E hE) h0 (k 0, e 0)
  have hjY := hu (fun t => (j t, d t))
    (fun t ht => ((hdj t ht).continuousAt.prodMk (hdd t ht).continuousAt).continuousWithinAt)
    (Prod.ext hjk hde0) (fun t ht => ((hdj t ht).prodMk (hdd t ht)).hasDerivWithinAt)
  have hkY := hu (fun t => (k t, e t))
    (fun t ht => ((hdk t ht).continuousAt.prodMk (hde t ht).continuousAt).continuousWithinAt)
    rfl (fun t ht => ((hdk t ht).prodMk (hde t ht)).hasDerivWithinAt)
  intro t ht
  have heq := congrArg Prod.fst ((hkY ht).trans (hjY ht).symm)
  calc
    H t = Q t (k t) := ((Q t).apply_symm_apply _).symm
    _ = Q t (j t) := congrArg (Q t) heq
    _ = L t (J t) := hB _ _

private theorem radial_formula_time_one {d : ℕ} {X : Type u} [TopologicalSpace X]
    {V : SmoothManifold d .euclidean X} (x : X)
    (E : SmoothManifolds.MaximalFlowData.CurveFamily (Phase V))
    {b : TangentSpace V x} (s : TangentSpace V x)
    (Z : TangentSpace V (E.curve ⟨x, b⟩ 1).1)
    (hZ : HEq Z (fiberDifferential V E x ((1 : ℝ) • b) ((1 : ℝ) • s))) :
    Z = fiberDifferential V E x b s := by
  have changeBase {b₁ b₂ : TangentSpace V x} (hb : b₁ = b₂) :
      HEq (fiberDifferential V E x b₁ s) (fiberDifferential V E x b₂ s) := by
    subst b₂
    rfl
  rw [one_smul ℝ s] at hZ
  exact eq_of_heq (hZ.trans (changeBase (one_smul ℝ b)))

theorem radialJacobi_intertwining : RadialJacobiIntertwining.{u,v} := by
  intro n m M N _ _ S T g h R U hR hU p z A _ C D F G hF hG a ha hb
    q r I K e f L hcurv w
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hI : Icc (0 : ℝ) 1 ⊆ I.carrier := I.ordConnected.out (hF ⟨p, a⟩).1 ha
  have hK : Icc (0 : ℝ) 1 ⊆ K.carrier := K.ordConnected.out (hG ⟨z, A a⟩).1 hb
  have hqa : e a = (q 0).2 := phase_cast_velocity _ _ (hF ⟨p, a⟩).2.1.symm
  have hrb : f (A a) = (r 0).2 := phase_cast_velocity _ _ (hG ⟨z, A a⟩).2.1.symm
  let B := (e.symm.trans A).trans f
  have hv : B (q 0).2 = (r 0).2 := by
    rw [← hqa]
    simpa only [B, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using hrb
  obtain ⟨J, hJ, hJ0, hJd, hJexp, _⟩ :=
    radial_jacobiField S g C (leviCivitaConnection_spec g) R hR F hF p a w
  obtain ⟨H, hH, hH0, hHd, hHexp, _⟩ :=
    radial_jacobiField T h D (leviCivitaConnection_spec h) U hU G hG z (A a) (A w)
  have hHd' : HasCovariantDerivativeAt D (fun t => (r t).1) H 0 (B (e w)) := by
    simpa only [B, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using hHd
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, H t = L t (J t) :=
    jacobi_eq_of_curvature_intertwining C D R U I K q r
      (hF ⟨p, a⟩).2.2.1 (hG ⟨z, A a⟩).2.2.1 hI hK B hv
      J H hJ hH hJ0 hH0 (e w) hJd hHd' hcurv
  have hJE := radial_formula_time_one (V := S) p F (b := a) w (J 1) (hJexp 1 (hI h1))
  have hHE := radial_formula_time_one (V := T) z G (b := A a) (A w) (H 1) (hHexp 1 (hK h1))
  refine ⟨J, H, hJ, hH, hJ0, hH0, hJd, hHd, heq, ?_⟩
  change fiberDifferential T G z (A a) (A w) = L 1 (fiberDifferential S F p a w)
  exact hHE.symm.trans ((heq 1 h1).trans (congrArg (L 1) hJE))

end Geo0702
