import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LocalLift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CompletedLift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
import Batteries.Tactic.OpenPrivate

open Set Filter MvPolynomial IsLocalRing JointGeometry.Nash
open Specs.GEO13_ChartTaylor Specs.GEO13_CompletedLift
open scoped Topology

namespace JointGeometry.LocalLift

open JointGeometry.RealAffine
open Specs.JointGeometry.AffineCotangent
open private normalization_clear_denominators normalizationMap_injective
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Normalization
open private polynomialDerivative polynomialMap_hasFDerivAt polynomialMap_analytic
  polynomialDerivative_surjective eq_zero_near_of_local_generators
  evalDerivative evalDerivative_apply evalDerivative_add evalDerivative_smul
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
open private gradient grad_C grad_X grad_mul from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCotangent
open private extendToCompletion constantCoeff_zero_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CompletedLift
open private taylor_exists eval_analytic taylor_const taylor_add taylor_mul taylor_unique
  taylor_constantCoeff taylor_coordinate taylor_zero_iff
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartTaylor

noncomputable section

/-- The real evaluations of the normalization separate its elements. -/
private theorem normalization_real_separates {n : ℕ} {W : Set (Point n)}
    [IsDomain (coordRing W)] (b : normalization (coordRing W))
    (hb : ∀ φ : realPoints (normalization (coordRing W)), φ b = 0) : b = 0 := by
  let A := coordRing W
  let : Algebra.FiniteType ℝ A := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ ℝ (vanishingIdeal W)) (Ideal.Quotient.mkₐ_surjective ℝ _)
  let : Module.Finite A (normalization A) := normalization_finite A
  obtain ⟨a, ha, hclear⟩ := normalization_clear_denominators A
  obtain ⟨u, hu⟩ := hclear b
  obtain ⟨s, hs, _, hpoints⟩ := normalization_principalOpen A
  have hzero (z : W) : evalPoint z (s * u) = 0 := by
    by_cases hz : evalPoint z s = 0
    · simp [hz]
    · obtain ⟨φ, hφ, _⟩ := hpoints (evalPoint z) hz
      have he := congrArg φ hu
      have hφ' (v : A) : φ (normalizationMap A v) = evalPoint z v :=
        DFunLike.congr_fun hφ v
      rw [map_mul, hb, mul_zero, hφ'] at he
      simp [he]
  have hsu : s * u = 0 := by
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (s * u)
    rw [← hP, Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal]
    intro z hz
    have h := hzero ⟨z, hz⟩
    rw [← hP] at h
    exact h
  have hu0 := (mul_eq_zero.mp hsu).resolve_left hs
  rw [hu0, map_zero] at hu
  exact (mul_eq_zero.mp hu.symm).resolve_left
    (fun h => ha (normalizationMap_injective A (h.trans (map_zero _).symm)))

private theorem presentation_ideal {n m : ℕ} {W : Set (Point n)}
    [IsDomain (coordRing W)] (π : Poly m →ₐ[ℝ] normalization (coordRing W))
    (hπ : Function.Surjective π) :
    vanishingIdeal (zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))) =
      RingHom.ker π.toRingHom := by
  obtain ⟨e, he⟩ := normalization_presentation_points (coordRing W) π hπ
  apply le_antisymm
  · intro P hP
    apply normalization_real_separates
    intro φ
    change φ (π P) = 0
    rw [← he φ P]
    exact mem_vanishingIdeal.mp hP _ (e φ).property
  · intro P hP
    exact mem_vanishingIdeal.mpr fun z hz => hz P hP

private theorem coeff_one_mul {d : ℕ} (i : Fin d) (a b : Series d) :
    MvPowerSeries.coeff (Finsupp.single i 1) (a * b) =
      MvPowerSeries.constantCoeff a * MvPowerSeries.coeff (Finsupp.single i 1) b +
      MvPowerSeries.coeff (Finsupp.single i 1) a * MvPowerSeries.constantCoeff b := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The first jet of a formal solution is a tangent vector to its polynomial equations. -/
private theorem firstJet {m d : ℕ} (S : Poly m →ₐ[ℝ] Series d) (x : Point m)
    (hx : ∀ P, MvPowerSeries.constantCoeff (S P) = eval x P)
    (i : Fin d) (P : Poly m) :
    MvPowerSeries.coeff (Finsupp.single i 1) (S P) =
      evalDerivative (gradient x P)
        (fun j => MvPowerSeries.coeff (Finsupp.single i 1) (S (MvPolynomial.X j))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [grad_C, show S (MvPolynomial.C a) = algebraMap ℝ (Series d) a from S.commutes a,
      ← MvPowerSeries.c_eq_algebraMap]
    simp [evalDerivative_apply, MvPowerSeries.coeff_C]
  | add P Q hP hQ =>
    rw [map_add, map_add, map_add (gradient x), evalDerivative_add, add_apply, hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, coeff_one_mul, hx, hx, hP, grad_mul, grad_X,
      evalDerivative_add, evalDerivative_smul, evalDerivative_smul,
      add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, evalDerivative_apply]
    simp [Pi.single_apply, Finset.sum_ite_eq', mul_comm]

private theorem parameterChart {m d : ℕ} {X : Set (Point m)} (x : X)
    (hX : isAlgebraic X) (hreg : isNonsingularAt x)
    (hd : localDimension (evalPoint x) = (d : WithBot ℕ∞))
    (Q : Fin d → Poly m) (S : Poly m →ₐ[ℝ] Series d)
    (hS : ∀ P, MvPowerSeries.constantCoeff (S P) = eval x.val P)
    (hrel : ∀ P ∈ vanishingIdeal X, S P = 0) (hQ : ∀ i, S (Q i) = MvPowerSeries.X i) :
    let q := (coordinates m).symm x.val
    let Y := coordinates m ⁻¹' X
    ∃ (U : Set (Euclidean m)) (V : Set (Euclidean d)) (g : Euclidean d → Euclidean m),
      IsOpen U ∧ q ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℝ g V ∧ g 0 = q ∧
      MapsTo (polynomialMap Q) (Y ∩ U) V ∧ MapsTo g V (Y ∩ U) ∧
      LeftInvOn g (polynomialMap Q) (Y ∩ U) ∧ RightInvOn g (polynomialMap Q) V := by
  classical
  dsimp only
  let k := jacobianRank (vanishingIdeal X) x.val
  let q := (coordinates m).symm x.val
  let Y := coordinates m ⁻¹' X
  have hkm : k + d = m := by
    have h := hreg
    change (k : WithBot ℕ∞) + localDimension (evalPoint x) = _ at h
    rw [hd, ← Nat.cast_add] at h
    exact_mod_cast h
  obtain ⟨R, hgen, hli⟩ := JointGeometry.AffineCotangent.independentLocalEquations (vanishingIdeal X) x.val
    (subset_zariskiClosure x.property) ((JointGeometry.AffineCotangent.regularRealLocusCriterion x).mpr hreg)
  let P : Fin k → Poly m := fun i => (R i).val
  obtain ⟨U₀, hU₀, hq₀, hzero⟩ := eq_zero_near_of_local_generators hX x R hgen
  let F : Euclidean m → Euclidean d × Euclidean k := fun y =>
    (polynomialMap Q y, polynomialMap P y)
  let DQ := polynomialDerivative Q q
  let DP := polynomialDerivative P q
  let D := DQ.prod DP
  have hp : Function.Surjective DP :=
    polynomialDerivative_surjective P q (by
      rw [show coordinates m q = x.val from (coordinates m).apply_symm_apply _]
      exact hli)
  let v (i : Fin d) : Euclidean m := (coordinates m).symm
    (fun j => MvPowerSeries.coeff (Finsupp.single i 1) (S (MvPolynomial.X j)))
  have hcoord (L : Fin d → Poly m) (i j : Fin d) :
      coordinates d (polynomialDerivative L q (v i)) j =
        MvPowerSeries.coeff (Finsupp.single i 1) (S (L j)) := by
    simp only [polynomialDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, v, q,
      ContinuousLinearMap.pi_apply]
    exact (firstJet S x.val hS i (L j)).symm
  have hqv (i : Fin d) : DQ (v i) = (coordinates d).symm (Pi.single i 1) := by
    apply (coordinates d).injective
    ext j
    rw [ContinuousLinearEquiv.apply_symm_apply, hcoord Q, hQ, MvPowerSeries.coeff_index_single_X]
    simp [Pi.single_apply, eq_comm]
  have hpv (i : Fin d) : DP (v i) = 0 := by
    apply (coordinates k).injective
    ext j
    simp only [map_zero, Pi.zero_apply, DP, polynomialDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, v, q,
      ContinuousLinearMap.pi_apply]
    rw [← firstJet S x.val hS i, hrel _ (R j).property, map_zero]
  have hright (a : Euclidean d) :
      ∃ w : Euclidean m, DQ w = a ∧ DP w = 0 := by
    refine ⟨∑ i, coordinates d a i • v i, ?_, ?_⟩
    · rw [map_sum]
      apply (coordinates d).injective
      ext j
      simp [hqv, Pi.single_apply]
    · simp [hpv]
  have hD : Function.Surjective D := by
    rintro ⟨a,b⟩
    obtain ⟨u, hu⟩ := hp b
    obtain ⟨w, hw₁, hw₂⟩ := hright (a - DQ u)
    exact ⟨u + w, Prod.ext (by simp [D, hw₁]) (by simp [D, hu, hw₂])⟩
  have hdim : Module.finrank ℝ (Euclidean m) = Module.finrank ℝ (Euclidean d × Euclidean k) := by
    simp [Module.finrank_prod, ← hkm, Nat.add_comm]
  let E := (LinearEquiv.ofBijective D.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hD, hD⟩).toContinuousLinearEquiv
  have hE : HasFDerivAt F (E : Euclidean m →L[ℝ] Euclidean d × Euclidean k) q :=
    (polynomialMap_hasFDerivAt Q q).prodMk (polynomialMap_hasFDerivAt P q)
  have hF : AnalyticOnNhd ℝ F U₀ := fun y _ =>
    (polynomialMap_analytic Q y).prod (polynomialMap_analytic P y)
  let slice : Euclidean d → Euclidean d × Euclidean k := fun a => (a, 0)
  have hs : F q = slice 0 := by
    apply Prod.ext
    · apply (coordinates d).injective
      ext i
      simpa [F, q, polynomialMap, slice] using (hS (Q i)).symm.trans (by rw [hQ, MvPowerSeries.constantCoeff_X])
    · exact (hzero _ hq₀).mp (by simp)
  obtain ⟨e, he, hsrc, htgt, hsub, _, hinv⟩ := JointGeometry.analyticInverse hU₀ hq₀ hF hE
  let V := slice ⁻¹' e.target
  let U := e.source
  let g := e.symm ∘ slice
  have hV : IsOpen V := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have h0 : (0 : Euclidean d) ∈ V := by simpa only [V, mem_preimage, ← hs] using htgt
  have g_mem {a : Euclidean d} (ha : a ∈ V) : g a ∈ U := e.map_target ha
  have eg {a : Euclidean d} (ha : a ∈ V) : F (g a) = slice a := by
    rw [← he]
    exact e.right_inv ha
  refine ⟨U, V, g, e.open_source, hsrc, hV, h0, fun a ha =>
    (hinv _ ha).comp (analyticAt_id.prod analyticAt_const), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [g]
    rw [← hs, ← he]
    exact e.left_inv hsrc
  · intro y hy
    have hm := e.map_source hy.2
    rw [he, show F y = slice (polynomialMap Q y) from
      Prod.ext rfl ((hzero y (hsub hy.2)).mp hy.1)] at hm
    exact hm
  · intro a ha
    exact ⟨(hzero _ (hsub (g_mem ha))).mpr (congrArg Prod.snd (eg ha)), g_mem ha⟩
  · intro y hy
    change e.symm (slice (polynomialMap Q y)) = y
    rw [← show F y = slice (polynomialMap Q y) from
      Prod.ext rfl ((hzero y (hsub hy.2)).mp hy.1), ← he]
    exact e.left_inv hy.2
  · intro a ha
    exact congrArg Prod.fst (eg ha)

open Specs.JointGeometry.Completion
open CommutativeAlgebraNotes

private theorem seriesEndomorphism_eq_id {d : ℕ} (F : Series d →ₐ[ℝ] Series d)
    (hF : ∀ i, F (MvPowerSeries.X i) = MvPowerSeries.X i)
    (hlocal : maximalIdeal (Series d) ≤ (maximalIdeal (Series d)).comap F) :
    ∀ s, F s = s := by
  let ι := MvPolynomial.coeToMvPowerSeries.algHom (σ := Fin d) (R := ℝ) ℝ
  have hpol : F.comp ι = ι := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa [ι] using hF i
  intro s
  ext a
  let J := maximalIdeal (Series d)
  let k := a.degree + 1
  let p : Series d := ι (MvPowerSeries.truncTotal k s)
  have hsp : s - p ∈ J ^ k := by
    apply (CompleteRegularPowerSeries.maximalIdealPower ℝ d k _).mpr
    intro b
    by_cases hb : b.degree < k
    · simp [p, ι, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hb]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hb), pow_zero]
      rw [Ideal.one_eq_top]
      exact Submodule.mem_top
  have hp : F p = p := DFunLike.congr_fun hpol _
  have hm : F (s - p) ∈ J ^ k := by
    have h := Ideal.mem_map_of_mem F.toRingHom hsp
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hlocal) k h
  have hz : F s - s ∈ J ^ k := by
    rw [map_sub, hp] at hm
    convert Ideal.sub_mem _ hm hsp using 1
    abel
  have hc := (CompleteRegularPowerSeries.maximalIdealPower ℝ d k _).mp hz a
  apply sub_eq_zero.mp
  simpa [k, maximalIdeal_eq_bot] using hc

/-- The completed chart is unique among substitutions centered at its real point
and taking the selected parameters to the formal variables. -/
private theorem substitution_unique {A : Type} [CommRing A] [Algebra ℝ A] [IsDomain A]
    {d : ℕ} {p : realPoints A} {T : A →ₐ[ℝ] Series d} {t : Fin d → A}
    (l : Lift p T t) (hvars : ∀ i, T (t i) = MvPowerSeries.X i)
    (U : normalization A →ₐ[ℝ] Series d)
    (hc : ∀ b, MvPowerSeries.constantCoeff (U b) = l.point b)
    (hU : ∀ i, U (normalizationMap A (t i)) = MvPowerSeries.X i) :
    U = l.substitution := by
  let B := normalization A
  let L := localRingAt l.point
  let C := completedLocalRingAt l.point
  let J := maximalIdeal (Series d)
  let : IsAdicComplete J (Series d) := (CompleteRegularPowerSeries.overField ℝ d).2.2.1
  have hunits (s : (pointIdeal l.point).primeCompl) : IsUnit (U s) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, hc]
    exact s.property
  let u : L →ₐ[ℝ] Series d := IsLocalization.liftAlgHom hunits
  have hu (b : B) : u (algebraMap B L b) = U b := IsLocalization.lift_eq hunits b
  have hloc : maximalIdeal L ≤ J.comap u := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro b hb
    change u (algebraMap B L b) ∈ maximalIdeal (Series d)
    rw [hu, constantCoeff_zero_iff, hc]
    exact hb
  obtain ⟨G, hG⟩ := extendToCompletion (maximalIdeal L) J u hloc
  let F := G.comp l.completion.symm.toAlgHom
  have hF (b : B) : F (l.substitution b) = U b := by
    rw [← l.completion_extends b]
    change G (l.completion.symm (l.completion _)) = _
    rw [AlgEquiv.symm_apply_apply, hG, hu]
  have hvar (i : Fin d) : l.substitution (normalizationMap A (t i)) = MvPowerSeries.X i :=
    (DFunLike.congr_fun l.substitution_extends (t i)).trans (hvars i)
  have hFX (i : Fin d) : F (MvPowerSeries.X i) = MvPowerSeries.X i := by
    exact congrArg F (hvar i).symm |>.trans ((hF _).trans (hU i))
  have hlocal : J ≤ J.comap F := by
    have hs := (CompleteRegularPowerSeries.overField ℝ d).2.2.2.1
    refine hs.le.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    change F (MvPowerSeries.X i) ∈ maximalIdeal (Series d)
    rw [hFX, constantCoeff_zero_iff, MvPowerSeries.constantCoeff_X]
  ext1 b
  exact (hF b).symm.trans (seriesEndomorphism_eq_id F hFX hlocal _)

private theorem polynomialTaylor {m d : ℕ} {g : Euclidean d → Euclidean m}
    (hg : AnalyticAt ℝ g 0) :
    ∃ S : Poly m →ₐ[ℝ] Series d,
      ∀ P, IsTaylorSeries (fun x => eval (coordinates m (g x)) P) (S P) := by
  let f (P : Poly m) (x : Euclidean d) := eval (coordinates m (g x)) P
  choose s hs using fun i : Fin m => taylor_exists (eval_analytic hg (MvPolynomial.X i))
  let S := MvPolynomial.aeval (R := ℝ) s
  refine ⟨S, fun P => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C r => simpa [f, S, MvPowerSeries.algebraMap_apply] using (taylor_const (d := d) r)
  | add P Q hp hq => simpa only [f, map_add, Pi.add_def] using taylor_add hp hq
  | mul_X P i hp =>
    have hi : IsTaylorSeries (f (MvPolynomial.X i)) (S (MvPolynomial.X i)) := by
      simpa [S, f] using hs i
    simpa only [f, map_mul, Pi.mul_def] using taylor_mul hp hi

private theorem eventuallyEq_of_taylor {d : ℕ} {f g : Euclidean d → ℝ} {s : Series d}
    (hf : IsTaylorSeries f s) (hg : IsTaylorSeries g s) : f =ᶠ[𝓝 0] g := by
  obtain ⟨pf, hpf, hsf⟩ := hf
  obtain ⟨pg, hpg, hsg⟩ := hg
  have hz : IsTaylorSeries (f - g) 0 := by
    refine ⟨pf - pg, hpf.sub hpg, fun k v => ?_⟩
    change _ = pf k (fun _ => v) - pg k (fun _ => v)
    rw [← hsf, ← hsg, sub_self]
    simp [homogeneousPart]
  filter_upwards [(taylor_zero_iff hz).mp rfl] with x hx
  exact sub_eq_zero.mp hx

set_option maxHeartbeats 500000 in
theorem localLift : Specs.GEO13_LocalLift.LocalLift := by
  classical
  intro n d M hM hconn p c
  dsimp only
  let W := zariskiClosure (coordinates n '' M)
  let A := coordRing W
  let mk : Poly n →+* A := Ideal.Quotient.mk (vanishingIdeal W)
  let t (i : Fin d) := mk (MvPolynomial.X (c.indices i) -
    MvPolynomial.C (coordinates n p.val (c.indices i)))
  obtain ⟨hA, T, hT, hTaylor, ht, ⟨l⟩⟩ := JointGeometry.CompletedLift.completedLift hM hconn p c
  let : IsDomain A := hA
  refine ⟨hA, T, hT, hTaylor, ht, l, ?_⟩
  intro m π hπ
  let B := normalization A
  let I := RingHom.ker π.toRingHom
  let X := zeroLocus (I : Set (Poly m))
  let Y := coordinates m ⁻¹' X
  have hI : vanishingIdeal X = I := presentation_ideal π hπ
  have hX : isAlgebraic X := ⟨_, rfl⟩
  let e : coordRing X ≃ₐ[ℝ] B :=
    (Ideal.quotientEquivAlgOfEq ℝ hI).trans (Ideal.quotientKerAlgEquivOfSurjective hπ)
  have he (P : Poly m) : e (Ideal.Quotient.mk (vanishingIdeal X) P) = π P := by
    change (Ideal.quotientKerAlgEquivOfSurjective hπ)
      (Ideal.quotientEquivAlgOfEq ℝ hI (Ideal.Quotient.mk (vanishingIdeal X) P)) = π P
    rw [Ideal.quotientEquivAlgOfEq_mk]
    exact Ideal.quotientKerAlgEquivOfSurjective_mk hπ P
  let : IsDomain (coordRing X) := e.toRingEquiv.isDomain_iff.mpr inferInstance
  let : Algebra.FiniteType ℝ (coordRing X) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ ℝ (vanishingIdeal X)) (Ideal.Quotient.mkₐ_surjective ℝ _)
  let x₀ : Point m := fun j => l.point (π (MvPolynomial.X j))
  have h₀ (P : Poly m) : eval x₀ P = l.point (π P) :=
    DFunLike.congr_fun (MvPolynomial.aeval_unique (l.point.comp π)).symm P
  let x : X := ⟨x₀, fun P hP => by rw [h₀, show π P = 0 from hP, map_zero]⟩
  let q := (coordinates m).symm x₀
  have hxe : evalPoint x = l.point.comp e.toAlgHom := by
    ext1 a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    change eval x₀ P = l.point (e (Ideal.Quotient.mk (vanishingIdeal X) P))
    rw [he, h₀]
  let ψ := evalPoint x
  have hker : pointIdeal ψ = (pointIdeal l.point).comap e := by
    ext a
    change ψ a = 0 ↔ l.point (e a) = 0
    rw [show ψ = _ from hxe]
    rfl
  let E := Localization.localAlgEquiv (pointIdeal ψ) (pointIdeal l.point) e hker
  let : IsRegularLocalRing (localRingAt l.point) := l.regular
  have hreg := IsRegularLocalRing.of_ringEquiv E.symm.toRingEquiv
  have hxreg : isNonsingularAt x := (JointGeometry.AffineCotangent.regularRealLocusCriterion x).mp hreg
  have hdA : ringKrullDim A = (d : WithBot ℕ∞) :=
    (JointGeometry.NashDimension.nashDimension hM hconn).2.1
  have hdX : ringKrullDim (coordRing X) = (d : WithBot ℕ∞) :=
    (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans ((normalization_dimension A).trans hdA)
  have hd : localDimension (evalPoint x) = (d : WithBot ℕ∞) :=
    (JointGeometry.AffineCotangent.dimensionAtRealPoint _ _).trans hdX
  choose P hP using fun j : Fin n => hπ (normalizationMap A (mk (MvPolynomial.X j)))
  let ν := polynomialMap P
  let Q (i : Fin d) := P (c.indices i) - MvPolynomial.C (coordinates n p.val (c.indices i))
  have hQt (i : Fin d) : π (Q i) = normalizationMap A (t i) := by
    simp only [Q, t, map_sub, hP]
    congr 1
    exact π.commutes _
  have hproj (y : Euclidean m) : polynomialMap Q y =
      (coordinates d).symm (fun i => coordinates n (ν y) (c.indices i) -
        coordinates n p.val (c.indices i)) := by
    simp [polynomialMap, ν, Q]
  let S := l.substitution.comp π
  have hS (R : Poly m) : MvPowerSeries.constantCoeff (S R) = eval x.val R :=
    (l.point_apply (π R)).symm.trans (h₀ R).symm
  have hrel (R : Poly m) (hR : R ∈ vanishingIdeal X) : S R = 0 := by
    rw [hI] at hR
    exact show l.substitution (π R) = 0 by rw [show π R = 0 from hR, map_zero]
  have hQ (i : Fin d) : S (Q i) = MvPowerSeries.X i := by
    change l.substitution (π (Q i)) = _
    rw [hQt]
    exact (DFunLike.congr_fun l.substitution_extends (t i)).trans (ht i)
  obtain ⟨U₀, V₀, g, hU₀, hq₀, hV₀, hz₀, hg, hg0, _, hgU, hleft, hright⟩ :=
    parameterChart x hX hxreg hd Q S hS hrel hQ
  obtain ⟨S', hTaylor'⟩ := polynomialTaylor (hg 0 hz₀)
  have hS' (R : Poly m) (hR : R ∈ I) : S' R = 0 := by
    apply (taylor_zero_iff (hTaylor' R)).mpr
    filter_upwards [hV₀.mem_nhds hz₀] with a ha
    exact (hgU ha).1 R hR
  let Usub : B →ₐ[ℝ] Series d :=
    (Ideal.Quotient.liftₐ I S' hS').comp (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  have hUs (R : Poly m) : Usub (π R) = S' R := by
    change Ideal.Quotient.liftₐ I S' hS' ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π R)) = _
    rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
    rfl
  have hUc (b : B) : MvPowerSeries.constantCoeff (Usub b) = l.point b := by
    obtain ⟨R, rfl⟩ := hπ b
    rw [hUs, taylor_constantCoeff (hTaylor' R), hg0]
    simpa [q] using h₀ R
  have hUQ (i : Fin d) : Usub (normalizationMap A (t i)) = MvPowerSeries.X i := by
    rw [← hQt, hUs]
    apply taylor_unique (hTaylor' (Q i)) (taylor_coordinate i)
    filter_upwards [hV₀.mem_nhds hz₀] with a ha
    simpa [polynomialMap] using congrArg (fun y => coordinates d y i) (hright ha)
  have hsub := substitution_unique l ht Usub hUc hUQ
  have heq (j : Fin n) : ∀ᶠ a in 𝓝 (0 : Euclidean d),
      coordinates n (ν (g a)) j = coordinates n (c.param a) j := by
    have hser : S' (P j) = T (mk (MvPolynomial.X j)) := by
      rw [← hUs, hP, hsub]
      exact DFunLike.congr_fun l.substitution_extends _
    have hh := eventuallyEq_of_taylor (hser ▸ hTaylor' (P j)) (hTaylor (MvPolynomial.X j))
    simpa [ν, polynomialMap, Filter.EventuallyEq] using hh
  have hagree : ∀ᶠ a in 𝓝 (0 : Euclidean d), ν (g a) = c.param a := by
    filter_upwards [Filter.eventually_all.mpr heq] with a ha
    exact (coordinates n).injective (funext ha)
  obtain ⟨V₁, hV₁sub, hV₁, hz₁⟩ := mem_nhds_iff.mp hagree
  let : IsDomain (Poly m ⧸ vanishingIdeal X) := inferInstanceAs (IsDomain (coordRing X))
  obtain ⟨_, _, minors, _, hminors⟩ :=
    JointGeometry.AffineCotangent.singularLocusByMinors (vanishingIdeal X)
  let N := {y : Euclidean m | coordinates m y ∉ zeroLocus (minors : Set (Poly m))}
  have hN : IsOpen N := by
    have hN' : N = ⋃ P : (minors : Set (Poly m)),
        {y | eval (coordinates m y) P.val ≠ 0} := by
      ext y
      simp [N, Specs.JointGeometry.RealAffine.zeroLocus]
    rw [hN']
    exact isOpen_iUnion fun a => isOpen_ne.preimage
      (continuousOn_univ.mp (AnalyticOnNhd.eval_continuousLinearMap
        (coordinates m).toContinuousLinearMap a.val).continuousOn)
  have hregular (y : Euclidean m) (hy : y ∈ Y) :
      y ∈ N ↔ isNonsingularAt (⟨coordinates m y, hy⟩ : X) := by
    let z : X := ⟨coordinates m y, hy⟩
    have hz : z.val ∈ zeroLocus (vanishingIdeal X) := subset_zariskiClosure z.property
    have hh := not_congr (hminors z.val hz)
    rw [not_not] at hh
    exact hh.symm.trans (JointGeometry.AffineCotangent.regularRealLocusCriterion z)
  have hqY : q ∈ Y := by
    change coordinates m ((coordinates m).symm x₀) ∈ X
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact x.property
  have hqN : q ∈ N := (hregular q hqY).mpr hxreg
  let V := (V₀ ∩ V₁ ∩ c.image) ∩ g ⁻¹' N
  have hV : IsOpen V := (hg.continuousOn.mono (fun _ h => h.1.1)).isOpen_inter_preimage
    ((hV₀.inter hV₁).inter c.image_open) hN
  let U := (U₀ ∩ N) ∩ (polynomialMap Q) ⁻¹' V
  have hU : IsOpen U := (hU₀.inter hN).inter (hV.preimage
    (continuous_iff_continuousAt.mpr fun y => (polynomialMap_analytic Q y).continuousAt))
  have hgzero : g 0 = q := hg0
  have hzV : (0 : Euclidean d) ∈ V :=
    ⟨⟨⟨hz₀, hz₁⟩, c.zero_mem⟩, by rw [mem_preimage, hgzero]; exact hqN⟩
  have hqU : q ∈ U := ⟨⟨hq₀, hqN⟩, by rw [mem_preimage, ← hgzero, hright hz₀]; exact hzV⟩
  refine ⟨ν, U, V, g, fun j => ⟨P j, hP j, by simp [ν, polynomialMap]⟩,
    hU, hqU, hV, hzV, fun a ha => ha.1.2, ?_, hg.mono (fun a ha => ha.1.1.1), hg0, ?_⟩
  · intro y
    exact (hregular y.val y.property.1).mp y.property.2.1.2
  · simp only [← hproj]
    refine ⟨fun y _ => polynomialMap_analytic Q y, fun y hy => hy.2.2, ?_, ?_, ?_, ?_⟩
    · intro a ha
      have ha₀ : a ∈ V₀ := ha.1.1.1
      exact ⟨(hgU ha₀).1, ⟨(hgU ha₀).2, ha.2⟩, by
        rw [mem_preimage, hright ha₀]; exact ha⟩
    · exact fun y hy => hleft ⟨hy.1, hy.2.1.1⟩
    · exact fun a ha => hright ha.1.1.1
    · exact fun a ha => hV₁sub ha.1.1.2

end
end JointGeometry.LocalLift
