import Mathlib.Algebra.Group.Pi.Units
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaAdjointA
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AdjointCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open scoped ContDiff Manifold Matrix.Norms.Operator
open Set Topology

noncomputable section

namespace GeoEleven.D01.IwasawaAdjointA

open Specs.GeoEleven
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01.IwasawaAdjointA
open Specs.GeoEleven.D01.RestrictedRootDefs

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-- Invertibility rules out zero entries on a nonnegative diagonal. Taking the
coordinate logarithms then tests membership in a closed linear subspace. -/
private theorem isClosed_diagonalExp {R F ι : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] [DecidableEq ι]
    (m : R ≃ₐ[ℝ] Matrix ι ι ℝ) (w : F →ₗ[ℝ] (ι → ℝ)) :
    IsClosed {u : Rˣ | ∃ x, m (u : R) = Matrix.diagonal (fun i => Real.exp (w x i))} := by
  let M : Rˣ → Matrix ι ι ℝ := fun u => m (u : R)
  have hM : Continuous M := m.toLinearMap.continuous_of_finiteDimensional.comp Units.continuous_val
  have hc (i j : ι) : Continuous (fun u => M u i j) :=
    (continuous_apply_apply i j).comp hM
  let P : Set Rˣ :=
    (⋂ i, {u | 0 ≤ M u i i}) ∩ ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {u | M u i j = 0}
  have hP : IsClosed P :=
    (isClosed_iInter fun i => isClosed_le continuous_const (hc i i)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (hc i j) continuous_const)
  have hdiag {u : Rˣ} (hu : u ∈ P) : M u = Matrix.diagonal (fun i => M u i i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ h]
      exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hu.2 i) j) h
  have hpos {u : Rˣ} (hu : u ∈ P) (i : ι) : 0 < M u i i := by
    have hunit : IsUnit (M u) := u.isUnit.map m.toMonoidHom
    rw [hdiag hu, Matrix.isUnit_diagonal, Pi.isUnit_iff] at hunit
    exact lt_of_le_of_ne (mem_iInter.mp hu.1 i) (isUnit_iff_ne_zero.mp (hunit i)).symm
  let logDiag : Rˣ → (ι → ℝ) := fun u i => Real.log (M u i i)
  have hlog : ContinuousOn logDiag P := by
    apply continuousOn_pi.mpr
    intro i u hu
    change ContinuousWithinAt (fun z => Real.log (M z i i)) P u
    exact
      ContinuousAt.comp_continuousWithinAt (f := fun z : Rˣ => M z i i)
        (Real.continuousAt_log (hpos hu i).ne') (hc i i).continuousWithinAt
  have hclosed : IsClosed (P ∩ logDiag ⁻¹' (w.range : Set (ι → ℝ))) :=
    hlog.preimage_isClosed_of_isClosed hP w.range.closed_of_finiteDimensional
  convert hclosed using 1
  ext u
  change (∃ x, M u = _) ↔ u ∈ P ∩ _
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨⟨mem_iInter.mpr fun i => ?_, mem_iInter.mpr fun i => mem_iInter.mpr fun j =>
      mem_iInter.mpr fun hij => ?_⟩, ⟨x, ?_⟩⟩
    · change 0 ≤ M u i i
      rw [hx, Matrix.diagonal_apply_eq]
      exact (Real.exp_pos _).le
    · change M u i j = 0
      rw [hx, Matrix.diagonal_apply_ne _ hij]
    · ext i
      change w x i = Real.log (M u i i)
      rw [hx, Matrix.diagonal_apply_eq, Real.log_exp]
  · rintro ⟨hu, x, hx⟩
    refine ⟨x, (hdiag hu).trans (congrArg Matrix.diagonal ?_)⟩
    funext i
    change w x = logDiag u at hx
    rw [congrFun hx i]
    exact (Real.exp_log (hpos hu i)).symm

universe u

set_option maxHeartbeats 700000 in
theorem adjointA : AdjointA.{u} := by
  classical
  intro L _ _ _ d a ha H₀ hreg V
  let R := End L
  intro H J c hman hgroup hi e he
  letI : T2Space Rˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology Rˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  letI : T2Space H := IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨b, χ, _, hb, _, _⟩ :=
    GeoEleven.D01.IwasawaAlgebra.ordered_joint_basis L d a ha H₀ hreg
  let ι := Fin (Module.finrank ℝ L)
  let m : R ≃ₐ[ℝ] Matrix ι ι ℝ :=
    (Module.End.toContinuousLinearMap L).symm.trans (LinearMap.toMatrixAlgEquiv b)
  let w : a →ₗ[ℝ] (ι → ℝ) := LinearMap.pi χ
  let A : a →ₗ[ℝ] R :=
    { toFun := fun x => (LieDerivation.ad ℝ L (x : L)).toLinearMap.toContinuousLinearMap
      map_add' := by intro x y; ext z; change LieDerivation.ad ℝ L ((x : L) + y) z = _; rw [map_add]; rfl
      map_smul' := by intro r x; ext z; change LieDerivation.ad ℝ L (r • (x : L)) z = _; rw [map_smul]; rfl }
  have hA (x : a) : m (A x) = Matrix.diagonal (w x) := by
    ext i j
    change LinearMap.toMatrixAlgEquiv b (LieDerivation.ad ℝ L (x : L)).toLinearMap i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    have h := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hb j) x)
    change ⁅(x : L), b j⁆ = χ j x • b j at h
    have had : LieDerivation.ad ℝ L (x : L) (b j) = ⁅(x : L), b j⁆ :=
      DFunLike.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℝ) (x : L)) (b j)
    change b.repr (LieDerivation.ad ℝ L (x : L) (b j)) i = _
    rw [had, h, map_smul, Module.Basis.repr_self]
    by_cases hij : i = j
    · subst j
      simp [w]
    · rw [Matrix.diagonal_apply_ne _ hij]
      change (χ j x) • (Finsupp.single j (1 : ℝ)) i = 0
      rw [Finsupp.single_eq_of_ne hij, smul_zero]
  have hw : Function.Injective w := by
    intro x y hxy
    have h : A x = A y := m.injective ((hA x).trans ((congrArg Matrix.diagonal hxy).trans (hA y).symm))
    have hh : (x : L) = (y : L) :=
      (LieDerivation.injective_ad_of_center_eq_bot
        (GeoEleven.D02.SemisimpleAlgebra.semisimple_center_eq_bot ℝ L d.radical_eq_bot))
        (by ext z; exact DFunLike.congr_fun h z)
    exact Subtype.ext hh
  obtain ⟨s, hs⟩ := w.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hw)
  have hsw (x : a) : s (w x) = x := DFunLike.congr_fun hs x
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  have hmexp (x : a) :
      m (NormedSpace.exp (A x)) = Matrix.diagonal (fun i => Real.exp (w x i)) := by
    rw [NormedSpace.map_exp m m.toLinearMap.continuous_of_finiteDimensional, hA, Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  let D : a →L[ℝ] V :=
    (e.symm.toLinearEquiv.toLinearMap.comp
      ((LieDerivation.ad ℝ L).toLinearMap.comp a.subtype)).toContinuousLinearMap
  let f : a → H := fun x => GeoEleven.Exponential.exp (D x)
  have hD : ContMDiff 𝓘(ℝ, a) J ∞ D := D.contDiff.contMDiff
  have hf : ContMDiff 𝓘(ℝ, a) J ∞ f := GeoEleven.Exponential.contMDiff_exp.comp hD
  have hfval (x : a) : (f x).val.val = NormedSpace.exp (A x) := by
    change ((H.subtype (GeoEleven.Exponential.exp (D x)) : Rˣ) : R) = _
    rw [GeoEleven.Exponential.map_exp H.subtype hi.1.1, GeoEleven.LinearExp.unitsExp]
    congr 1
    have hc := mfderiv_comp_apply_of_eq (I := J) (I' := 𝓘(ℝ, R)) (I'' := 𝓘(ℝ, R))
      (1 : H) ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      (hi.1.1.mdifferentiableAt (by simp)) H.subtype.map_one (D x)
    change mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) 1
      (GeoEleven.groupHomDifferential H.subtype (D x)) = A x
    rw [GeoEleven.groupHomDifferential_apply]
    change (show R from _) = A x
    apply ContinuousLinearMap.ext
    intro y
    calc
      _ = (show R from mfderiv J 𝓘(ℝ, R) (fun h : H => (h.val : R)) 1 (D x)) y :=
        congrArg (fun z : R => z y) hc.symm
      _ = e (D x) y := (he (D x) y).symm
      _ = _ := by change e (e.symm _) y = _; rw [e.apply_symm_apply]; rfl
  have hfzero : f 0 = 1 := by simp [f, GeoEleven.Exponential.exp_zero]
  have hfadd (x y : a) : f (x + y) = f x * f y := by
    have hcomm : Commute (A x) (A y) := by
      apply m.injective
      simp only [map_mul, hA, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact mul_comm _ _
    apply Subtype.ext
    apply Units.ext
    change (f (x + y)).val.val = (f x).val.val * (f y).val.val
    simp only [hfval, map_add]
    exact NormedSpace.exp_add_of_commute hcomm
  have hfneg (x : a) : f (-x) = (f x)⁻¹ := by
    rw [← mul_eq_one_iff_eq_inv, ← hfadd, neg_add_cancel, hfzero]
  let B : Subgroup H :=
    { carrier := range f
      one_mem' := ⟨0, hfzero⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, hfadd x y⟩
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨-x, hfneg x⟩ }
  have hmatrix (x : a) : m ((f x).val : R) =
      Matrix.diagonal (fun i => Real.exp (w x i)) := (congrArg m (hfval x)).trans (hmexp x)
  have hB : IsClosed ((fun h : H => h.val) '' (B : Set H)) := by
    convert isClosed_diagonalExp m w using 1
    ext u
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, hmatrix x⟩
    · rintro ⟨x, hx⟩
      exact ⟨f x, mem_range_self x, Units.ext (m.injective ((hmatrix x).trans hx.symm))⟩
  have hB' : IsClosed (B : Set H) := by
    have hh := hB.preimage (continuous_subtype_val : Continuous (Subtype.val : H → Rˣ))
    change IsClosed ((Subtype.val : H → Rˣ) ⁻¹' (Subtype.val '' (B : Set H))) at hh
    rwa [preimage_image_eq _ Subtype.val_injective] at hh
  obtain ⟨W, _, cB, mB, gB, hib, _, hfactor, _⟩ := GeoEleven.closedSubgroup.{u, u, u, u, 0} (E := V) B hB'
  let U : Submodule ℝ V := W.toSubmodule
  let K := 𝓘(ℝ, U)
  let : ChartedSpace U B := cB
  let : IsManifold K ∞ B := mB
  let : LieGroup K ∞ B := gB
  let F : a → B := fun x => ⟨f x, mem_range_self x⟩
  have hF : ContMDiff 𝓘(ℝ, a) K ∞ F := hfactor f (fun x => mem_range_self x) hf
  let logB : B → (ι → ℝ) := fun z i => Real.log (m (z.val.val : R) i i)
  have hlogF (x : a) : logB (F x) = w x := by
    funext i
    change Real.log (m ((f x).val : R) i i) = w x i
    rw [hmatrix, Matrix.diagonal_apply_eq, Real.log_exp]
  have hlog : ContMDiff K 𝓘(ℝ, ι → ℝ) ∞ logB := by
    rw [contMDiff_pi_module_iff]
    intro i z
    have hz : 0 < m (z.val.val : R) i i := by
      obtain ⟨x, hx⟩ := z.property
      rw [← hx, hmatrix, Matrix.diagonal_apply_eq]
      exact Real.exp_pos _
    let eval : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp (Matrix.diagLinearMap ι ℝ ℝ)
    have hcoord : ContMDiff K 𝓘(ℝ, ℝ) ∞ (fun z : B => m (z.val.val : R) i i) :=
      ((eval.comp m.toLinearMap).toContinuousLinearMap.contDiff.contMDiff).comp
        (Units.contMDiff_val.comp (hi.1.1.comp hib.1.1))
    exact (Real.contDiffAt_log.mpr hz.ne').contMDiffAt.comp z (hcoord z)
  let g : B → a := s ∘ logB
  have hg : ContMDiff K 𝓘(ℝ, a) ∞ g := s.toContinuousLinearMap.contDiff.contMDiff.comp hlog
  have hleft : Function.LeftInverse g F := fun x => by
    change s (logB (F x)) = x
    rw [hlogF, hsw]
  have hFsurj : Function.Surjective F := by
    intro z
    obtain ⟨x, hx⟩ := z.property
    exact ⟨x, Subtype.ext hx⟩
  have hright : Function.RightInverse g F := hleft.rightInverse_of_surjective hFsurj
  let φ : Diffeomorph 𝓘(ℝ, a) K a B ∞ :=
    { toFun := F
      invFun := g
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := hF
      contMDiff_invFun := hg }
  refine ⟨B, hB, U, cB, mB, gB, hib, ?_, φ, hfval⟩
  have hFzero : F 0 = 1 := Subtype.ext hfzero
  let df : a → GroupLieAlgebra K B := fun x => mfderiv 𝓘(ℝ, a) K F 0 x
  have hdf : Function.Surjective df := by
    intro v
    refine ⟨mfderiv K 𝓘(ℝ, a) g 1 v, ?_⟩
    have hg1 : g 1 = 0 := hFzero ▸ hleft 0
    have h := mfderiv_comp_apply_of_eq (1 : B)
      (hF.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)) hg1 v
    rw [show F ∘ g = id from funext hright, mfderiv_id] at h
    exact h.symm
  have hFD (x : a) :
      LieGroups.groupHomDifferentialValue B.subtype (df x) = D x := by
    have hinc : LieGroups.groupHomDifferentialValue B.subtype (df x) =
        mfderiv K J (B.subtype : B → H) 1 (df x) :=
      GeoEleven.groupHomDifferential_apply (E := U) (F := V) B.subtype (df x)
    have hchain := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, a)) (I' := K) (I'' := J) (0 : a)
      (hib.1.1.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)) hFzero x
    have hderiv : mfderiv 𝓘(ℝ, a) J f 0 x = D x := by
      change mfderiv 𝓘(ℝ, a) J
        ((fun v : V => GeoEleven.Exponential.exp (G := H) v) ∘ (D : a → V)) 0 x = _
      rw [mfderiv_comp_apply_of_eq (0 : a)
        ((GeoEleven.Exponential.contMDiff_exp (G := H)).mdifferentiableAt (by simp))
        (hD.mdifferentiableAt (by simp)) (map_zero D),
        GeoEleven.ExpLocal.mfderiv_exp_zero, mfderiv_eq_fderiv, D.fderiv]
      rfl
    exact hinc.trans (hchain.symm.trans hderiv)
  have hAd (x : a) :
      e (LieGroups.groupHomDifferentialValue B.subtype (df x)) = LieDerivation.ad ℝ L (x : L) :=
    (congrArg (fun v : GroupLieAlgebra J H => e v) (hFD x)).trans (e.apply_symm_apply _)
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨x, rfl⟩ := hdf t
    exact ⟨x, (hAd x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨df x, hAd x⟩

end GeoEleven.D01.IwasawaAdjointA
