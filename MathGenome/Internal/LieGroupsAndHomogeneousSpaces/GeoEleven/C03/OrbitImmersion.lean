import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitImmersion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.OrbitVelocities
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Function Set
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.SmoothActions
open Specs.GeoEleven.OrbitImmersion

theorem leftStabilizer_isClosed :
    leftStabilizer_isClosedType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ h x
  exact isClosed_singleton.preimage (leftOrbitMap_contMDiff 𝓘(ℝ, F) h x).continuous

theorem leftOrbitDifferential_ker :
    leftOrbitDifferential_kerType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h x
  ext X
  change leftFundamentalFieldValue 𝓘(ℝ, F) X x = 0 ↔
    ∀ t : ℝ, Specs.GeoEleven.Exponential.expValue (t • X) • x = x
  constructor
  · intro hz
    have hu := leftOrbitCurve_unique 𝓘(ℝ, F) h X x (fun _ => x) (isMIntegralCurve_const hz) rfl
    intro t
    exact (congrFun hu t).symm
  · intro he
    have hc : (fun t : ℝ => Specs.GeoEleven.Exponential.expValue (t • X) • x) =
        fun _ => x := funext he
    have hv := leftOrbitCurve_velocity_zero 𝓘(ℝ, F) h X x
    dsimp only at hv
    rw [hc] at hv
    have hv' := congrArg (fun p : TangentBundle 𝓘(ℝ, F) M => (show F from p.2)) hv
    have hz : (show F from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun _ : ℝ => x) 0 (1 : ℝ)) = 0 := by
      rw [mfderiv_const]
      rfl
    exact hv'.symm.trans hz

section
variable {E G F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]

private theorem leftOrbitDifferential_apply_mfderiv (x : M)
    (v : TangentSpace 𝓘(ℝ, E) (1 : G)) :
    (show F from leftOrbitDifferentialValue 𝓘(ℝ, F) x v) =
      (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (leftOrbitMapValue x) (1 : G) v) := by
  have transport {y z : M} (h : y = z) (D : TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, F) y) :
      (show F from
        (Eq.rec (motive := fun w _ => TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, F) w) D h) v) =
          (show F from D v) := by cases h; rfl
  exact transport (one_smul G x) _

end

theorem leftOrbitMap_constantRank :
    leftOrbitMap_constantRankType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ h x g
  let : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G M := h
  let f : G → M := leftOrbitMapValue x
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := leftOrbitMap_contMDiff 𝓘(ℝ, F) h x
  let L : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) G G ∞ :=
    { toEquiv := Equiv.mulLeft g
      contMDiff_toFun := contMDiff_mul_left
      contMDiff_invFun := contMDiff_mul_left }
  let A : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) M M ∞ := Diffeomorph.smul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g
  have heq : f ∘ L = A ∘ f := funext (fun a => mul_smul g a x)
  have hL : L (1 : G) = g := mul_one g
  let l := L.mfderivToContinuousLinearEquiv (by simp) (1 : G)
  let a := A.mfderivToContinuousLinearEquiv (by simp) (f 1)
  let Dg : E →ₗ[ℝ] F := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f g).toLinearMap
  let D1 : E →ₗ[ℝ] F := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f 1).toLinearMap
  let dl : E →ₗ[ℝ] E := l.toLinearEquiv.toLinearMap
  let da : F ≃ₗ[ℝ] F := a.toLinearEquiv
  have hc : Dg.comp dl = da.toLinearMap.comp D1 := by
    have h₁ := mfderiv_comp (1 : G) (hf.mdifferentiableAt (by simp))
      (L.contMDiff.mdifferentiableAt (by simp))
    have hpoint : (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (L 1)) =
        (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f g) :=
      mfderiv_congr_point hL
    have h₂ := mfderiv_comp (1 : G) (A.contMDiff.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
    have hcomp := congrArg (fun d : E →L[ℝ] F => d.toLinearMap) (h₁.symm.trans
      ((mfderiv_congr (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) (x := (1 : G)) heq).trans h₂))
    have hlhs : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (L 1)).toLinearMap.comp dl =
        da.toLinearMap.comp D1 := hcomp
    exact (congrArg (fun d : E →L[ℝ] F => d.toLinearMap.comp dl) hpoint).symm.trans hlhs
  have hl : LinearMap.range dl = ⊤ := LinearMap.range_eq_top.mpr l.surjective
  have hr := congrArg (fun d : E →ₗ[ℝ] F => LinearMap.range d) hc
  change LinearMap.range (Dg.comp dl) = LinearMap.range (da.toLinearMap.comp D1) at hr
  rw [LinearMap.range_comp_of_range_eq_top Dg hl, LinearMap.range_comp] at hr
  change Module.finrank ℝ (LinearMap.range Dg) = Module.finrank ℝ (LinearMap.range D1)
  exact (congrArg (fun P : Submodule ℝ F => Module.finrank ℝ P) hr).trans
    (da.finrank_map_eq _)

theorem exists_leftOrbitImmersion :
    exists_leftOrbitImmersionType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h x
  let H := leftStabilizerValue (G := G) x
  obtain ⟨t, s, A, B, hA, hAB, c, m, hsurj, hp, _, _, _, _⟩ :=
    exists_cosetIsotropy (E := E) H (leftStabilizer_isClosed h x)
  let := t
  let := s
  let := c
  let := m
  let QI := 𝓘(ℝ, B)
  let π : G → G ⧸ H := QuotientGroup.mk
  let j : G ⧸ H → M := MulAction.ofQuotientStabilizer G x
  let f : G → M := leftOrbitMapValue x
  have hjπ : j ∘ π = f := rfl
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := leftOrbitMap_contMDiff 𝓘(ℝ, F) h x
  have hj : ContMDiff QI 𝓘(ℝ, F) ∞ j :=
    (surjectiveSubmersion_contMDiff_iff hp hsurj j).mpr (hjπ.symm ▸ hf)
  have hchain (g : G) (v : E) :
      (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f g v) =
        (show F from mfderiv QI 𝓘(ℝ, F) j (π g) (mfderiv 𝓘(ℝ, E) QI π g v)) := by
    have hc := mfderiv_comp_apply g (hj.mdifferentiableAt (by simp))
      (hp.1.mdifferentiableAt (by simp)) v
    exact (congrArg (fun k : G → M => (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) k g v))
      hjπ).symm.trans hc
  have hrange (g : G) :
      Set.range (fun v : B => (show F from mfderiv QI 𝓘(ℝ, F) j (π g) v)) =
        Set.range (fun v : E => (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f g v)) := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := hp.2 g u
      exact ⟨v, (hchain g v).trans (congrArg (mfderiv QI 𝓘(ℝ, F) j (π g)) hv)⟩
    · rintro ⟨v, rfl⟩
      exact ⟨mfderiv 𝓘(ℝ, E) QI π g v, (hchain g v).symm⟩
  have hker' : LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (1 : G)).toLinearMap = A := by
    have hk := leftOrbitDifferential_ker h x
    ext v
    change (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (1 : G) v) = 0 ↔ v ∈ A
    rw [← leftOrbitDifferential_apply_mfderiv (E := E) (G := G) x v]
    exact Set.ext_iff.mp (hk.trans hA.symm) v
  have hdim : Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (1 : G)).toLinearMap) =
      Module.finrank ℝ B := by
    have h := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (1 : G)).toLinearMap.finrank_range_add_finrank_ker
    rw [hker'] at h
    exact Nat.add_right_cancel (h.trans
      ((Submodule.finrank_add_eq_of_isCompl hAB).symm.trans (Nat.add_comm _ _)))
  refine ⟨t, s, A, B, hA, hAB, c, m, hp, j, hjπ,
    MulAction.injective_ofQuotientStabilizer G x, ⟨hj, ?_⟩,
    MulAction.ofQuotientStabilizer_smul G x, hrange⟩
  intro q
  obtain ⟨g, rfl⟩ := hsurj q
  let D : B →ₗ[ℝ] F := (mfderiv QI 𝓘(ℝ, F) j (π g)).toLinearMap
  let C : E →ₗ[ℝ] F := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f g).toLinearMap
  have hr : LinearMap.range D = LinearMap.range C := SetLike.coe_injective (hrange g)
  have hrank : Module.finrank ℝ (LinearMap.range D) = Module.finrank ℝ B :=
    (congrArg (fun P : Submodule ℝ F => Module.finrank ℝ P) hr).trans ((leftOrbitMap_constantRank h x g).trans hdim)
  have hnull := D.finrank_range_add_finrank_ker
  have hz : Module.finrank ℝ (LinearMap.ker D) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)

end GeoEleven
