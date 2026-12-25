import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_04_Infinity

namespace JointGeometry.Infinity

open Projective RightChart

section

variable {T : Type*} [AddCommGroup T] [Module ℝ T]

private theorem mk_mem_infinity (v : ℝ × T) (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ pointSet infinity ↔ v.1 = 0 := by
  change (Projectivization.mk ℝ v hv).submodule ≤ infinity ↔ _
  rw [Projectivization.submodule_mk, Submodule.span_le, Set.singleton_subset_iff]
  rfl

private theorem projectivity_mk (e : (ℝ × T) ≃ₗ[ℝ] (ℝ × T))
    (v : ℝ × T) (hv : v ≠ 0) :
    projectivity e (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (e v) (fun h => hv (e.injective (h.trans e.map_zero.symm))) :=
  rfl

private theorem stabilizes_iff_fst (e : (ℝ × T) ≃ₗ[ℝ] (ℝ × T)) :
    (∀ p, projectivity e p ∈ pointSet infinity ↔ p ∈ pointSet infinity) ↔
      ∀ v, (e v).1 = 0 ↔ v.1 = 0 := by
  constructor
  · intro h v
    by_cases hv : v = 0
    · simp [hv]
    · simpa only [projectivity_mk, mk_mem_infinity] using h (Projectivization.mk ℝ v hv)
  · intro h p
    rw [← Projectivization.mk_rep p, projectivity_mk, mk_mem_infinity, mk_mem_infinity]
    exact h p.rep

theorem stabilizer_block_form : InfinitySpec.stabilizerBlockForm := by
  intro T _ _ e
  rw [stabilizes_iff_fst]
  constructor
  · intro h
    let l : T →ₗ[ℝ] T :=
      (LinearMap.snd ℝ ℝ T).comp (e.toLinearMap.comp (LinearMap.inr ℝ ℝ T))
    have hl (x : T) : e (0, x) = (0, l x) :=
      Prod.ext ((h (0, x)).mpr rfl) rfl
    have hlBij : Function.Bijective l := by
      constructor
      · intro x y hxy
        have heq : e (0, x) = e (0, y) := by rw [hl, hl, hxy]
        exact congrArg Prod.snd (e.injective heq)
      · intro y
        obtain ⟨⟨t, x⟩, hx⟩ := e.surjective (0, y)
        have ht : t = 0 := (h (t, x)).mp (congrArg Prod.fst hx)
        subst t
        exact ⟨x, congrArg Prod.snd ((hl x).symm.trans hx)⟩
    let γ := (e (1, 0)).1
    let a := (e (1, 0)).2
    have hγ : γ ≠ 0 := fun hz => one_ne_zero ((h (1, 0)).mp hz)
    refine ⟨LinearEquiv.ofBijective l hlBij, a, γ, hγ, fun t x => ?_⟩
    have hsplit : (t, x) = (0, x) + t • ((1 : ℝ), (0 : T)) := by
      ext <;> simp [smul_eq_mul]
    calc
      e (t, x) = e (0, x) + t • e (1, 0) := by
        conv_lhs => rw [hsplit, map_add, map_smul]
      _ = (γ * t, (LinearEquiv.ofBijective l hlBij) x + t • a) := by
        rw [hl]
        exact Prod.ext (by simp [γ, smul_eq_mul, mul_comm]) rfl
  · rintro ⟨L, a, γ, hγ, he⟩ ⟨t, x⟩
    rw [he]
    simp [hγ]

private theorem projectivity_finitePoint (e : (ℝ × T) ≃ₗ[ℝ] (ℝ × T)) (x : T)
    (h : (e (1, x)).1 ≠ 0) :
    projectivity e (finitePoint x) = finitePoint ((e (1, x)).1⁻¹ • (e (1, x)).2) := by
  change projectivity e (Projectivization.mk ℝ (1, x) _) = _
  rw [projectivity_mk]
  have normalize_pair (z : ℝ × T) (hz : z.1 ≠ 0) (hz' : z ≠ 0) :
      Projectivization.mk ℝ z hz' = finitePoint (z.1⁻¹ • z.2) :=
    normalize z.1 z.2 hz
  exact normalize_pair (e (1, x)) h _

theorem block_chart_action : InfinitySpec.blockChartAction := by
  intro T _ _ e L a γ hγ he
  let M := L.trans (LinearEquiv.smulOfNeZero ℝ T γ⁻¹ (inv_ne_zero hγ))
  let A : T ≃ᵃ[ℝ] T := AffineEquiv.ofLinearEquiv M 0 (γ⁻¹ • a)
  have hA (x : T) : A x = γ⁻¹ • L x + γ⁻¹ • a := by
    change M (x - 0) + γ⁻¹ • a = _
    rw [sub_zero]
    rfl
  refine ⟨A, fun x => ⟨hA x, ?_⟩⟩
  change projectivity e (finitePoint x) = finitePoint (A x)
  have hx : e (1, x) = (γ, L x + a) := by simpa using he 1 x
  rw [projectivity_finitePoint e x (by rwa [hx]), hx, hA, smul_add]

theorem affine_lift : InfinitySpec.affineLift := by
  intro T _ _ A
  let L := A.linear
  let b := A 0
  let e : (ℝ × T) ≃ₗ[ℝ] (ℝ × T) :=
    { toFun := fun z => (z.1, L z.2 + z.1 • b)
      invFun := fun z => (z.1, L.symm (z.2 - z.1 • b))
      left_inv := fun z => Prod.ext rfl (by simp)
      right_inv := fun z => Prod.ext rfl (by simp)
      map_add' := fun z w => Prod.ext rfl (by
        simp [add_smul, add_assoc, add_left_comm])
      map_smul' := fun c z => Prod.ext rfl (by
        simp [smul_add, smul_smul, smul_eq_mul]) }
  refine ⟨e, fun _ _ => rfl, (stabilizes_iff_fst e).mpr (fun _ => Iff.rfl), fun x => ?_⟩
  have hA : A x = L x + b := by
    simpa using A.map_vadd 0 x
  change projectivity e (finitePoint x) = finitePoint (A x)
  rw [projectivity_finitePoint e x one_ne_zero, hA]
  change finitePoint ((1 : ℝ)⁻¹ • (L x + (1 : ℝ) • b)) = _
  simp

end

end JointGeometry.Infinity
