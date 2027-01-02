import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Modular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Separating

noncomputable section
namespace IndexGeometry.AN10.Modular
open Star.Spec C05.Spec
open scoped InnerProductSpace
universe u v

abbrev Setting : Spec.SettingExpected.{u} := @Spec.Setting
abbrev phi : Spec.phiExpected.{u} := @Spec.phi
abbrev S₀ : Spec.S₀Expected.{u} := @Spec.S₀
abbrev S : Spec.SExpected.{u} := @Spec.S
abbrev Sadj : Spec.SadjExpected.{u} := @Spec.Sadj
abbrev Delta : Spec.DeltaExpected.{u} := @Spec.Delta
abbrev IsPolar : Spec.IsPolarExpected.{u} := @Spec.IsPolar

theorem initialFormula : Spec.initialFormulaExpected.{u} := by
  intro H _ _ _ M Ω h x y
  constructor
  · rintro ⟨a, ha⟩
    have he : a.val Ω = x.val Ω := congrArg Prod.fst ha
    have hx : a.val = x.val := by
      apply sub_eq_zero.mp
      apply h.2.2.1 _ (M.sub_mem a.property x.property)
      exact sub_eq_zero.mpr he
    have hy : (star a.val) Ω = y := congrArg Prod.snd ha
    rw [hx] at hy
    exact hy.symm
  · rintro rfl
    exact ⟨x, rfl⟩

theorem closedFunctional : Spec.closedFunctionalExpected.{u} := by
  intro H _ _ _ M Ω h x y z hy hz
  have hd := (C05.separating_iff_cyclic_commutant H M h.1 Ω).mp h.2.2.1
  have test (b : Operator H) (hb : b ∈ Set.centralizer (M : Set (Operator H))) :
      ∀ p ∈ S H M Ω, ⟪b Ω, p.2⟫_ℂ = ⟪p.1, (star b) Ω⟫_ℂ := by
    have hc : IsClosed {p : H × H | ⟪b Ω, p.2⟫_ℂ = ⟪p.1, (star b) Ω⟫_ℂ} :=
      isClosed_eq (continuous_const.inner continuous_snd) (continuous_fst.inner continuous_const)
    suffices S H M Ω ⊆ {p : H × H | ⟪b Ω, p.2⟫_ℂ = ⟪p.1, (star b) Ω⟫_ℂ} from
      fun _ hp => this hp
    apply closure_minimal _ hc
    rintro _ ⟨a, rfl⟩
    change ⟪b Ω, (star a.val) Ω⟫_ℂ = ⟪a.val Ω, (star b) Ω⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun T : Operator H => ⟪T Ω, Ω⟫_ℂ)
      (Set.mem_centralizer_iff.mp hb a.val a.property)
  apply ext_inner_left ℂ
  intro w
  apply closure_minimal _ (isClosed_eq
    (continuous_id.inner (continuous_const (y := y)))
    (continuous_id.inner (continuous_const (y := z)))) (hd w)
  rintro _ ⟨b, hb, rfl⟩
  exact (test b hb _ hy).trans (test b hb _ hz).symm

theorem cyclicTransport : Spec.cyclicTransportExpected.{u,v} := by
  intro H _ _ _ A _ f hf π M Ω hr hM hd hu hφ
  have sep (a : A) (ha : π a Ω = 0) : a = 0 := by
    apply hf.2
    rw [hφ, map_mul, map_star, ContinuousLinearMap.mul_apply, ha, map_zero, inner_zero_right]
  refine ⟨⟨hM, ?_, ?_, hu⟩, ?_, ?_⟩
  · intro w
    refine closure_mono ?_ (hd w)
    rintro _ ⟨a, rfl⟩
    exact ⟨π a, hr ▸ Set.mem_range_self a, rfl⟩
  · intro T hT ht
    obtain ⟨a, rfl⟩ := (show T ∈ Set.range π by rw [hr]; exact hT)
    rw [sep a ht, map_zero]
  · intro a b hab
    apply sub_eq_zero.mp
    apply sep
    rw [map_sub, hab, sub_self]
    rfl
  · intro a x hx
    rw [hφ, hx]
    rfl

end IndexGeometry.AN10.Modular
