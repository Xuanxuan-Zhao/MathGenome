import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RegularCentralizer
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedCompactForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedRegular
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusCentralizer
import Batteries.Tactic.OpenPrivate

open scoped TensorProduct Manifold ContDiff
open Set
open Specs.GeoEleven
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01.CartanData (Data kValue)
open Specs.GeoEleven.D01.RestrictedCompactForm
open Specs.GeoEleven.D01.RestrictedRootDefs
open Specs.GeoEleven.D01.AdjointPolar (adEnd)
open Specs.GeoEleven.C05.Complexification (space)
open LieAlgebrasAndRepresentations.RealForms

noncomputable section

namespace GeoEleven.D01.RegularCentralizer

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false
set_option maxHeartbeats 900000
attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

open private identityComponent_le from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AutomorphismLie
open private torus_and_element_le_torus torus_le_centralizer from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusCentralizer

universe u

section Algebra
variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
variable (d : Data L) (a : Submodule ℝ L) (ha : isMaximalAbelianValue L d a)

private theorem bracket_compact_coordinates (z y : space L) (x w Y : L)
    (hz : z = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] w)
    (hy : y = Complex.I ⊗ₜ[ℝ] Y) :
    ⁅z, y⁆ = 0 ↔ ⁅x, Y⁆ = 0 ∧ ⁅w, Y⁆ = 0 := by
  rw [hz, hy, LieRing.add_lie, LieAlgebra.ExtendScalars.bracket_tmul,
    LieAlgebra.ExtendScalars.bracket_tmul, one_mul, Complex.I_mul_I]
  constructor
  · intro h
    have hr := congrArg (tensorRe L) h
    have hi := congrArg (tensorIm L) h
    have hw : ⁅Y, w⁆ = 0 := by simpa using hr
    exact ⟨by simpa using hi, by rw [← lie_skew, hw, neg_zero]⟩
  · rintro ⟨hx, hw⟩
    simp [hx, hw]

private theorem joint_zero_iff (x : L) :
    x ∈ rootSpaceValue L a 0 ↔ ∀ Y : a, ⁅x, (Y : L)⁆ = 0 := by
  change (x ∈ ⨅ Y : a, Module.End.eigenspace (LieModule.toEnd ℝ L L (Y : L))
    ((0 : a →ₗ[ℝ] ℝ) Y)) ↔ _
  rw [Submodule.mem_iInf]
  simp only [Module.End.mem_eigenspace_iff, LinearMap.zero_apply, zero_smul]
  exact forall_congr' fun Y => by
    change ⁅(Y : L), x⁆ = 0 ↔ ⁅x, (Y : L)⁆ = 0
    rw [← lie_skew, neg_eq_zero]

include ha in
private theorem compact_centralizer_coordinates (H : a) (hH : isRegularValue L a H)
    (h : formValue d) (hh : (h : space L) = Complex.I ⊗ₜ[ℝ] (H : L))
    (z : formValue d) :
    ⁅z, h⁆ = 0 ↔
      ∃ x : ↥(kValue L d ⊓ rootSpaceValue L a 0), ∃ y : a,
        (z : space L) = (1 : ℂ) ⊗ₜ[ℝ] (x : L) + Complex.I ⊗ₜ[ℝ] (y : L) := by
  obtain ⟨hker, hneg, _, _⟩ := RestrictedRegular.regular_centralizer L d a ha H hH
  have memker (x : L) : x ∈ LinearMap.ker (LieAlgebra.ad ℝ L (H : L)) ↔
      ⁅x, (H : L)⁆ = 0 := by
    change ⁅(H : L), x⁆ = 0 ↔ ⁅x, (H : L)⁆ = 0
    rw [← lie_skew, neg_eq_zero]
  have test (x y : L)
      (hz : (z : space L) = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) :
      ⁅z, h⁆ = 0 ↔ ⁅x, (H : L)⁆ = 0 ∧ ⁅y, (H : L)⁆ = 0 :=
    ⟨fun he => (bracket_compact_coordinates _ _ _ _ _ hz hh).mp
        (congrArg Subtype.val he),
      fun he => Subtype.ext ((bracket_compact_coordinates _ _ _ _ _ hz hh).mpr he)⟩
  constructor
  · intro hz
    obtain ⟨x, y, hxy⟩ := (RestrictedCompactForm.mem_form d (z : space L)).mp z.prop
    obtain ⟨hx, hy⟩ := (test x y hxy).mp hz
    exact ⟨⟨x, x.prop, hker ▸ (memker x).mpr hx⟩,
      ⟨y, hneg ▸ ⟨(memker y).mpr hy, y.prop⟩⟩, hxy⟩
  · rintro ⟨x, y, hxy⟩
    exact (test x y hxy).mpr
      ⟨(joint_zero_iff a x).mp x.prop.2 H, ha.2.1 y y.prop H H.prop⟩
end Algebra

section Exponential
variable {M : Type u} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]

private theorem exp_fixes_iff (A : End M) (y : M) :
    (∀ t : ℝ, NormedSpace.exp (t • A) y = y) ↔ A y = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) y)
      ((NormedSpace.exp (t • A)) (A y)) t := by
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hasDerivAt_exp_smul_const A t).clm_apply (hasDerivAt_const (x := t) y)
  constructor
  · intro h
    have h0 := (hd 0).unique (show HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) y) 0 0 by
      rw [show (fun t : ℝ => NormedSpace.exp (t • A) y) = fun _ => y from funext h]
      exact hasDerivAt_const _ _)
    simpa using h0
  · intro h t
    have h' (s : ℝ) : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A) y) 0 s := by
      simpa [h] using hd s
    simpa using is_const_of_deriv_eq_zero (fun s => (h' s).differentiableAt)
      (fun s => (h' s).deriv) t 0

private theorem exp_fixes_of_apply_eq_zero (A : End M) (y : M) (h : A y = 0) :
    NormedSpace.exp A y = y := by
  simpa only [one_smul] using (exp_fixes_iff A y).mpr h 1

private theorem commutes_exp_iff (B A : End M) :
    (∀ t : ℝ, Commute B (NormedSpace.exp (t • A))) ↔ Commute B A := by
  constructor
  · intro h
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
      simpa using hasDerivAt_exp_smul_const A (0 : ℝ)
    have hr := hd.mul_const B
    rw [show (fun t : ℝ => NormedSpace.exp (t • A) * B) =
      (fun t : ℝ => B * NormedSpace.exp (t • A)) from funext (fun t => (h t).eq.symm)] at hr
    exact (HasDerivAt.unique (hd.const_mul B) hr)
  · intro h t
    exact (h.smul_right t).exp_right

private theorem commutes_ad_iff_fixes (hss : LieAlgebra.radical ℝ M = ⊥)
    (b : identityComponentValue M) (y : M) :
    Commute b.val.val (adEnd y) ↔ b.val.val y = y := by
  have hA : b.val ∈ automorphismsValue M := identityComponent_le b.prop
  have hm : b.val.val * adEnd y = adEnd (b.val.val y) * b.val.val := by
    ext x
    exact hA y x
  constructor
  · intro h
    have h' := congrArg (fun T : End M => T * (b.val⁻¹ : (End M)ˣ).val) (hm.symm.trans h.eq)
    simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h'
    obtain ⟨z, _, hz⟩ := GeoEleven.D02.SemisimpleAlgebra.derivation_inner_unique
      ℝ M hss (LieDerivation.ad ℝ M y)
    have heq : LieDerivation.ad ℝ M (b.val.val y) = LieDerivation.ad ℝ M y := by
      ext x
      change ((LieDerivation.ad ℝ M (b.val.val y)).toLinearMap) x =
        ((LieDerivation.ad ℝ M y).toLinearMap) x
      simp only [LieDerivation.coe_ad_apply_eq_ad_apply]
      exact DFunLike.congr_fun h' x
    exact (hz (b.val.val y) heq).trans (hz y rfl).symm
  · intro h
    rwa [h] at hm
private theorem exp_val {A V : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [Group V] [TopologicalSpace V] [T2Space V]
    [SecondCountableTopology V] [ChartedSpace A V]
    [IsManifold 𝓘(ℝ, A) ∞ V] [LieGroup 𝓘(ℝ, A) ∞ V]
    (f : V →* (End M)ˣ) (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, End M) ∞ f)
    (v : GroupLieAlgebra 𝓘(ℝ, A) V) :
    (f (Exponential.exp (E := A) v)).val =
      NormedSpace.exp (show End M from
        mfderiv 𝓘(ℝ, A) 𝓘(ℝ, End M) (fun b => (f b).val) 1 v) := by
  let R := End M
  letI : T2Space Rˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology Rˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let w : GroupLieAlgebra 𝓘(ℝ, R) Rˣ := groupHomDifferential f v
  have hm : f (Exponential.exp (E := A) v) = Exponential.exp (E := R) w :=
    Exponential.map_exp (E := A) (F := R) f hf v
  have hd := groupHomDifferential_apply (E := A) (F := R) f v
  change w = (show GroupLieAlgebra 𝓘(ℝ, R) Rˣ from mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) f 1 v) at hd
  have hx := mfderiv_comp_apply_of_eq (f := (f : V → Rˣ)) (g := (Units.val : Rˣ → R))
    (x := (1 : V)) ((Units.contMDiff_val (n := ∞)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) f.map_one v
  calc
    _ = (Exponential.exp (E := R) w).val := congrArg Units.val hm
    _ = _ := (LinearExp.unitsExp (R := R) w).trans (congrArg NormedSpace.exp (hd ▸ hx.symm))


local notation "U" => identityComponentValue M

private theorem centralizer_of_exponential_closure {A : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [ChartedSpace A U] [IsManifold 𝓘(ℝ, A) ∞ U] [LieGroup 𝓘(ℝ, A) ∞ U]
    [CompactSpace U] [ConnectedSpace U]
    (hss : LieAlgebra.radical ℝ M = ⊥) (h : M)
    (hSmooth : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, End M) ∞ (Subgroup.subtype U : U → (End M)ˣ)) :
    letI := TangentLie.tangentLieRingValue (E := A) (G := U)
    letI := TangentLie.tangentLieAlgebraValue (E := A) (G := U)
    ∀ (e : GroupLieAlgebra 𝓘(ℝ, A) U ≃ₗ⁅ℝ⁆ M),
      (∀ v, adEnd (e v) =
        mfderiv 𝓘(ℝ, A) 𝓘(ℝ, End M) (fun b : U => (b.val : End M)) 1 v) →
    ∃ S : Subgroup U,
      (S : Set U) = closure (Set.range (fun t : ℝ =>
        Exponential.exp (E := A) (t • e.symm h))) ∧
      TorusDefs.IsTorusValue S ∧
      let C := Subgroup.centralizer (S : Set U)
      IsConnected (C : Set U) ∧
      (∀ b : U, b ∈ C ↔ b.val.val h = h) ∧
      (∀ v, v ∈ ClosedDirections.directionsValue (E := A) C ↔ ⁅e v, h⁆ = 0) ∧
      (∀ v : GroupLieAlgebra 𝓘(ℝ, A) U,
        (Exponential.exp (E := A) v).val.val = NormedSpace.exp (adEnd (e v))) ∧
      (∀ b : U, b ∈ C → ∃ v ∈ ClosedDirections.directionsValue (E := A) C,
        Exponential.exp (E := A) v = b) := by
  dsimp only
  letI : LieRing (GroupLieAlgebra 𝓘(ℝ, A) U) := TangentLie.tangentLieRingValue
  letI : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, A) U) := TangentLie.tangentLieAlgebraValue
  intro e he
  letI : IsTopologicalGroup U := topologicalGroup_of_lieGroup 𝓘(ℝ, A) ∞
  letI : T2Space (End M)ˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology (End M)ˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology U := inferInstanceAs
    (SecondCountableTopology ↥(U : Set (End M)ˣ))
  have hExp (v : GroupLieAlgebra 𝓘(ℝ, A) U) :
      (Exponential.exp (E := A) v).val.val = NormedSpace.exp (adEnd (e v)) :=
    (exp_val (Subgroup.subtype U) hSmooth v).trans (congrArg NormedSpace.exp (he v).symm)
  have hExpSmul (v : GroupLieAlgebra 𝓘(ℝ, A) U) (t : ℝ) :
      (Exponential.exp (E := A) (t • v)).val.val = NormedSpace.exp (show End M from t • adEnd (e v)) := by
    calc
      _ = NormedSpace.exp (adEnd (e (t • v))) := hExp (t • v)
      _ = NormedSpace.exp (adEnd (show M from t • e v)) :=
        congrArg (fun z : M => NormedSpace.exp (adEnd z)) (map_smul e t v)
      _ = _ := congrArg NormedSpace.exp ((adEnd (L := M)).map_smul t (e v))
  let X := e.symm h
  have hγ := Exponential.gamma_hasInitialVelocity X
  let f : Multiplicative ℝ →* U :=
    { toFun := fun t => Exponential.gamma X t.toAdd
      map_one' := hγ.2.1
      map_mul' := fun s t => hγ.2.2.1 s.toAdd t.toAdd }
  have hRange : (f.range : Set U) = Set.range (fun t : ℝ => Exponential.exp (E := A) (t • X)) := by
    rw [MonoidHom.coe_range]
    change Set.range (Exponential.gamma X) = _
    exact congrArg Set.range (funext (Exponential.gamma_eq_exp_smul X))
  have hRangeConnected : IsConnected (f.range : Set U) := by
    rw [MonoidHom.coe_range]
    exact isConnected_range (α := ℝ) (f := Exponential.gamma X) hγ.1.continuous
  have hComm : ∀ x y : f.range, x * y = y * x := by
    intro ⟨x, ⟨s, hs⟩⟩ ⟨y, ⟨t, ht⟩⟩
    apply Subtype.ext
    change x * y = y * x
    rw [← hs, ← ht, ← f.map_mul, ← f.map_mul, mul_comm s t]
  let S := f.range.topologicalClosure
  have hS : TorusDefs.IsTorusValue S := isTorus_topologicalClosure f.range hRangeConnected hComm
  have hSrange : (S : Set U) = closure (Set.range (fun t : ℝ =>
      Exponential.exp (E := A) (t • X))) := congrArg closure hRange
  let C := Subgroup.centralizer (S : Set U)
  have hC : IsConnected (C : Set U) := C05.torusCentralizer_connected (E := A) S hS
  -- Commuting with the dense one-parameter subgroup is equivalent to fixing its generator.
  have hStab (b : U) : b ∈ C ↔ b.val.val h = h := by
    have ht (t : ℝ) := hExpSmul X t
    simp only [X, LieEquiv.apply_symm_apply] at ht
    have hcomm (s : U) : Commute b s ↔ Commute b.val.val s.val.val :=
      ⟨fun hh => congrArg (fun z : U => z.val.val) hh.eq,
        fun hh => Subtype.ext (Units.ext hh.eq)⟩
    rw [← commutes_ad_iff_fixes hss,
      ← commutes_exp_iff]
    constructor
    · intro hb t
      rw [← ht t, ← hcomm]
      exact (Subgroup.mem_centralizer_iff.mp hb _ (by
        change Exponential.exp (E := A) (t • X) ∈ (S : Set U)
        rw [hSrange]
        exact subset_closure (mem_range_self t))).symm
    · intro hb
      apply Subgroup.mem_centralizer_iff.mpr
      intro s hs
      have hclosed : IsClosed {s : U | s * b = b * s} :=
        isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
      exact closure_minimal (by
        rintro _ ⟨t, rfl⟩
        have hbt := hb t
        rw [← ht t, ← hcomm] at hbt
        exact hbt.symm.eq) hclosed (hSrange ▸ hs)
  have hDirections (v : GroupLieAlgebra 𝓘(ℝ, A) U) :
      v ∈ ClosedDirections.directionsValue (E := A) C ↔ ⁅e v, h⁆ = 0 := by
    change (∀ t : ℝ, Exponential.exp (E := A) (t • v) ∈ C) ↔ _
    simp only [hStab, hExpSmul]
    exact exp_fixes_iff (adEnd (e v)) h
  refine ⟨S, hSrange, hS, hC, hStab, hDirections, hExp, ?_⟩
  intro b hb
  -- A torus containing both S and b provides a logarithm in the centralizer.
  obtain ⟨V, hV, hSV, hbV⟩ := torus_and_element_le_torus (E := A) S hS b hb
  have hVC : V ≤ C := torus_le_centralizer hV hSV
  obtain ⟨B, hB, _, hexp⟩ := torus_eq_exp_lieSubalgebra (E := A) V hV
  have hb' : b ∈ (V : Set U) := hbV
  rw [hexp] at hb'
  obtain ⟨v, hv, rfl⟩ := hb'
  have hvC : v ∈ ClosedDirections.directionsValue (E := A) C := by
    rw [hB] at hv
    exact fun t => hVC (hv t)
  exact ⟨v, hvC, rfl⟩

end Exponential

open Specs.GeoEleven.D01.RegularCentralizer

theorem regularCentralizer : RegularCentralizerType.{u} := by
  intro L _ _ _ d a ha H hH
  let M := ↥(formValue d)
  letI : FiniteDimensional ℝ M := Specs.GeoEleven.D01.RestrictedCompactForm.formFinite d
  letI : NormedAddCommGroup M := coordinateNorm M
  letI : NormedSpace ℝ M := coordinateNormedSpace M
  let U := identityComponentValue M
  let h : M := ⟨Complex.I ⊗ₜ[ℝ] (H : L),
    (RestrictedCompactForm.mem_form d _).mpr
      ⟨0, ⟨H, ha.1 H.prop⟩, by simp⟩⟩
  have hh : (h : space L) = Complex.I ⊗ₜ[ℝ] (H : L) := rfl
  obtain ⟨hCompact, hConnected, A, c, m, g, hEmb, e, he⟩ :=
    RestrictedCompactForm.compactGroup d
  letI : ChartedSpace A U := c
  letI : IsManifold 𝓘(ℝ, A) ∞ U := m
  letI : LieGroup 𝓘(ℝ, A) ∞ U := g
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hCompact
  letI : ConnectedSpace U := hConnected
  letI : LieRing (GroupLieAlgebra 𝓘(ℝ, A) U) := TangentLie.tangentLieRingValue
  letI : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, A) U) := TangentLie.tangentLieAlgebraValue
  obtain ⟨S, hSrange, hS, hC, hStab, hDirections, hExp, hSurj⟩ :=
    centralizer_of_exponential_closure (M := M) (A := A)
      (RestrictedCompactForm.negativeKilling d).2 h hEmb.1.1 e he
  have hCoords := compact_centralizer_coordinates d a ha H hH h hh
  refine ⟨h, hh, A, c, m, g, hEmb, e, he, S, hSrange, hS, hC, hStab, hDirections,
    hCoords, ?_⟩
  intro b hb y hy
  obtain ⟨Y, hY⟩ := hy
  obtain ⟨v, hvC, rfl⟩ := hSurj b hb
  obtain ⟨x, w, hw⟩ := (hCoords (e v)).mp ((hDirections v).mp hvC)
  have hz : ⁅e v, y⁆ = 0 := Subtype.ext
    ((bracket_compact_coordinates _ _ _ _ _ hw hY).mpr
      ⟨(joint_zero_iff a x).mp x.prop.2 Y, ha.2.1 w w.prop Y Y.prop⟩)
  exact (DFunLike.congr_fun (hExp v) y).trans (exp_fixes_of_apply_eq_zero (adEnd (e v)) y hz)

end GeoEleven.D01.RegularCentralizer
