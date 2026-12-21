import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedCompactForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ComplexLieBaseChange

open scoped TensorProduct ContDiff Manifold
open Set Topology
open LieAlgebrasAndRepresentations.RealForms
open Specs.GeoEleven
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01.CartanData
open Specs.GeoEleven.D01.RestrictedCompactForm
open Specs.GeoEleven.C05.Complexification (space)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)

noncomputable section

namespace GeoEleven.D01.RestrictedCompactForm

universe u v

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

abbrev form : formType.{u} := formValue

section Algebra

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] (d : Data L)

private theorem twisted_tmul (a : ℂ) (x : L) :
    twistedMap d (a ⊗ₜ[ℝ] x) = star a ⊗ₜ[ℝ] d.theta x := rfl

private theorem twisted_parts (z : space L) :
    twistedMap d z =
      (1 : ℂ) ⊗ₜ[ℝ] d.theta (tensorRe L z) - Complex.I ⊗ₜ[ℝ] d.theta (tensorIm L z) := by
  conv_lhs => rw [← tensor_decomposition L z]
  rw [map_add, twisted_tmul, twisted_tmul, Complex.star_def, Complex.conj_I,
      map_one, TensorProduct.neg_tmul, sub_eq_add_neg]

theorem mem_form : memFormType.{u} := by
  intro L _ _ d z
  change twistedMap d z = z ↔ _
  constructor
  · intro hz
    have hr := congrArg (tensorRe L) ((twisted_parts d z).symm.trans hz)
    have hi := congrArg (tensorIm L) ((twisted_parts d z).symm.trans hz)
    simp only [map_sub, tensorRe_tmul, Complex.one_re, one_smul, Complex.I_re, zero_smul,
      sub_zero] at hr
    simp only [map_sub, tensorIm_tmul, Complex.one_im, zero_smul, Complex.I_im, one_smul,
      zero_sub, neg_eq_iff_eq_neg] at hi
    exact ⟨⟨_, (CartanAlgebra.mem_k_iff d).mpr hr⟩,
      ⟨_, (CartanAlgebra.mem_p_iff d).mpr hi⟩, (tensor_decomposition L z).symm⟩
  · rintro ⟨x, y, rfl⟩
    rw [map_add, twisted_tmul, twisted_tmul,
      (CartanAlgebra.mem_k_iff d).mp x.prop, (CartanAlgebra.mem_p_iff d).mp y.prop]
    simp [Complex.conj_I, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

theorem coordinates_injective : coordinatesInjectiveType.{u} := by
  intro L _ _ d x y h
  apply Prod.ext
  · apply Subtype.ext
    simpa only [map_add, tensorRe_tmul, Complex.one_re, one_smul, Complex.I_re,
      zero_smul, add_zero] using congrArg (tensorRe L) h
  · apply Subtype.ext
    simpa only [map_add, tensorIm_tmul, Complex.one_im, zero_smul, Complex.I_im,
      one_smul, zero_add] using congrArg (tensorIm L) h

private def twistedConjugation : Conjugation (space L) where
  map := twistedMap d
  antilinear a z := by
    change map d.theta.toLieHom (GeoEleven.Complexification.conjugation L (a • z)) =
      star a • map d.theta.toLieHom (GeoEleven.Complexification.conjugation L z)
    rw [GeoEleven.Complexification.conjugation_smul, map_smul]
    rfl
  involutive z := by
    induction z using TensorProduct.inductionOn with
    | tmul a x => rw [twisted_tmul, twisted_tmul, star_star, d.involutive x]
    | add x y hx hy => simp only [map_add, hx, hy]

theorem isRealForm : realFormType.{u} := by
  intro L _ _ d
  exact fixed_isRealForm (twistedConjugation d)

section Finite

variable [FiniteDimensional ℝ L]

private theorem killing_cast (x : formValue d) :
    (↑(killingForm ℝ (formValue d) x x) : ℂ) =
      killingForm ℂ (space L) (x : space L) (x : space L) := by
  obtain ⟨e, he⟩ := GeoEleven.Complexification.fixedComplexification (twistedConjugation d)
  have h := LieAlgebra.killingForm_of_equiv_apply e ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] x)
  simp only [he, one_smul] at h
  have hb := GeoEleven.Complexification.killingForm_baseChange (↥(formValue d))
  change killingForm ℂ (space (formValue d)) = (killingForm ℝ (formValue d)).baseChange ℂ at hb
  change killingForm ℂ (space L) (x : space L) (x : space L) =
    killingForm ℂ (space (formValue d)) ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] x) at h
  rw [hb, LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one] at h
  exact h.symm

theorem negativeKilling : negativeKillingType.{u} := by
  intro L _ _ _ d
  have hn (z : formValue d) (hz : z ≠ 0) : killingForm ℝ (formValue d) z z < 0 := by
    obtain ⟨x, y, hxy⟩ := (mem_form d (z : space L)).mp z.prop
    have h := killing_cast d z
    have hb := GeoEleven.Complexification.killingForm_baseChange L
    change killingForm ℂ (space L) = (killingForm ℝ L).baseChange ℂ at hb
    rw [hb, hxy] at h
    have horth := CartanAlgebra.killing_orthogonal d x.prop y.prop
    change killingForm ℝ L x y = 0 at horth
    have horth' : killingForm ℝ L y x = 0 :=
      (LieModule.traceForm_comm ℝ L L y x).trans horth
    simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul,
      horth, horth', zero_smul, add_zero, zero_add, one_mul, Complex.I_mul_I,
      Complex.real_smul, mul_one, mul_neg] at h
    rw [← sub_eq_add_neg, ← Complex.ofReal_sub] at h
    have heq := Complex.ofReal_injective h
    have hx : (x : L) = 0 ∨ killingForm ℝ L x x < 0 := by
      by_cases hx : (x : L) = 0
      · exact Or.inl hx
      · exact Or.inr (CartanAlgebra.killing_negative_on_k d x.prop hx)
    have hy : (y : L) = 0 ∨ 0 < killingForm ℝ L y y := by
      by_cases hy : (y : L) = 0
      · exact Or.inl hy
      · exact Or.inr (CartanAlgebra.killing_positive_on_p d y.prop hy)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exfalso
      apply hz
      apply Subtype.ext
      simpa [hx, hy] using hxy
    · rw [heq]
      simp [hx, hy]
    · rw [heq]
      simpa [hy] using hx
    · linarith
  refine ⟨hn, (GeoEleven.D02.SemisimpleAlgebra.semisimple_iff_killingForm_nondegenerate
    ℝ (formValue d)).mpr ?_⟩
  have hleft : ∀ z : formValue d, (∀ w, killingForm ℝ (formValue d) z w = 0) → z = 0 := by
    intro z hz
    by_contra hne
    exact (ne_of_lt (hn z hne)) (hz z)
  exact ⟨hleft, fun z hz => hleft z (fun w =>
    (LieModule.traceForm_comm ℝ (formValue d) (formValue d) z w).trans (hz w))⟩

end Finite
end Algebra

private theorem identityComponent_connected
    (M : Type u) [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M] :
    ConnectedSpace (identityComponentValue M) := by
  let B := automorphismsValue M
  let U := identityComponentValue M
  change ConnectedSpace ↥U
  apply Subtype.connectedSpace
  have heq : (U : Set (End M)ˣ) = (Subtype.val : B → (End M)ˣ) '' connectedComponent (1 : B) :=
    rfl
  rw [heq]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

theorem compactGroup : compactGroupType.{u} := by
  intro L _ _ _ d
  let M := ↥(formValue d)
  letI : NormedAddCommGroup M := coordinateNorm M
  letI : NormedSpace ℝ M := coordinateNormedSpace M
  letI : MetricSpace M := (coordinateNorm M).toMetricSpace
  letI : TopologicalSpace M := (coordinateNorm M).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : T2Space M := inferInstance
  let U := identityComponentValue M
  obtain ⟨hn, hss⟩ := negativeKilling d
  -- The identity is a Cartan involution for a negative definite Killing form.
  let d' : Data M :=
    { radical_eq_bot := hss
      theta := LieEquiv.refl
      involutive := fun _ => rfl
      positive := fun x hx => neg_pos.mpr (hn x hx) }
  have hu : Specs.GeoEleven.D01.AdjointPolar.thetaUnit d' = 1 := by
    apply Units.ext
    exact DFunLike.ext _ _ (fun _ : M => rfl)
  have hsub : Specs.GeoEleven.D01.AdjointPolar.compactSubgroupValue d' = U := by
    unfold Specs.GeoEleven.D01.AdjointPolar.compactSubgroupValue
    rw [hu]
    exact inf_eq_left.mpr (fun q _ => Subgroup.mem_centralizer_iff.mpr (by simp))
  have hc := (GeoEleven.D01.AdjointPolar.compactAndFixed d').1
  rw [hsub] at hc
  refine ⟨hc, identityComponent_connected M, ?_⟩
  obtain ⟨A, c, m, g, hemb, e, he⟩ :=
    (GeoEleven.AutomorphismLie.automorphismLieGroups (L := M)).2
  have had (D : LieDerivation ℝ M M) : ∃! x : M, LieDerivation.ad ℝ M x = D :=
    GeoEleven.D02.SemisimpleAlgebra.derivation_inner_unique ℝ M hss D
  let j := LieEquiv.ofBijective (LieDerivation.ad ℝ M)
    ⟨fun x y h => by
        obtain ⟨z, _, hz⟩ := had (LieDerivation.ad ℝ M y)
        exact (hz x h).trans (hz y rfl).symm,
      fun D => (had D).exists⟩
  refine ⟨A, c, m, g, hemb, e.trans j.symm, ?_⟩
  intro v
  change Specs.GeoEleven.D01.AdjointPolar.adEnd (j.symm (e v)) = _
  rw [← he v]
  have hj : LieDerivation.ad ℝ M (j.symm (e v)) = e v := j.apply_symm_apply _
  exact congrArg LinearMap.toContinuousLinearMap
    ((LieDerivation.coe_ad_apply_eq_ad_apply (R := ℝ) (j.symm (e v))).symm.trans
      (congrArg LieDerivation.toLinearMap hj))

private theorem map_preserves_form {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (d : Data L) (f : L →ₗ⁅ℝ⁆ L) (hf : ∀ x, d.theta (f x) = f (d.theta x))
    (z : formValue d) : map f (z : space L) ∈ formValue d := by
  obtain ⟨x, y, h⟩ := (mem_form d (z : space L)).mp z.prop
  have hx : f x ∈ kValue L d := (CartanAlgebra.mem_k_iff d).mpr <| by
    rw [hf, (CartanAlgebra.mem_k_iff d).mp x.prop]
  have hy : f y ∈ pValue L d := (CartanAlgebra.mem_p_iff d).mpr <| by
    rw [hf, (CartanAlgebra.mem_p_iff d).mp y.prop, map_neg]
  apply (mem_form d _).mpr
  exact ⟨⟨_, hx⟩, ⟨_, hy⟩, by rw [h, map_add]; rfl⟩

set_option maxHeartbeats 1000000 in
theorem restriction : restrictionType.{u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hZ a ha
  let j₀ : E ≃ₗ[ℝ] L := (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).symm.toLinearEquiv
  letI : TopologicalSpace L := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let M := ↥(formValue d)
  letI : NormedAddCommGroup M := coordinateNorm M
  letI : NormedSpace ℝ M := coordinateNormedSpace M
  letI : MetricSpace M := (coordinateNorm M).toMetricSpace
  letI : TopologicalSpace M := (coordinateNorm M).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : T2Space M := inferInstance
  let B := automorphismsValue M
  let U := identityComponentValue M
  let K := (Specs.GeoEleven.D01.AdjointPolar.compactSubgroupValue d).comap ((automorphismsValue L).subtype.comp a)
  change ∃ r : K →* U, Continuous r ∧ ∀ (k : K) (x : M),
    ((r k).val.val x : space L) = map (lieOfUnit (a k.val)) (x : space L)
  obtain ⟨a₀, ha₀, _, hK, _, _, _⟩ :=
    GeoEleven.D01.CartanPolar.cartanPolar (E := E) (G := G) d hZ
  have heq : (identityComponentValue L).subtype.comp a₀ = (automorphismsValue L).subtype.comp a := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact DFunLike.ext _ _ (fun x : L => (ha₀ g x).trans (ha g x).symm)
  have hK_eq : (Specs.GeoEleven.D01.AdjointPolar.compactSubgroupValue d).comap
      ((identityComponentValue L).subtype.comp a₀) = K := by rw [heq]
  letI : ConnectedSpace K := hK_eq ▸ hK
  have hθ (k : K) (x : L) :
      d.theta (lieOfUnit (a k.val) x) = lieOfUnit (a k.val) (d.theta x) := by
    have hk : (a k.val).val ∈ Specs.GeoEleven.D01.AdjointPolar.compactSubgroupValue d := k.prop
    have h := Subgroup.mem_centralizer_iff.mp hk.2
      (Specs.GeoEleven.D01.AdjointPolar.thetaUnit d) (mem_singleton _)
    exact congrArg (fun q : (End L)ˣ => q.val x) h
  let T (k : K) : M →ₗ⁅ℝ⁆ M :=
    let F := map (lieOfUnit (a k.val))
    { toFun := fun x => ⟨F (x : space L), map_preserves_form d _ (hθ k) x⟩
      map_add' := by intro x y; apply Subtype.ext; exact map_add F _ _
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact (F.toLinearMap.restrictScalars ℝ).map_smul r (x : space L)
      map_lie' := by intro x y; apply Subtype.ext; exact F.map_lie _ _ }
  let b : K →* End M :=
    { toFun := fun k => (T k).toLinearMap.toContinuousLinearMap
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        apply Subtype.ext
        change map (lieOfUnit (a ((1 : K) : G))) (x : space L) = (x : space L)
        have h : lieOfUnit (a ((1 : K) : G)) = LieHom.id := by
          rw [show ((1 : K) : G) = 1 from rfl, map_one]
          rfl
        rw [h]
        exact DFunLike.congr_fun GeoEleven.Complexification.map_id _
      map_mul' := by
        intro k l
        apply ContinuousLinearMap.ext
        intro x
        apply Subtype.ext
        change map (lieOfUnit (a ((k * l : K) : G))) (x : space L) =
          map (lieOfUnit (a k.val)) (map (lieOfUnit (a l.val)) (x : space L))
        have h : lieOfUnit (a ((k * l : K) : G)) =
            (lieOfUnit (a k.val)).comp (lieOfUnit (a l.val)) := by
          rw [show ((k * l : K) : G) = k.val * l.val from rfl, map_mul]
          rfl
        rw [h]
        exact DFunLike.congr_fun (GeoEleven.Complexification.map_comp _ _) _ }
  let c : K →* B := b.toHomUnits.codRestrict B (fun k x y => (T k).map_lie x y)
  have hb : Continuous b := by
    apply continuous_clm_apply.mpr
    intro z
    obtain ⟨x, y, hxy⟩ := (mem_form d (z : space L)).mp z.prop
    -- A linear left inverse of the inclusion reads the ambient formula in M.
    let ι : M →ₗ[ℝ] space L := (formValue d).toSubmodule.subtype
    obtain ⟨p, hp⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    let px : L →L[ℝ] M := (p.comp (TensorProduct.mk ℝ ℂ L 1)).toContinuousLinearMap
    let py : L →L[ℝ] M := (p.comp (TensorProduct.mk ℝ ℂ L Complex.I)).toContinuousLinearMap
    let j : E ≃L[ℝ] L := j₀.toContinuousLinearEquiv
    have hEval (v : L) : Continuous (fun k : K => lieOfUnit (a k.val) v) := by
      have hA := (GeoEleven.contMDiff_adjointLinear (E := E) (G := G)).continuous
      have h := (ContinuousLinearMap.apply ℝ E (show E from v)).continuous.comp
        (hA.comp (continuous_subtype_val : Continuous (Subtype.val : K → G)))
      have he (k : K) : lieOfUnit (a k.val) v =
          j (GeoEleven.adjointLinear (E := E) k.val (show E from v)) := ha k.val v
      simp only [he]
      exact j.continuous.comp h
    have h := (px.continuous.comp (hEval x)).add (py.continuous.comp (hEval y))
    convert h using 1
    funext k
    change T k z = p ((1 : ℂ) ⊗ₜ[ℝ] lieOfUnit (a k.val) x) +
      p (Complex.I ⊗ₜ[ℝ] lieOfUnit (a k.val) y)
    rw [← map_add]
    calc
      T k z = p ((T k z : M) : space L) := (LinearMap.ext_iff.mp hp (T k z)).symm
      _ = _ := by
        congr 1
        change map (lieOfUnit (a k.val)) (z : space L) = _
        rw [hxy, map_add]
        rfl
  have hbu : Continuous (b.toHomUnits : K → (End M)ˣ) :=
    Units.continuous_iff.mpr ⟨hb, hb.comp continuous_inv⟩
  have hc : Continuous c := hbu.subtype_mk _
  have hU (k : K) : (c k).val ∈ U := by
    have hone : (1 : B) ∈ range c := ⟨1, c.map_one⟩
    have h := (isPreconnected_range hc).subset_connectedComponent hone (mem_range_self k)
    exact ⟨c k, h, rfl⟩
  let r := (B.subtype.comp c).codRestrict U hU
  exact ⟨r, (continuous_subtype_val.comp hc).subtype_mk _, fun _ _ => rfl⟩

end GeoEleven.D01.RestrictedCompactForm
