import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.RepresentationDifferential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LinearExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.IntegrateModule

open scoped ContDiff Manifold TensorProduct Specs.GeoEleven.MatrixGL

noncomputable section

namespace GeoEleven.D03.IntegrateModule

open _root_.Specs.GeoEleven.D03.IntegrateModule

open _root_.Specs.GeoEleven.D03.RepresentationDifferential
  (toGL IsSmooth realDifferential complexDifferential)

attribute [local instance] LieRing.ofAssociativeRing

private theorem exp_apply_of_eigenvector
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : V →L[ℂ] V) (v : V) (z : ℂ) (hv : A v = z • v) :
    NormedSpace.exp A v = Complex.exp z • v := by
  have hp (k : ℕ) : (A ^ k) v = z ^ k • v := by
    induction k with
    | zero => simp
    | succ k hk =>
        rw [pow_succ', mul_apply_eq_comp, hk, map_smul, hv, smul_smul,
          pow_succ]
  let eval : (V →L[ℂ] V) →L[ℝ] V := (ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ
  let scale : ℂ →L[ℝ] V := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  have ha := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL eval
  have hz := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) z).mapL scale
  have hterm (k : ℕ) :
      eval (((k.factorial : ℝ)⁻¹) • A ^ k) = scale (((k.factorial : ℝ)⁻¹) • z ^ k) := by
    rw [map_smul, map_smul]
    exact congrArg (((k.factorial : ℝ)⁻¹) • ·) (hp k)
  change HasSum _ (NormedSpace.exp A v) at ha
  change HasSum _ (NormedSpace.exp z • v) at hz
  rw [Complex.exp_eq_exp_ℂ]
  have ha' : HasSum (fun k : ℕ => scale (((k.factorial : ℝ)⁻¹) • z ^ k))
      (NormedSpace.exp A v) := by simpa only [hterm] using ha
  exact ha'.unique hz

set_option backward.isDefEq.respectTransparency false in
theorem integrateNormedModule : integrateNormedModuleType := by
  intro E G L V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mark
  let I := 𝓘(ℝ, E)
  let R := V →L[ℂ] V
  let J := 𝓘(ℝ, R)
  let : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let : LieGroup J (minSmoothness ℝ 3) Rˣ := LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨geometry, _, finite, t2, secondCountable⟩ := MatrixGL.endGLGeometry ℂ V
  let : FiniteDimensional ℝ R := finite
  let : T2Space Rˣ := t2
  let : SecondCountableTopology Rˣ := secondCountable
  obtain ⟨e, he⟩ := geometry.2.2.2.2
  let alg : Module.End ℂ V ≃ₐ[ℂ] R := MatrixGL.endToContinuous
  let action := LieModule.toEnd ℂ (Complexification L) V
  let incl := (Complexification.ofReal L).comp mark.toLieHom
  let B : GroupLieAlgebra I G →ₗ⁅ℝ⁆ R :=
    { (alg.toLinearEquiv.restrictScalars ℝ).toLinearMap.comp
        ((action.toLinearMap.restrictScalars ℝ).comp incl.toLinearMap) with
      map_lie' := by
        intro x y
        change alg (action (incl ⁅x, y⁆)) = ⁅alg (action (incl x)), alg (action (incl y))⁆
        rw [incl.map_lie, action.map_lie]
        exact alg.toLieEquiv.map_lie _ _ }
  let D := e.symm.toLieHom.comp B
  obtain ⟨f, hfD, _, huniq⟩ :=
    LieII.existsUnique_integratingHom (E := E) (G := G) (F := R) (H := Rˣ) D
  let ρ : Representation ℂ G V :=
    alg.symm.toAlgHom.toMonoidHom.comp ((Units.coeHom R).comp f.val)
  have hρGL : toGL ρ = f.val := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    change alg (alg.symm (f.val g : R)) = (f.val g : R)
    exact alg.apply_symm_apply _
  have derivative (σ : Representation ℂ G V) (hσ : IsSmooth (E := E) σ)
      (x : GroupLieAlgebra I G) :
      realDifferential (E := E) σ x =
        alg.symm (e (groupHomDifferential (E := E) (F := R) (toGL σ) x)) := by
    change alg.symm (mfderiv I J (Units.val ∘ (toGL σ : G →* Rˣ)) (1 : G) x) = _
    congr 1
    rw [he, groupHomDifferential_apply]
    exact mfderiv_comp_apply_of_eq 1
      (geometry.2.1.mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp)) (toGL σ).map_one x
  have hρ : IsSmooth (E := E) ρ := by
    unfold IsSmooth
    rw [hρGL]
    exact f.property
  have hreal (x : GroupLieAlgebra I G) :
      realDifferential (E := E) ρ x = action (incl x) := by
    rw [derivative ρ hρ, hρGL]
    change alg.symm (e (Specs.GeoEleven.LieGroups.groupHomDifferentialValue f.val x)) = _
    rw [hfD]
    change alg.symm (e (e.symm (alg (action (incl x))))) = _
    rw [LieEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
  have hcomplex (a : Complexification (GroupLieAlgebra I G)) :
      complexDifferential (E := E) ρ a = action (Specs.GeoEleven.C05.ComplexLieBaseChange.mapEquiv mark a) := by
    induction a using TensorProduct.inductionOn with
    | tmul z x =>
        rw [RepresentationDifferential.complexDifferential_tmul, hreal]
        change z • action (incl x) = action (z ⊗ₜ[ℝ] mark x)
        rw [← map_smul]
        congr 1
        change z • ((1 : ℂ) ⊗ₜ[ℝ] mark x) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  refine ⟨ρ, ⟨hρ, fun a v => congrArg (fun T : Module.End ℂ V => T v) (hcomplex a)⟩, ?_, ?_⟩
  · intro σ hσ
    have hσreal (x : GroupLieAlgebra I G) :
        realDifferential (E := E) σ x = action (incl x) := by
      ext v
      have h := hσ.2 ((1 : ℂ) ⊗ₜ[ℝ] x) v
      rwa [RepresentationDifferential.complexDifferential_tmul, one_smul] at h
    let u : SmoothGroupHom (E := E) (F := R) G Rˣ := ⟨toGL σ, hσ.1⟩
    have hu : u = f := huniq u fun x => by
      change groupHomDifferential (E := E) (F := R) (toGL σ) x = D x
      apply e.injective
      have h := (derivative σ hσ.1 x).symm.trans (hσreal x)
      change e (groupHomDifferential (E := E) (F := R) (toGL σ) x) =
        e (e.symm (alg (action (incl x))))
      rw [LieEquiv.apply_symm_apply, ← h, AlgEquiv.apply_symm_apply]
    have hgl : toGL σ = f.val := congrArg Subtype.val hu
    ext g v
    have hg := congrArg (fun p : G →* Rˣ => (p g : R)) (hgl.trans hρGL.symm)
    exact congrArg (fun T : Module.End ℂ V => T v) (alg.injective hg)
  · intro X v z hv
    let x : GroupLieAlgebra I G := mark.symm X
    have hexp := Exponential.map_exp f.val f.property x
    rw [hfD x] at hexp
    have hval := (congrArg (fun p : Rˣ => (p : R)) hexp).trans (LinearExp.unitsExp (D x))
    rw [← he] at hval
    change (f.val (Exponential.exp x) : R) = NormedSpace.exp (e (e.symm (alg (action (incl x))))) at hval
    rw [LieEquiv.apply_symm_apply] at hval
    have heigen : alg (action (incl x)) v = z • v := by
      change ⁅((1 : ℂ) ⊗ₜ[ℝ] mark x : Complexification L), v⁆ = z • v
      rw [show mark x = X from mark.apply_symm_apply X]
      exact hv
    change alg.symm (f.val (Exponential.exp x) : R) v = _
    rw [hval]
    exact exp_apply_of_eigenvector _ v z heigen

set_option backward.isDefEq.respectTransparency false in
theorem integrateModule : integrateModuleType := by
  intro E G L V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mark
  dsimp only
  let b := Module.finBasis ℂ V
  let := Specs.GeoEleven.MatrixGL.basisNormValue b
  let := Specs.GeoEleven.MatrixGL.basisNormedSpaceValue b
  exact integrateNormedModule mark

end GeoEleven.D03.IntegrateModule
