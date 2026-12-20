import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalCutoffSimplexPeriod
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntegrationCochainMap
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesLocalTransport
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamCoverExactSequence
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.DiagonalCutoffSimplexPeriod

open Set Bundle TopologicalSpace Module
open SmoothManifolds (ModelKind)
open SmoothManifolds.BundleOperationsData SmoothManifolds.FormPullbackData
  SmoothManifolds.ExteriorData
open P202.ConnectionData P202.MetricData P202.ExponentialData
open _root_.Specs.Geo06.FormPullback (smoothPullbackValue)
open _root_.Specs.Geo06.TangentDifferential (differentialValue)
open private smooth_comp from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
open private smoothPullback_comp smoothPullback_congr from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesLocalTransport
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData
open SmoothManifolds.CornerData (simplexBarycentric simplexSet)
open SmoothManifolds.SmoothSingularData (SingularSimplex Simplex face)
open SmoothManifolds.IntegrationCochainData SmoothManifolds.SimplexPullbackIntegral
open scoped BigOperators
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.AngularPeriod
open Specs.Geo0702.Euler.DiagonalTubeTransfer (radius)
open Specs.Geo0702.Euler.DiagonalCutoffSimplexPeriod
open _root_.Specs.Geo06.DifferentialForms (scalarEquivValue)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- A degree-zero wedge is pointwise multiplication by the intrinsic scalar. -/
private theorem scalar_wedge_at {a : ModelKind} {A : SmoothManifold n a M}
    {k : ℕ} (ρ : smoothFormValue A 0) (ψ : smoothFormValue A k) (x : M) :
    (cast (congrArg (smoothFormValue A) (Nat.zero_add k)) (wedgeValue ρ ψ)).val x =
      (_root_.Specs.Geo06.DifferentialForms.scalarEquivValue A ρ.val x) • ψ.val x := by
  let V := Module.Dual ℝ (TangentSpace A x)
  let t := exteriorPower.zeroEquiv ℝ V (ρ.val x)
  have hρ : ρ.val x = (exteriorPower.zeroEquiv ℝ V).symm t :=
    ((exteriorPower.zeroEquiv ℝ V).symm_apply_apply (ρ.val x)).symm
  have hcast {i j : ℕ} (h : i = j) (ω : smoothFormValue A i) :
      ((cast (congrArg (smoothFormValue A) h) ω).val x).val = (ω.val x).val := by
    cases h
    rfl
  apply Subtype.ext
  rw [hcast (Nat.zero_add k)]
  change ((SmoothManifolds.ExteriorData.wedge (V := TangentSpace A x) (ρ.val x) (ψ.val x) :
    SmoothManifolds.ExteriorData.Fiber (TangentSpace A x) (0+k)) : ExteriorAlgebra ℝ V) =
      (t • ψ.val x : SmoothManifolds.ExteriorData.Fiber (TangentSpace A x) k).val
  rw [hρ]
  simp [SmoothManifolds.ExteriorData.wedge, exteriorPower.wedge, exteriorPower.zeroEquiv_symm_apply,
    ExteriorAlgebra.ιMulti, Algebra.smul_def]

/-- A simplex integral only uses values of the form on the simplex image. -/
private theorem simplex_integral_congr_image {q : ℕ} {a : ModelKind}
    {A : SmoothManifold n a M} (σ : SingularSimplex A q) {ω η : Field A q}
    (heq : ∀ z, ω (σ.val z) = η (σ.val z)) :
    simplexIntegral A (cotangentValue A) ω σ =
      simplexIntegral A (cotangentValue A) η σ := by
  unfold simplexIntegral
  congr 1
  funext z
  by_cases hz : z ∈ simplexSet q
  · simp only [ambientPullbackCoefficient, hz, dite_true, pullbackCoefficient, heq]
  · simp only [ambientPullbackCoefficient, hz, dite_false]

/-- Stokes with a primitive specified on the ordered faces through a smooth map. -/
private theorem simplex_stokes_face_values {q d : ℕ} {a b : ModelKind}
    {N : Type u} [TopologicalSpace N]
    {A : SmoothManifold n a M} {B : SmoothManifold d b N}
    {f : N → M} (hf : IsSmoothMap B A f)
    (σ : SingularSimplex A (q+1)) (τ : Fin (q+2) → SingularSimplex B q)
    (hτ : ∀ j, f ∘ (τ j).val = σ.val ∘ face j)
    (γ : smoothFormValue A q) (ψ : smoothFormValue B q)
    (hψ : ∀ j z, smoothPullbackValue B A f hf γ.val ((τ j).val z) = ψ.val ((τ j).val z))
    (hmass : ∑ j : Fin (q+2), (-1 : ℝ)^j.val *
      simplexIntegral B (cotangentValue B) ψ.val (τ j) = 1) :
    simplexIntegral A (cotangentValue A) ((exteriorDerivativeValue A q) γ).val σ = 1 := by
  obtain ⟨τ', hτ', hd⟩ := Geo06.IntegrationCochainMap.simplex_stokes A (cotangentValue A)
    (formBundleValue A) (canonicalCalculusValue A).val γ σ
  have hside (j : Fin (q+2)) : simplexIntegral A (cotangentValue A) γ.val (τ' j) =
      simplexIntegral B (cotangentValue B) ψ.val (τ j) := by
    have hσ : SmoothManifolds.SmoothSingularData.SimplexSmooth A (f ∘ (τ j).val) :=
      (hτ j).symm ▸ hτ' j ▸ (τ' j).property
    have h' : (⟨f ∘ (τ j).val, hσ⟩ : SingularSimplex A q) = τ' j :=
      Subtype.ext ((hτ j).trans (hτ' j).symm)
    have hnat := SmoothManifolds.SimplexPullbackIntegral.simplexIntegral_postcompose
      (C := cotangentValue B) A (cotangentValue A) (τ j) f hf (differentialValue B A f hf)
      (Geo06.TangentDifferential.differential_spec B A f hf) hσ γ.val
    rw [h'] at hnat
    exact hnat.symm.trans (simplex_integral_congr_image (τ j) (hψ j))
  change simplexIntegral A (cotangentValue A) ((exteriorDerivativeValue A q) γ).val σ = _ at hd
  rw [hd]
  simpa only [hside] using hmass

section Primitive

open SmoothManifolds.MayerVietorisData
open _root_.Geo06.DeRhamCoverExactSequence (openFieldEquiv)
open private openFieldEquiv_smooth_reflect openFieldEquiv_apply inclusionDifferential_bijective inclusionDifferential
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamCoverExactSequence
open _root_.Specs.Geo06.DifferentialForms (scalarEquivValue)

variable {a : ModelKind} {B : SmoothManifold n a M}

private abbrev openDomain (W : Opens M) :=
  frameDomainValue B W W.isOpen

private abbrev restrictForm (W : Opens M) {k : ℕ} (α : smoothFormValue B k) :=
  (pullbackValue (S := (openDomain (B := B) W).manifold) (T := B)
    Subtype.val (openDomain (B := B) W).smooth_inclusion k).toFun α

private theorem restrictForm_field (W : Opens M) {k : ℕ} (α : smoothFormValue B k) :
    (restrictForm W α).val =
      openFieldEquiv (openDomain (B := B) W) (cotangentValue B)
        (cotangentValue (openDomain (B := B) W).manifold) k (fun x => α.val x.val) := by
  funext x
  let R := openDomain (B := B) W
  exact (openFieldEquiv_apply R (cotangentValue B) (cotangentValue R.manifold)
    k (fun z : W => α.val z.val) x).symm

private theorem restrictForm_ext (Q : OpenCover M) {k : ℕ}
    (α β : smoothFormValue B k)
    (hU : restrictForm Q.U α = restrictForm Q.U β)
    (hV : restrictForm Q.V α = restrictForm Q.V β) : α = β := by
  have localEq (W : Opens M) (h : restrictForm W α = restrictForm W β) (x : W) :
      α.val x.val = β.val x.val := by
    have h' := congrArg Subtype.val h
    rw [restrictForm_field, restrictForm_field] at h'
    exact congrFun ((openFieldEquiv _ _ _ k).injective h') x
  apply Subtype.ext
  funext x
  rcases Q.cover x with hx | hx
  · exact localEq Q.U hU ⟨x,hx⟩
  · exact localEq Q.V hV ⟨x,hx⟩

private theorem extend_primitive (Q : OpenCover M) {k : ℕ}
    (ψ : smoothFormValue (openDomain (B := B) Q.U).manifold k)
    (hψ : ∀ x : Q.U, x.val ∈ Q.V → ψ.val x = 0) :
    ∃ γ : smoothFormValue B k, restrictForm Q.U γ = ψ ∧ restrictForm Q.V γ = 0 := by
  let R := openDomain (B := B) Q.U
  let E := openFieldEquiv R (cotangentValue B) (cotangentValue R.manifold) k
  let ψ' := E.symm ψ.val
  have hs : IsRestrictedForm (formBundleValue B k) Q.U ψ' := by
    apply openFieldEquiv_smooth_reflect (E := formBundleValue R.manifold) R k
    change IsForm (formBundleValue R.manifold k) (E (E.symm ψ.val))
    rw [LinearEquiv.apply_symm_apply]
    exact ((canonicalCalculusValue R.manifold).val.mem_forms k ψ.val).mp ψ.property
  have hz : IsRestrictedForm (formBundleValue B k) Q.V (0 : RestrictedField B Q.V k) := by
    let V := openDomain (B := B) Q.V
    apply openFieldEquiv_smooth_reflect (E := formBundleValue V.manifold) V k
    rw [map_zero]
    exact ((canonicalCalculusValue V.manifold).val.mem_forms k 0).mp
      (0 : smoothFormValue V.manifold k).property
  have hUV (x : M) (hu : x ∈ Q.U) (hv : x ∈ Q.V) :
      ψ' ⟨x,hu⟩ = (0 : RestrictedField B Q.V k) ⟨x,hv⟩ := by
    let t : Q.U := ⟨x,hu⟩
    have h : E ψ' t = 0 := (congrFun (E.apply_symm_apply ψ.val) t).trans (hψ t hv)
    change ψ' t = 0
    rw [openFieldEquiv_apply] at h
    let L := SmoothManifolds.BundleOperations.exteriorEquiv k
      (LinearEquiv.ofBijective (inclusionDifferential R t)
        (inclusionDifferential_bijective R (cotangentValue B) (cotangentValue R.manifold) t)).dualMap
    exact L.injective (h.trans L.map_zero.symm)
  let γ : smoothFormValue B k := ⟨OpenForms.glueField Q ψ' 0,
    ((canonicalCalculusValue B).val.mem_forms _ _).mpr
      (OpenForms.glueField_smooth (formBundleValue B k) Q ψ' 0 hs hz hUV)⟩
  refine ⟨γ, ?_, ?_⟩
  · apply Subtype.ext
    rw [restrictForm_field]
    have h : (fun x : Q.U => γ.val x.val) = ψ' :=
      funext (OpenForms.glueField_U Q ψ' 0)
    rw [h]
    exact E.apply_symm_apply ψ.val
  · apply Subtype.ext
    rw [restrictForm_field]
    have h : (fun x : Q.V => γ.val x.val) = 0 :=
      funext (OpenForms.glueField_V Q ψ' 0 hUV)
    rw [h, map_zero]
    rfl

private theorem restrictForm_derivative (W : Opens M) {k : ℕ} (α : smoothFormValue B k) :
    restrictForm W ((exteriorDerivativeValue B k).toFun α) =
      (exteriorDerivativeValue (openDomain (B := B) W).manifold k).toFun (restrictForm W α) :=
  (_root_.Geo06.DeRhamComplex.pullback (canonicalCalculusValue (openDomain (B := B) W).manifold)
    (canonicalCalculusValue B) Subtype.val (openDomain (B := B) W).smooth_inclusion).comm k α

private theorem scalar_pullback_at {d : ℕ} {b : ModelKind} {N : Type u}
    [TopologicalSpace N] {C : SmoothManifold d b N} {f : M → N} (hf : IsSmoothMap B C f)
    (ρ : smoothFormValue C 0) (x : M) :
    scalarEquivValue B ((pullbackValue f hf 0).toFun ρ).val x =
      scalarEquivValue C ρ.val (f x) := by
  change (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace B x)))
    (exteriorPower.map 0 (differentialValue B C f hf x).dualMap (ρ.val (f x))) = _
  exact congrArg (fun L : Fiber (TangentSpace C (f x)) 0 →ₗ[ℝ] ℝ => L (ρ.val (f x)))
    (exteriorPower.zeroEquiv_naturality (differentialValue B C f hf x).dualMap)

open Specs.Geo0702.Euler.PfaffianAlgebra (valueAt)

private theorem valueAt_degree_cast {k l : ℕ} (h : k = l)
    (ω : smoothFormValue B k) (x : M) :
    valueAt x (cast (congrArg (smoothFormValue B) h) ω) = valueAt x ω := by
  cases h
  rfl

private theorem derivative_degree_cast {k l : ℕ} (h : k = l) (ω : smoothFormValue B k) :
    (exteriorDerivativeValue B l).toFun (cast (congrArg (smoothFormValue B) h) ω) =
      cast (congrArg (smoothFormValue B) (congrArg Nat.succ h))
        ((exteriorDerivativeValue B k).toFun ω) := by
  cases h
  rfl

private theorem cutoff_primitive_derivative {q l : ℕ} (h : q+1 = l)
    (ρ : smoothFormValue B 0) (ψ : smoothFormValue B q) (α θ : smoothFormValue B l)
    (hd : cast (congrArg (smoothFormValue B) h) ((exteriorDerivativeValue B q).toFun ψ) = -α)
    (ht : θ = cast (congrArg (smoothFormValue B) (Nat.zero_add l)) (wedgeValue ρ α) -
      cast (congrArg (smoothFormValue B) ((Nat.add_comm 1 q).trans h))
        (wedgeValue ((exteriorDerivativeValue B 0).toFun ρ) ψ)) :
    cast (congrArg (smoothFormValue B) h) ((exteriorDerivativeValue B q).toFun
      (ψ - cast (congrArg (smoothFormValue B) (Nat.zero_add q)) (wedgeValue ρ ψ))) =
      θ - α := by
  subst l
  rw [ht]
  apply Subtype.ext
  funext x
  apply Subtype.ext
  let d := exteriorDerivativeValue B
  let η := cast (congrArg (smoothFormValue B) (Nat.zero_add q)) (wedgeValue ρ ψ)
  change valueAt x (d q (ψ - η)) = _
  rw [show d q (ψ - η) = d q ψ - d q η from @LinearMap.map_sub ℝ ℝ (smoothFormValue B q) (smoothFormValue B (q+1)) _ _ _ _ _ _ _ (d q) ψ η]
  change valueAt x (d q ψ) - valueAt x (d q η) =
    valueAt x (cast (congrArg (smoothFormValue B) (Nat.zero_add (q+1))) (wedgeValue ρ α)) -
    valueAt x (cast (congrArg (smoothFormValue B) (Nat.add_comm 1 q))
      (wedgeValue (d 0 ρ) ψ)) - valueAt x α
  rw [show d q ψ = -α from hd, show d q η =
      cast (congrArg (smoothFormValue B) (congrArg Nat.succ (Nat.zero_add q)))
        (d (0+q) (wedgeValue ρ ψ)) from derivative_degree_cast (Nat.zero_add q) (wedgeValue ρ ψ)]
  erw [valueAt_degree_cast (congrArg Nat.succ (Nat.zero_add q)),
      valueAt_degree_cast (Nat.zero_add (q+1)), valueAt_degree_cast (Nat.add_comm 1 q)]
  let K := (canonicalCalculusValue B).val
  have hL := K.axioms.leibniz 0 q ρ.val ψ.val
    ((K.mem_forms _ _).mp ρ.property) ((K.mem_forms _ _).mp ψ.property) x
  change valueAt x (d (0+q) (wedgeValue ρ ψ)) =
    valueAt x (wedgeValue (d 0 ρ) ψ) +
      (-1 : ℝ)^0 • (valueAt x ρ * valueAt x (d q ψ)) at hL
  rw [show d q ψ = -α from hd, pow_zero, one_smul] at hL
  rw [hL]
  change -valueAt x α -
    (valueAt x (wedgeValue (d 0 ρ) ψ) + valueAt x ρ * -valueAt x α) =
    valueAt x ρ * valueAt x α - valueAt x (wedgeValue (d 0 ρ) ψ) - valueAt x α
  rw [mul_neg]
  abel

set_option maxHeartbeats 5000000 in
private theorem cutoff_primitive {q l : ℕ} (hl : q+1 = l) (Q : OpenCover M)
    (ρ : smoothFormValue (openDomain (B := B) Q.U).manifold 0)
    (ψ : smoothFormValue (openDomain (B := B) Q.U).manifold q)
    (α θ : smoothFormValue B l)
    (hd : cast (congrArg (smoothFormValue (openDomain (B := B) Q.U).manifold) hl)
      ((exteriorDerivativeValue (openDomain (B := B) Q.U).manifold q).toFun ψ) = -restrictForm Q.U α)
    (ht : restrictForm Q.U θ =
      cast (congrArg (smoothFormValue (openDomain (B := B) Q.U).manifold) (Nat.zero_add l))
        (wedgeValue ρ (restrictForm Q.U α)) -
      cast (congrArg (smoothFormValue (openDomain (B := B) Q.U).manifold) ((Nat.add_comm 1 q).trans hl))
        (wedgeValue ((exteriorDerivativeValue (openDomain (B := B) Q.U).manifold 0).toFun ρ) ψ))
    (hnear : ∀ x : Q.V, θ.val x.val = α.val x.val)
    (hχ : ∀ x : Q.U, x.val ∈ Q.V → scalarEquivValue (openDomain (B := B) Q.U).manifold ρ.val x = 1) :
    ∃ γ : smoothFormValue B q,
      (∀ x : Q.U, scalarEquivValue (openDomain (B := B) Q.U).manifold ρ.val x = 0 → (restrictForm Q.U γ).val x = ψ.val x) ∧
      cast (congrArg (smoothFormValue B) hl) ((exteriorDerivativeValue B q).toFun γ) = θ - α := by
  subst l
  let η := ψ - cast (congrArg (smoothFormValue (openDomain (B := B) Q.U).manifold) (Nat.zero_add q))
    (wedgeValue ρ ψ)
  obtain ⟨γ, hU, hV⟩ := extend_primitive Q η (fun x hx => by
    change ψ.val x - _ = 0
    rw [scalar_wedge_at, hχ x hx, one_smul, sub_self])
  refine ⟨γ, ?_, ?_⟩
  · intro x hx
    rw [hU]
    change ψ.val x - _ = _
    have he := scalar_wedge_at ρ ψ x
    rw [hx, zero_smul] at he
    rw [he, sub_zero]
  · change (exteriorDerivativeValue B q).toFun γ = θ - α
    apply restrictForm_ext Q
    · rw [restrictForm_derivative, hU]
      have hsub : restrictForm Q.U (θ - α) = restrictForm Q.U θ - restrictForm Q.U α :=
        @LinearMap.map_sub ℝ ℝ (smoothFormValue B (q+1))
          (smoothFormValue (openDomain (B := B) Q.U).manifold (q+1)) _ _ _ _ _ _ _
          (pullbackValue Subtype.val (openDomain (B := B) Q.U).smooth_inclusion (q+1)) θ α
      exact (cutoff_primitive_derivative rfl ρ ψ _ _ hd ht).trans hsub.symm
    · rw [restrictForm_derivative, hV]
      let DV := exteriorDerivativeValue (openDomain (B := B) Q.V).manifold q
      change DV 0 = restrictForm Q.V (θ - α)
      rw [show DV 0 = 0 from DV.map_zero]
      apply Subtype.ext
      rw [restrictForm_field]
      have hz : (fun x : Q.V => (θ - α).val x.val) = 0 := by
        funext x
        change θ.val x.val - α.val x.val = 0
        rw [hnear x, sub_self]
      rw [hz, map_zero]
      rfl

end Primitive

private theorem simplex_mass_from_primitive {d j q : ℕ} {a b : ModelKind} {N : Type u}
    [TopologicalSpace N] {B : SmoothManifold d a M} {C : SmoothManifold j b N}
    {f : N → M} (hf : IsSmoothMap C B f)
    (γ : smoothFormValue B q) (θ α : smoothFormValue B (q+1))
    (hγ : (exteriorDerivativeValue B q).toFun γ = θ - α)
    (σ : SingularSimplex B (q+1)) (τ : Fin (q+2) → SingularSimplex C q)
    (hτ : ∀ j, f ∘ (τ j).val = σ.val ∘ face j)
    (ψ : smoothFormValue C q)
    (hψ : ∀ j x, ((pullbackValue f hf q).toFun γ).val ((τ j).val x) = ψ.val ((τ j).val x))
    (hα : simplexIntegral B (cotangentValue B) α.val σ = 0)
    (hperiod : ∑ j : Fin (q+2), (-1 : ℝ)^j.val *
      simplexIntegral C (cotangentValue C) ψ.val (τ j) = 1) :
    simplexIntegral B (cotangentValue B) θ.val σ = 1 := by
  have h := simplex_stokes_face_values hf σ τ hτ γ ψ hψ hperiod
  have he : θ = (exteriorDerivativeValue B q).toFun γ + α := by
    rw [hγ]
    exact (sub_add_cancel θ α).symm
  rw [he]
  change simplexIntegral B (cotangentValue B)
    (((exteriorDerivativeValue B q).toFun γ).val + α.val) σ = 1
  change simplexIntegral B (cotangentValue B) ((exteriorDerivativeValue B q).toFun γ).val σ = 1 at h
  have integrable (ω : smoothFormValue B (q+1)) :=
    simplexIntegral_integrable (formBundleValue B (q+1)) ω.val
      (((canonicalCalculusValue B).val.mem_forms _ _).mp ω.property) σ
  rw [simplexIntegral_add _ _ _ (integrable ((exteriorDerivativeValue B q).toFun γ))
    (integrable α), h, hα, add_zero]

private theorem simplex_face_radius {k : ℕ} (A : Euclidean (k+1) ≃ᵃ[ℝ] Euclidean (k+1))
    {r : ℝ}
    (hA : ∀ z, ‖z‖ ≤ r → ∀ j, 0 < simplexBarycentric (A.symm z) j)
    (j : Fin (k+2)) (p : Simplex k) : r < ‖A (face j p).val‖ := by
  by_contra! h
  have hp := hA _ h j
  rw [A.symm_apply_apply, SmoothManifolds.SmoothSingular.face_barycentric,
    Fin.insertNth_apply_same] at hp
  exact (lt_irrefl _) hp

private theorem cast_simplex_mass_at_fibre {d l q : ℕ} {a b : ModelKind} {N : Type u}
    [TopologicalSpace N] {B : SmoothManifold d a M} {C : SmoothManifold l b N}
    {f : N → M} (hf : IsSmoothMap C B f) {k : ℕ} (hk : q+1 = k)
    (i : Euclidean k → M) (γ : smoothFormValue B q) (θ α : smoothFormValue B k)
    (hγ : cast (congrArg (smoothFormValue B) hk) ((exteriorDerivativeValue B q).toFun γ) = θ - α)
    (ψ : smoothFormValue C q) (F : N → ℝ)
    (hface : ∀ z, F z = 0 → ((pullbackValue f hf q).toFun γ).val z = ψ.val z)
    (hperiod : ∀ (A : Euclidean (q+1) ≃ᵃ[ℝ] Euclidean (q+1)),
      0 < LinearMap.det A.linear.toLinearMap →
      (∀ j, 0 < simplexBarycentric (A.symm 0) j) →
      ∃ (σ : SingularSimplex B (q+1)) (τ : Fin (q+2) → SingularSimplex C q),
        (∀ p, σ.val p = i (cast (congrArg Euclidean hk) (A p.val))) ∧
        (∀ j p, f ((τ j).val p) = σ.val (face j p)) ∧
        simplexIntegral B (cotangentValue B)
          (cast (congrArg (smoothFormValue B) hk.symm) α).val σ = 0 ∧
        (∑ j : Fin (q+2), (-1 : ℝ)^j.val * simplexIntegral C (cotangentValue C)
          ψ.val (τ j)) = 1)
    {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ (z : N) (v : Euclidean k), f z = i v → r < ‖v‖ → F z = 0)
    (A : Euclidean k ≃ᵃ[ℝ] Euclidean k) (hA : 0 < LinearMap.det A.linear.toLinearMap)
    (hball : ∀ v, ‖v‖ ≤ r → ∀ j, 0 < simplexBarycentric (A.symm v) j) :
    ∃ σ : SingularSimplex B k, (∀ p, σ.val p = i (A p.val)) ∧
      simplexIntegral B (cotangentValue B) θ.val σ = 1 := by
  subst k
  obtain ⟨σ, τ, hσ, hτ, hα, hp⟩ := hperiod A hA (hball 0 (by simpa using hr))
  refine ⟨σ, hσ, ?_⟩
  exact simplex_mass_from_primitive hf γ θ α hγ σ τ
    (fun j => funext (hτ j)) ψ (fun j p =>
      hface _ (hz _ _ ((hτ j p).trans (hσ (face j p))) (simplex_face_radius A hball j p))) hα hp


private theorem cast_euclidean {j k : ℕ} (h : j = k) (z : Euclidean j) :
    cast (congrArg Euclidean h) z = fun i => z (Fin.cast h.symm i) := by
  cases h
  rfl

/-- The cutoff primitive agrees with the angular form on all ordered faces,
so Stokes gives the unit period of the cutoff form in the full tangent bundle. -/
theorem diagonalCutoffSimplexPeriod : diagonalCutoffSimplexPeriodType.{u} := by
  intro m M _ S hm g B T b e h₀ T₀ p hp Ψ hΨ r₀ r₁ χ ρ θ
    hr₀ hr₁ hχ₀ hχ₁ hρ hθ₀ ht x v hv hvp A hAdet hAcontain
  let q := 2*m-1
  have hk : q+1 = 2*m := by dsimp [q]; omega
  let α : smoothFormValue T (2*m) :=
    (pullbackValue (S := T) (T := S) TotalSpace.proj B.projection_smooth (2*m)).toFun e
  let O : Opens (TotalSpace (Euclidean (2*m)) (TangentSpace S)) :=
    ⟨nonzeroSet (2*m) (TangentSpace S), h₀⟩
  have hrad : Continuous (radius g) :=
    (P202.Geometry.ConvexNormalNeighborhoods.phaseNorm_continuous g).comp
      (continuous_iff_continuousAt.mpr fun w => ((tangentRealization S).smooth_to_original w).1)
  let V : Opens (TotalSpace (Euclidean (2*m)) (TangentSpace S)) :=
    ⟨{w | radius g w < r₀}, isOpen_lt hrad continuous_const⟩
  -- The primitive on the punctured bundle glues to zero on the inner ball.
  let Q : SmoothManifolds.MayerVietorisData.OpenCover
      (TotalSpace (Euclidean (2*m)) (TangentSpace S)) := ⟨O,V,fun w => by
    by_cases hw : w.2 = 0
    · right
      change P202.MetricData.tangentNorm g w.1 w.2 < r₀
      simpa only [hw, P202.Geometry.SmoothMetrics.tangentNorm_zero] using hr₀
    · exact Or.inl hw⟩
  let i₀ := (openDomain (B := T) O).smooth_inclusion
  let ρ₀ : smoothFormValue T₀ 0 := restrictForm (B := T) O ρ
  have hα : restrictForm (B := T) O α =
      (pullbackValue (S := T₀) (T := S) p hp (2*m)).toFun e := by
    apply Subtype.ext
    exact (smoothPullback_comp (A := T₀) (D := T) (E := S) i₀ B.projection_smooth e.val).symm.trans
      (smoothPullback_congr (Q := T₀) (R := S) rfl
        (smooth_comp (S := T₀) (T := T) (R := S) i₀ B.projection_smooth) hp e.val)
  have hρ₀ (z : O) : scalarEquivValue T₀ ρ₀.val z = χ (radius g z.val) :=
    (scalar_pullback_at (B := T₀) (C := T) (f := Subtype.val) i₀ ρ z).trans
      (congrFun hρ z.val)
  have hd : cast (congrArg (smoothFormValue T₀) hk) ((exteriorDerivativeValue T₀ q).toFun Ψ) =
      -restrictForm (B := T) O α := hΨ.trans (congrArg Neg.neg hα.symm)
  let cutoff (base : smoothFormValue T₀ (2*m)) : smoothFormValue T₀ (2*m) :=
      cast (congrArg (smoothFormValue T₀) (Nat.zero_add (2*m)))
        (wedgeValue (S := T₀) ρ₀ base) -
      cast (congrArg (smoothFormValue T₀) ((Nat.add_comm 1 q).trans hk))
        (wedgeValue (S := T₀) ((exteriorDerivativeValue T₀ 0).toFun ρ₀) Ψ)
  have ht' : restrictForm (B := T) O θ = cutoff (restrictForm (B := T) O α) :=
    ht.trans (congrArg cutoff hα.symm)
  have hnear (z : V) : θ.val z.val = α.val z.val := hθ₀ z.val z.property
  have hone (z : O) (hz : z.val ∈ V) : scalarEquivValue T₀ ρ₀.val z = 1 :=
    (hρ₀ z).trans (hχ₀ _ (P202.Geometry.SmoothMetrics.tangentNorm_nonneg g z.val.1 z.val.2)
      (le_of_lt (show radius g z.val < r₀ from hz)))
  have hglobal := cutoff_primitive (B := T) (q := q) (l := 2*m) hk Q ρ₀ Ψ α θ hd ht' hnear hone
  obtain ⟨γ, hγface, hγ⟩ := hglobal

  let E := v.equivFun
  have hE : IsOrthonormalCoordinates g x E := by
    intro i j
    simpa only [E, Basis.equivFun_symm_single, pairing] using hv.1 i j
  let fib : Euclidean (2*m) → TotalSpace (Euclidean (2*m)) (TangentSpace S) :=
    fun z => ⟨x,E.symm z⟩
  have hfib (z : Euclidean (q+1)) :
      fibreTotalInclusion (m := m) x (fibreVector (m := m) v z hm) =
        fib (cast (congrArg Euclidean hk) z) := by
    exact congrArg fib (cast_euclidean hk z).symm
  unfold affineSimplexPeriod at hvp
  exact cast_simplex_mass_at_fibre (B := T) (C := T₀) (f := Subtype.val) (q := q) (k := 2*m)
    i₀ hk fib γ θ α hγ Ψ
    (fun z : O => scalarEquivValue T₀ ρ₀.val z) hγface
    (fun C hC hcenter => by
      have h := hvp C hC hcenter
      rcases h with ⟨σ, τ, hs, ht, hbulk, hface, _⟩
      exact ⟨σ, τ, fun z => (hs z).trans (hfib (C z.val)), ht, hbulk, hface⟩)
    (hr₀.trans hr₁).le (fun z a hza hz => by
      refine (hρ₀ z).trans (hχ₁ _ ?_)
      calc
        r₁ ≤ radius g (fib a) := hz.le.trans
          (P202.Geometry.ExponentialNormalCoordinates.coordinate_norm_le_metric_norm g x E hE a)
        _ = radius g z.val := congrArg (radius g) hza.symm)
    A hAdet hAcontain

end Geo0702.Euler.DiagonalCutoffSimplexPeriod
