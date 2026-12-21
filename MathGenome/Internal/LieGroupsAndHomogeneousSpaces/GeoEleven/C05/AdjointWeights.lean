import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.AdjointWeights
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusWeightDecomposition
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactLieStructure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLieCentralizer
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.CartanEqualsToral
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold TensorProduct InnerProductSpace
open Specs.GeoEleven.C05.Complexification (space ofReal)
open LieAlgebrasAndRepresentations.RealForms (tensorRe tensorIm tensor_decomposition)
open Specs.LieAlgebrasAndRepresentations.MaximalTori

namespace GeoEleven.C05.AdjointWeights

open Specs.GeoEleven.C05.AdjointWeights
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)

noncomputable section

attribute [local instance] finrank_real_complex_fact'

private theorem tensorParts_map {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (x : ℂ ⊗[ℝ] V) :
    tensorRe W (f.baseChange ℂ x) = f (tensorRe V x) ∧
    tensorIm W (f.baseChange ℂ x) = f (tensorIm V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp
  | add x y hx hy => simp [hx.1, hx.2, hy.1, hy.2]

private theorem tensorParts_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : ℂ) (x : ℂ ⊗[ℝ] V) :
    tensorRe V (a • x) = a.re • tensorRe V x - a.im • tensorIm V x ∧
    tensorIm V (a • x) = a.im • tensorRe V x + a.re • tensorIm V x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul,
      LieAlgebrasAndRepresentations.RealForms.tensorRe_tmul,
      LieAlgebrasAndRepresentations.RealForms.tensorIm_tmul, Complex.mul_re, Complex.mul_im,
      smul_smul, sub_smul, add_smul]
    simp [add_comm]
  | add x y hx hy =>
    simp only [smul_add, map_add, hx.1, hx.2, hy.1, hy.2]
    constructor <;> abel

/-- The Hermitian extension of a positive symmetric real bilinear form. -/
private def hermitianCore {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (hpos : ∀ x ≠ 0, 0 < B x x) :
    InnerProductSpace.Core ℂ (ℂ ⊗[ℝ] V) := by
  let R := tensorRe V
  let I := tensorIm V
  let pairing (x y : ℂ ⊗[ℝ] V) : ℂ :=
    ⟨B (R x) (R y) + B (I x) (I y), B (R x) (I y) - B (I x) (R y)⟩
  have hnonneg (x : V) : 0 ≤ B x x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  refine { inner := pairing
           conj_inner_symm := ?_
           re_inner_nonneg := fun x => add_nonneg (hnonneg _) (hnonneg _)
           add_left := ?_
           smul_left := ?_
           definite := ?_ }
  · intro x y
    apply Complex.ext
    · change B (R y) (R x) + B (I y) (I x) = _
      exact congrArg₂ (· + ·) (hB.eq _ _) (hB.eq _ _)
    · change -(B (R y) (I x) - B (I y) (R x)) = B (R x) (I y) - B (I x) (R y)
      rw [hB.eq (R y) (I x), hB.eq (I y) (R x)]
      ring
  · intro x y z
    apply Complex.ext <;>
      simp [pairing, map_add, R, I, LinearMap.add_apply] <;> ring
  · intro x y a
    have hs := tensorParts_smul a x
    change R (a • x) = _ ∧ I (a • x) = _ at hs
    apply Complex.ext <;>
      simp [pairing, hs.1, hs.2, Complex.mul_re, Complex.mul_im, map_add, map_sub,
        map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply] <;> ring
  · intro x hx
    have hz : B (R x) (R x) + B (I x) (I x) = 0 := congrArg Complex.re hx
    have hR : R x = 0 := by
      by_contra hn
      exact (add_pos_of_pos_of_nonneg (hpos _ hn) (hnonneg _)).ne' hz
    have hI : I x = 0 := by
      by_contra hn
      exact (add_pos_of_nonneg_of_pos (hnonneg _) (hpos _ hn)).ne' hz
    simpa only [← show R = tensorRe V from rfl, ← show I = tensorIm V from rfl,
      hR, hI, TensorProduct.tmul_zero, add_zero] using (tensor_decomposition V x).symm

private theorem hermitianCore_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (hp : ∀ x ≠ 0, 0 < B x x)
    (a b : ℂ) (x y : V) :
    (hermitianCore B hB hp).inner (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) =
      star a * b * (B x y : ℂ) := by
  change Complex.mk
    (B (a.re • x) (b.re • y) + B (a.im • x) (b.im • y))
    (B (a.re • x) (b.im • y) - B (a.im • x) (b.re • y)) = _
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, map_smul, LinearMap.smul_apply] <;> ring

private theorem hermitianCore_preserved {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (hp : ∀ x ≠ 0, 0 < B x x)
    (f : V →ₗ[ℝ] V) (hf : ∀ x y, B (f x) (f y) = B x y) (x y : ℂ ⊗[ℝ] V) :
    (hermitianCore B hB hp).inner (f.baseChange ℂ x) (f.baseChange ℂ y) =
      (hermitianCore B hB hp).inner x y := by
  have hx := tensorParts_map f x
  have hy := tensorParts_map f y
  let R := tensorRe V
  let I := tensorIm V
  change Complex.mk
    (B (R (f.baseChange ℂ x)) (R (f.baseChange ℂ y)) +
      B (I (f.baseChange ℂ x)) (I (f.baseChange ℂ y)))
    (B (R (f.baseChange ℂ x)) (I (f.baseChange ℂ y)) -
      B (I (f.baseChange ℂ x)) (R (f.baseChange ℂ y))) =
    ⟨B (R x) (R y) + B (I x) (I y), B (R x) (I y) - B (I x) (R y)⟩
  change R (f.baseChange ℂ x) = f (R x) ∧ I (f.baseChange ℂ x) = f (I x) at hx
  change R (f.baseChange ℂ y) = f (R y) ∧ I (f.baseChange ℂ y) = f (I y) at hy
  simp only [hx.1, hx.2, hy.1, hy.2, hf]

private theorem mem_complexSubalgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A : LieSubalgebra ℝ L) (v : space L) :
    v ∈ complexSubalgebra A ↔ tensorRe L v ∈ A ∧ tensorIm L v ∈ A := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(tensorParts_map A.incl.toLinearMap w).1 ▸ (tensorRe A w).property,
      (tensorParts_map A.incl.toLinearMap w).2 ▸ (tensorIm A w).property⟩
  · rintro ⟨hr, hi⟩
    exact ⟨1 ⊗ₜ[ℝ] (⟨_, hr⟩ : A) + Complex.I ⊗ₜ[ℝ] (⟨_, hi⟩ : A),
      (map_add (map A.incl) ..).trans (tensor_decomposition L v)⟩

private theorem scalarExtension_injective {L M : Type*}
    [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    (f : L →ₗ⁅ℝ⁆ M) (hf : Function.Injective f) : Function.Injective (map f) := by
  intro x y h
  have hr := (tensorParts_map f.toLinearMap x).1.symm.trans
    ((congrArg (tensorRe M) h).trans (tensorParts_map f.toLinearMap y).1)
  have hi := (tensorParts_map f.toLinearMap x).2.symm.trans
    ((congrArg (tensorIm M) h).trans (tensorParts_map f.toLinearMap y).2)
  rw [← tensor_decomposition L x, ← tensor_decomposition L y, hf hr, hf hi]

private theorem lie_ofReal {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (x : L) (v : space L) :
    ⁅ofReal L x, v⁆ = (LieAlgebra.ad ℝ L x).baseChange ℂ v := by
  rw [← tensor_decomposition L v] at *
  simp only [map_add]
  change ((1 * 1 : ℂ) ⊗ₜ[ℝ] _) + (1 * Complex.I) ⊗ₜ[ℝ] _ =
    (1 : ℂ) ⊗ₜ[ℝ] _ + Complex.I ⊗ₜ[ℝ] _
  simp

private theorem lie_ofReal_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (x : L) (v : space L) :
    ⁅ofReal L x, v⁆ = 0 ↔ ⁅x, tensorRe L v⁆ = 0 ∧ ⁅x, tensorIm L v⁆ = 0 := by
  rw [lie_ofReal]
  constructor
  · intro he
    have hp := tensorParts_map (LieAlgebra.ad ℝ L x) v
    rw [he, map_zero, map_zero] at hp
    exact ⟨hp.1.symm, hp.2.symm⟩
  · rintro ⟨hr, hi⟩
    have hp := tensorParts_map (LieAlgebra.ad ℝ L x) v
    change _ = ⁅x, tensorRe L v⁆ ∧ _ = ⁅x, tensorIm L v⁆ at hp
    simpa [hp.1.trans hr, hp.2.trans hi] using
      (tensor_decomposition L ((LieAlgebra.ad ℝ L x).baseChange ℂ v)).symm


private theorem semisimple_of_basis {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype ι] (b : Module.Basis ι ℂ V) (f : Module.End ℂ V) (a : ι → ℂ)
    (ha : ∀ i, f (b i) = a i • b i) : f.IsSemisimple := by
  classical
  let s := Finset.univ.image a
  let p := ∏ c ∈ s, (Polynomial.X - Polynomial.C c)
  have hp : p.Separable :=
    Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ he => he
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  apply b.ext
  intro i
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (ha i), LinearMap.zero_apply]
  suffices p.eval (a i) = 0 by rw [this, zero_smul]
  simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem a (Finset.mem_univ i)) (sub_self _)

private theorem semisimple_of_torus_eigenbasis {L ι : Type*}
    [LieRing L] [LieAlgebra ℝ L] [Fintype ι]
    (A : LieSubalgebra ℝ L) (b : Module.Basis ι ℂ (space L))
    (a : A → ι → ℂ) (h : ∀ (x : A) i, ⁅ofReal L (x : L), b i⁆ = a x i • b i)
    (v : space L) (hv : v ∈ complexSubalgebra A) :
    (LieAlgebra.ad ℂ (space L) v).IsSemisimple := by
  obtain ⟨hr, hi⟩ := (mem_complexSubalgebra A v).mp hv
  let x : A := ⟨tensorRe L v, hr⟩
  let y : A := ⟨tensorIm L v, hi⟩
  apply semisimple_of_basis b _ (fun i => a x i + Complex.I * a y i)
  intro i
  change ⁅v, b i⁆ = _
  rw [← tensor_decomposition L v, add_lie]
  have hy : Complex.I ⊗ₜ[ℝ] (y : L) = Complex.I • ofReal L (y : L) := by
    change _ = (Complex.I * 1) ⊗ₜ[ℝ] _
    rw [mul_one]
  change ⁅ofReal L (x : L), b i⁆ + ⁅Complex.I ⊗ₜ[ℝ] (y : L), b i⁆ = _
  rw [hy, smul_lie (R := ℂ) (L := space L) (M := space L), h x i, h y i, add_smul, mul_smul]

private theorem semisimple_of_intertwining {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : Module.End ℂ V) (g : Module.End ℂ W)
    (j : V →ₗ[ℂ] W) (hj : Function.Injective j)
    (h : ∀ x, j (f x) = g (j x)) (hg : g.IsSemisimple) : f.IsSemisimple := by
  have hi : j.range ∈ g.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]
    rintro _ ⟨v, rfl⟩
    exact ⟨f v, h v⟩
  let e := LinearEquiv.ofInjective j hj
  exact (LinearEquiv.isSemisimple_iff f (g.restrict hi) e (by ext x; exact h x)).mpr (hg.restrict hi)

private theorem complex_centralizer {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A : LieSubalgebra ℝ L)
    (hA : ∀ x : L, (∀ y ∈ A, ⁅y, x⁆ = 0) ↔ x ∈ A) :
    toralCentralizer_value (complexSubalgebra A) = complexSubalgebra A := by
  ext v
  rw [mem_complexSubalgebra]
  constructor
  · intro hv
    have h (y : A) : ⁅ofReal L (y : L), v⁆ = 0 :=
      hv ⟨ofReal L (y : L), ofReal A y, rfl⟩
    exact ⟨(hA _).mp fun y hy => (lie_ofReal_eq_zero y v |>.mp (h ⟨y, hy⟩)).1,
      (hA _).mp fun y hy => (lie_ofReal_eq_zero y v |>.mp (h ⟨y, hy⟩)).2⟩
  · rintro ⟨hr, hi⟩ ⟨y, w, rfl⟩
    change ⁅map A.incl w, v⁆ = 0
    rw [← tensor_decomposition A w, map_add, add_lie]
    have h (a : A) : ⁅ofReal L (a : L), v⁆ = 0 :=
      (lie_ofReal_eq_zero (a : L) v).mpr ⟨(hA _).mpr hr _ a.prop, (hA _).mpr hi _ a.prop⟩
    change ⁅ofReal L (tensorRe A w : A), v⁆ +
      ⁅Complex.I ⊗ₜ[ℝ] ((tensorIm A w : A) : L), v⁆ = 0
    rw [← show Complex.I • ofReal L (tensorIm A w : A) =
      Complex.I ⊗ₜ[ℝ] ((tensorIm A w : A) : L) by
        change (Complex.I * 1) ⊗ₜ[ℝ] _ = _
        rw [mul_one]]
    have hs := smul_lie (R := ℂ) (L := space L) (M := space L)
      Complex.I (ofReal L (tensorIm A w : A)) v
    rw [hs, h, h, smul_zero, add_zero]

private def coreIsometry {V : Type*} [AddCommGroup V] [Module ℂ V]
    (core : InnerProductSpace.Core ℂ V) (e : V ≃ₗ[ℂ] V)
    (he : ∀ x y, core.inner (e x) (e y) = core.inner x y) :
    letI := core.toNormedAddCommGroup
    letI := InnerProductSpace.ofCore core.toCore
    V ≃ₗᵢ[ℂ] V := by
  letI := core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore core.toCore
  exact e.isometryOfInner he

section Group

open Specs.GeoEleven
open GeoEleven.C06.BiInvariantMetric
open private adjointLinear_differential from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint

variable {E G F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Group T] [TopologicalSpace T] [ChartedSpace F T]

local notation "GI" => 𝓘(ℝ, E)
local notation "TI" => 𝓘(ℝ, F)
local notation "𝔤" => GroupLieAlgebra GI G
local instance : LieRing 𝔤 := TangentLie.tangentLieRingValue
local instance : LieAlgebra ℝ 𝔤 := TangentLie.tangentLieAlgebraValue

private def complexAdjointHom : G →* (ℂ ⊗[ℝ] E ≃ₗ[ℂ] ℂ ⊗[ℝ] E) :=
  let b : (E ≃ₗ[ℝ] E) →* (ℂ ⊗[ℝ] E ≃ₗ[ℂ] ℂ ⊗[ℝ] E) :=
    { toFun := LinearEquiv.baseChange ℝ ℂ E E
      map_one' := LinearEquiv.baseChange_one ℝ ℂ E
      map_mul' := LinearEquiv.baseChange_mul ℝ ℂ E }
  b.comp ((ContinuousLinearEquiv.toLinearEquivMonoidHom (R := ℝ) (V := E)).comp
    ((ContinuousLinearEquiv.unitsEquiv ℝ E).toMonoidHom.comp (adjoint (E := E))))

private abbrev complexAdjoint (t : G) : (ℂ ⊗[ℝ] E) ≃ₗ[ℂ] (ℂ ⊗[ℝ] E) :=
  complexAdjointHom (E := E) t

private theorem complexAdjoint_tmul (t : G) (z : ℂ) (x : E) :
    complexAdjoint t (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] adjointLinear (E := E) t x := rfl

variable [core : InnerProductSpace.Core ℂ ((ℂ ⊗[ℝ] E))]
local instance : NormedAddCommGroup ((ℂ ⊗[ℝ] E)) := core.toNormedAddCommGroup
local instance : InnerProductSpace ℂ (ℂ ⊗[ℝ] E) := InnerProductSpace.ofCore core.toCore
local instance : NormedSpace ℝ (ℂ ⊗[ℝ] E) := NormedSpace.restrictScalars ℝ ℂ _
local instance : Module ℝ (ℂ ⊗[ℝ] E) := NormedSpace.toModule

private def orbitEvaluation (v : (ℂ ⊗[ℝ] E)) : (E →L[ℝ] E) →L[ℝ] (ℂ ⊗[ℝ] E) :=
  (show (E →L[ℝ] E) →ₗ[ℝ] (ℂ ⊗[ℝ] E) from {
    toFun := fun u => u.toLinearMap.baseChange ℂ v
    map_add' := fun u w => by
      change (u.toLinearMap + w.toLinearMap).baseChange ℂ v = _
      rw [LinearMap.baseChange_add]
      rfl
    map_smul' := fun a u => by
      change (a • u.toLinearMap).baseChange ℂ v = _
      rw [LinearMap.baseChange_smul]
      rfl }).toContinuousLinearMap

private theorem orbitEvaluation_apply (v : (ℂ ⊗[ℝ] E)) (u : E →L[ℝ] E) :
    orbitEvaluation v u = u.toLinearMap.baseChange ℂ v := rfl

private theorem complexAdjoint_smooth (f : T → G) (hf : ContMDiff TI GI ∞ f)
    (v : (ℂ ⊗[ℝ] E)) :
    ContMDiff TI 𝓘(ℝ, (ℂ ⊗[ℝ] E)) ∞ (fun t => complexAdjoint (f t) v) :=
  (orbitEvaluation v).contDiff.contMDiff.comp (contMDiff_adjointLinear.comp hf)

private theorem complexAdjoint_differential (f : T →* G) (hf : ContMDiff TI GI ∞ f)
    (v : (ℂ ⊗[ℝ] E)) (X : TangentSpace TI (1 : T)) :
    mfderiv TI 𝓘(ℝ, (ℂ ⊗[ℝ] E)) (fun t => complexAdjoint (f t) v) 1 X =
      (LieAlgebra.ad ℝ 𝔤 (LieGroups.groupHomDifferentialValue f X)).baseChange ℂ v := by
  let A := adjointLinear (E := E) (G := G)
  let J := 𝓘(ℝ, E →L[ℝ] E)
  let P := orbitEvaluation v
  have hA : MDifferentiableAt GI J A (1 : G) :=
    contMDiff_adjointLinear.mdifferentiableAt (by simp)
  have hf' := (hf 1).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt J 𝓘(ℝ, (ℂ ⊗[ℝ] E)) P ((A ∘ f) 1) :=
    P.hasFDerivAt.differentiableAt.mdifferentiableAt
  change mfderiv TI 𝓘(ℝ, (ℂ ⊗[ℝ] E)) (P ∘ (A ∘ f)) 1 X = _
  rw [mfderiv_comp_apply _ hP (hA.comp_of_eq _ hf' f.map_one),
    mfderiv_comp_apply_of_eq _ hA hf' f.map_one, mfderiv_eq_fderiv, P.fderiv]
  change (show E →L[ℝ] E from mfderiv GI J A (1 : G) (mfderiv TI GI f 1 X)).toLinearMap.baseChange ℂ v = _
  have hD : (show E →L[ℝ] E from mfderiv GI J A (1 : G) (mfderiv TI GI f 1 X)).toLinearMap =
      LieAlgebra.ad ℝ 𝔤 (LieGroups.groupHomDifferentialValue f X) := by
    have hd : LieGroups.groupHomDifferentialValue (E := F) (F := E) f X =
        (show 𝔤 from mfderiv TI GI f 1 X) :=
      groupHomDifferential_apply (E := F) (F := E) f X
    rw [hd]
    ext y
    exact adjointLinear_differential (E := E) (G := G) (mfderiv TI GI f 1 X) y
  exact congrArg (fun q : E →ₗ[ℝ] E => q.baseChange ℂ v) hD

end Group

open Specs.GeoEleven
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem adjointWeights : adjointWeightsType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro T hT
  let GI := 𝓘(ℝ, E)
  let L := GroupLieAlgebra GI G
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
  let D := LieAlgebra.derivedSeries ℝ L 1
  let Z := LieAlgebra.center ℝ L
  obtain ⟨A₀, hA₀, hcentral₀, _⟩ := maximalTorus_lieCentralizer (E := E) T hT
  obtain ⟨A, hA, atlas, instM, instG, hemb, ⟨e, he⟩, _, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) T hT.1.1.isClosed
  have hAA : A₀ = A := SetLike.coe_injective (hA₀.trans hA.symm)
  subst A₀
  have hcentral (x : L) : (∀ y ∈ A, ⁅y, x⁆ = 0) ↔ x ∈ A := by
    rw [← hcentral₀ x]
    exact forall_congr' fun y => forall_congr' fun _ => by rw [← lie_skew, neg_eq_zero]
  have hZ : Z.toLieSubalgebra ≤ A := by
    intro x hx
    exact (hcentral x).mp fun y _ => (LieModule.mem_maxTrivSubmodule ℝ L L x |>.mp hx) y
  obtain ⟨m, hmL, hmR, _, hZD, _, _, hss⟩ :=
    CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := E) (G := G)
  have hdisj : Disjoint Z.toLieSubalgebra (A ⊓ D.toLieSubalgebra) := by
    apply disjoint_iff_inf_le.mpr
    intro x hx
    have hz : x ∈ Z ⊓ D := ⟨hx.1, hx.2.2⟩
    exact (show x = 0 from (LieSubmodule.mem_bot (R := ℝ) (L := L) x).mp (hZD.disjoint.le_bot hz))
  have hsplit (x : L) (hx : x ∈ A) : ∃ z ∈ Z, ∃ y ∈ A, y ∈ D ∧ z + y = x := by
    have htop : Z.toSubmodule ⊔ D.toSubmodule = ⊤ := by
      rw [← LieSubmodule.sup_toSubmodule, hZD.sup_eq_top, LieSubmodule.top_toSubmodule]
    obtain ⟨z, hz, y, hy, heq⟩ := Submodule.mem_sup.mp (show x ∈ Z.toSubmodule ⊔ D.toSubmodule by simp [htop])
    have hyA : y ∈ A := by
      have hh := A.sub_mem hx (hZ hz)
      rwa [← heq, add_sub_cancel_left] at hh
    exact ⟨z, hz, y, hyA, hy, heq⟩
  have hsup : Z.toLieSubalgebra ⊔ (A ⊓ D.toLieSubalgebra) = A := by
    refine le_antisymm (sup_le hZ inf_le_left) ?_
    intro x hx
    obtain ⟨z, hz, y, hy, hyD, rfl⟩ := hsplit x hx
    have hl : Z.toLieSubalgebra ≤ Z.toLieSubalgebra ⊔ (A ⊓ D.toLieSubalgebra) := le_sup_left
    have hr : A ⊓ D.toLieSubalgebra ≤ Z.toLieSubalgebra ⊔ (A ⊓ D.toLieSubalgebra) := le_sup_right
    exact LieSubalgebra.add_mem _ (hl hz) (hr ⟨hy, hyD⟩)
  let B := A.comap D.incl
  let H := complexSubalgebra B
  have hB (x : D) : (∀ y ∈ B, ⁅y, x⁆ = 0) ↔ x ∈ B := by
    change (∀ y : D, y.val ∈ A → ⁅y, x⁆ = 0) ↔ x.val ∈ A
    rw [← hcentral]
    constructor
    · intro hx y hy
      obtain ⟨z, hz, u, hu, huD, rfl⟩ := hsplit y hy
      rw [add_lie, ← lie_skew z x.val, (LieModule.mem_maxTrivSubmodule ℝ L L z |>.mp hz) x.val,
        neg_zero, zero_add]
      exact congrArg Subtype.val (hx ⟨u, huD⟩ hu)
    · intro hx y hy
      exact Subtype.ext (hx y.val hy)
  have hH := complex_centralizer B hB
  let F : Submodule ℝ E := A.toSubmodule
  letI : ChartedSpace F T := atlas
  letI : IsManifold 𝓘(ℝ, F) ∞ T := instM
  letI : LieGroup 𝓘(ℝ, F) ∞ T := instG
  letI : LieRing (GroupLieAlgebra 𝓘(ℝ, F) T) :=
    TangentLie.tangentLieRingValue (E := F) (G := T)
  letI : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, F) T) :=
    TangentLie.tangentLieAlgebraValue (E := F) (G := T)
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
  letI : SecondCountableTopology T := hemb.2.secondCountableTopology
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  let C := space L
  letI : LieRing C := LieAlgebra.ExtendScalars.instLieRing ℝ ℂ L
  letI : LieAlgebra ℂ C := LieAlgebra.ExtendScalars.instLieAlgebra ℝ ℂ L
  letI : FiniteDimensional ℂ C := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] L))
  let b : LinearMap.BilinForm ℝ L := (m.inner 1).toBilinForm
  let core : InnerProductSpace.Core ℂ C := hermitianCore b ⟨m.symm 1⟩ (m.pos 1)
  letI : NormedAddCommGroup C := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ C := InnerProductSpace.ofCore core.toCore
  have hInv := (GeoEleven.C06.BiInvariantMetric.rightInvariant_iff_adInvariant (E := E) (G := G) m hmL).mp hmR
  have hIso (t : T) (x y : C) :
      core.inner (complexAdjoint (E := E) (t : G) x) (complexAdjoint (E := E) (t : G) y) = core.inner x y := by
    exact hermitianCore_preserved b ⟨m.symm 1⟩ (m.pos 1)
      (show L →ₗ[ℝ] L from (adjointLinear (E := E) (t : G)).toLinearMap)
      (hInv t) x y
  let U (t : T) : C ≃ₗᵢ[ℂ] C :=
    coreIsometry (V := C) core (complexAdjoint (E := E) (t : G)) (hIso t)
  have hU (t : T) (z : ℂ) (x : L) :
      U t (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] adjointLinear (E := E) (t : G) x :=
    complexAdjoint_tmul (E := E) (t : G) z x
  have hOne : U 1 = 1 := by
    apply LinearIsometryEquiv.toLinearEquiv_injective
    exact map_one (complexAdjointHom (E := E) (G := G))
  have hMul (s t : T) : U (s * t) = U s * U t := by
    apply LinearIsometryEquiv.toLinearEquiv_injective
    exact map_mul (complexAdjointHom (E := E)) (s : G) (t : G)
  have hsm (v : C) : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, C) ∞ (fun t => U t v) :=
    complexAdjoint_smooth (E := E) (core := core) T.subtype hemb.1.1 v
  let ρ : AN06.Groups.UnitaryRepresentation T C :=
    { toMonoidHom := { toFun := U, map_one' := hOne, map_mul' := hMul }
      continuous_orbit := fun v => (hsm v).continuous }
  have hderiv (v : C) (X : TangentSpace 𝓘(ℝ, F) (1 : T)) :
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, C) (fun t => ρ t v) 1 X = ⁅ofReal L (e X : L), v⁆ := by
    have hd := complexAdjoint_differential (E := E) (F := F) (core := core)
      T.subtype hemb.1.1 v X
    exact hd.trans ((congrArg (fun y : L => (LieAlgebra.ad ℝ L y).baseChange ℂ v)
      (he X).symm).trans (lie_ofReal (e X : L) v).symm)
  have hmweight (χ : SmoothCharacterValue F T) (v : C) :
      v ∈ characterWeightSpaceValue (unitaryToRepresentation ρ) χ ↔
        ∀ X, ⁅ofReal L (e X : L), v⁆ = characterDifferentialValue χ X • v := by
    have hh := TorusWeightDecomposition.mem_weightSpace_iff_derived (E := F) ρ hsm χ v
    simpa only [hderiv] using hh
  obtain ⟨basis, χ, hχ⟩ := TorusWeightDecomposition.exists_weightBasis (E := F) ρ hsm
  have hsemisimple (v : C) (hv : v ∈ complexSubalgebra A) :
      (LieAlgebra.ad ℂ C v).IsSemisimple := by
    apply semisimple_of_torus_eigenbasis A basis.toBasis
      (fun x i => characterDifferentialValue (χ i) (e.symm x)) _ v hv
    intro x i
    have hw := (hmweight (χ i) (basis i)).mp (hχ i) (e.symm x)
    exact (congrArg (fun z : A => ⁅ofReal L (z : L), basis i⁆)
      (e.apply_symm_apply x)).symm.trans hw
  let j := map D.incl
  have hj : Function.Injective j := scalarExtension_injective _ Subtype.val_injective
  have ht : IsToral_value H := by
    constructor
    · refine ⟨?_⟩
      intro x y
      have hx : (x : space D) ∈ toralCentralizer_value H := hH.symm ▸ x.prop
      apply Subtype.ext
      change ⁅(x : space D), (y : space D)⁆ = 0
      exact (lie_skew _ _).symm.trans (by rw [hx y, neg_zero])
    · intro x
      apply semisimple_of_intertwining _ (LieAlgebra.ad ℂ C (j x)) j.toLinearMap hj
      · intro v
        exact j.map_lie _ _
      · apply hsemisimple
        have hx := (mem_complexSubalgebra B (x : space D)).mp x.prop
        apply (mem_complexSubalgebra A _).mpr
        exact ⟨(tensorParts_map D.incl.toLinearMap x).1.symm ▸ hx.1,
          (tensorParts_map D.incl.toLinearMap x).2.symm ▸ hx.2⟩
  have hmax : IsMaximalToral_value H := by
    refine ⟨ht, ?_⟩
    intro K hK hHK x hx
    have hz : x ∈ toralCentralizer_value H := by
      intro y
      exact congrArg Subtype.val (hK.1.trivial ⟨y, hHK y.prop⟩ ⟨x, hx⟩)
    rwa [hH] at hz
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  have hcartan : H.IsCartanSubalgebra :=
    (LieAlgebrasAndRepresentations.isCartan_iff_isCartanSubalgebra H).mp
      ((LieAlgebrasAndRepresentations.isCartan_iff_maximal_toral hss H).mpr hmax)
  have hzeroWeight (v : C) : v ∈ characterWeightSpaceValue
      (unitaryToRepresentation ρ) (0 : SmoothCharacterValue F T) ↔
      v ∈ complexSubalgebra A := by
    rw [hmweight, mem_complexSubalgebra]
    have hzero (X : TangentSpace 𝓘(ℝ, F) (1 : T)) :
        characterDifferentialValue (0 : SmoothCharacterValue F T) X = 0 := by
      change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) (fun _ : T => (1 : ℂ)) 1 X = 0
      rw [mfderiv_const]
      rfl
    simp only [hzero, zero_smul]
    constructor
    · intro hv
      have hz (y : A) : ⁅ofReal L (y : L), v⁆ = 0 :=
        (congrArg (fun z : A => ⁅ofReal L (z : L), v⁆)
          (e.apply_symm_apply y)).symm.trans (hv (e.symm y))
      exact ⟨(hcentral _).mp fun y hy => ((lie_ofReal_eq_zero y v).mp (hz ⟨y, hy⟩)).1,
        (hcentral _).mp fun y hy => ((lie_ofReal_eq_zero y v).mp (hz ⟨y, hy⟩)).2⟩
    · rintro ⟨hr, hi⟩ X
      exact (lie_ofReal_eq_zero (e X : L) v).mpr
        ⟨(hcentral _).mpr hr _ (e X).prop, (hcentral _).mpr hi _ (e X).prop⟩
  refine ⟨A, hA, hZ, hdisj, hsup, hH, hmax, hcartan, atlas, instG, hemb,
    e.toLinearEquiv, he, m, hmL, hmR, core, hermitianCore_tmul b ⟨m.symm 1⟩ (m.pos 1),
    ρ, hU, hsm, hderiv, hzeroWeight, TorusWeightDecomposition.weightDecomposition (E := F) ρ hsm⟩

end
end GeoEleven.C05.AdjointWeights
