import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactCoroot
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRankOneLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactTriple
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.MatrixExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SU2Sphere
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieII
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Flat.Basic

open scoped ContDiff Manifold Matrix TensorProduct Matrix.Norms.Operator
open Topology

namespace GeoEleven.C05.CompactCoroot

open Specs.GeoEleven
open Specs.GeoEleven.C05.CompactCoroot
open Specs.GeoEleven.C05.CompactRankOneLie (SU2Lie SL2Lie diagonal)
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.QuaternionMatrices (SU₂ Mat₂)
open Specs.GeoEleven.MatrixModels (subgroupMatrixValValue)
open Specs.GeoEleven.CharacterDefs
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open LieAlgebrasAndRepresentations.RealForms (one_tmul_injective)

noncomputable section

local instance [ChartedSpace SU2Model SU₂] [LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂] :
    LieRing (GroupLieAlgebra 𝓘(ℝ, SU2Model) SU₂) :=
  TangentLie.tangentLieRingValue (E := SU2Model) (G := SU₂)

local instance [ChartedSpace SU2Model SU₂] [LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂] :
    LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, SU2Model) SU₂) :=
  TangentLie.tangentLieAlgebraValue (E := SU2Model) (G := SU₂)

private theorem matrix_injective : Function.Injective (subgroupMatrixValValue SU₂) :=
  fun _ _ h => Subtype.ext (Units.ext h)

private def diagonalMatrix (z : Circle) : Mat₂ :=
  Matrix.diagonal ![(z : ℂ), ((z⁻¹ : Circle) : ℂ)]

private theorem diagonalMatrix_entries (z : Circle) :
    diagonalMatrix z = !![(z : ℂ), 0; 0, ((z⁻¹ : Circle) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalMatrix]

private theorem diagonalMatrix_one : diagonalMatrix 1 = 1 := by
  rw [diagonalMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem diagonalMatrix_mul (z w : Circle) :
    diagonalMatrix (z * w) = diagonalMatrix z * diagonalMatrix w := by
  simp only [diagonalMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [mul_comm]

private theorem exp_diagonal (t : ℝ) :
    NormedSpace.exp (t • diagonal.val) = diagonalMatrix (Circle.exp t) := by
  have hd : t • diagonal.val = Matrix.diagonal ![(t : ℂ) * Complex.I, (- (t : ℂ)) * Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonal, Matrix.smul_apply]
  rw [hd, Matrix.exp_diagonal, diagonalMatrix]
  congr 1
  funext i
  fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ, ← Circle.exp_neg, Circle.coe_exp]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_diagonalCircle
    [ChartedSpace SU2Model SU₂] [LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂]
    (s : GroupLieAlgebra 𝓘(ℝ, SU2Model) SU₂ ≃ₗ⁅ℝ⁆ SU2Lie)
    (hs : ∀ X, (s X).val = mfderiv (M' := Mat₂) 𝓘(ℝ, SU2Model) 𝓘(ℝ, Mat₂)
      (subgroupMatrixValValue SU₂) 1 X)
    (hexp : Specs.GeoEleven.MatrixExp.MatrixExponential (E := SU2Model)
      (subgroupMatrixValValue SU₂)) :
    ∃ δ : Circle →* SU₂, IsDiagonalCircle δ ∧
      ∀ t : ℝ, δ (Circle.exp t) =
        Exponential.expValue (G := SU₂) (t • s.symm diagonal) := by
  have hmatrix (t : ℝ) :
      subgroupMatrixValValue SU₂ (Exponential.expValue (G := SU₂) (t • s.symm diagonal)) =
        diagonalMatrix (Circle.exp t) := by
    rw [(hexp _).1, ← hs, map_smul, s.apply_symm_apply]
    exact exp_diagonal t
  have hex (z : Circle) : ∃ g : SU₂, subgroupMatrixValValue SU₂ g = diagonalMatrix z := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨_, hmatrix t⟩
  let δ : Circle →* SU₂ :=
    { toFun := fun z => (hex z).choose
      map_one' := matrix_injective (by
        rw [(hex 1).choose_spec, diagonalMatrix_one, map_one])
      map_mul' := fun z w => matrix_injective (by
        change subgroupMatrixValValue SU₂ (hex (z * w)).choose =
          subgroupMatrixValValue SU₂ ((hex z).choose * (hex w).choose)
        rw [map_mul, (hex _).choose_spec, (hex z).choose_spec, (hex w).choose_spec,
          diagonalMatrix_mul]) }
  exact ⟨δ, fun z => (hex z).choose_spec.trans (diagonalMatrix_entries z),
    fun t => matrix_injective ((hex _).choose_spec.trans (hmatrix t).symm)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem integrateCoroot
    {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    [ChartedSpace SU2Model SU₂] [T2Space SU₂] [SecondCountableTopology SU₂]
    [LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂] [SimplyConnectedSpace SU₂]
    (δ : Circle →* SU₂)
    (s : letI := TangentLie.tangentLieRingValue (E := SU2Model) (G := SU₂)
         letI := TangentLie.tangentLieAlgebraValue (E := SU2Model) (G := SU₂)
         GroupLieAlgebra 𝓘(ℝ, SU2Model) SU₂ ≃ₗ⁅ℝ⁆ SU2Lie)
    (hδ : ∀ t : ℝ, δ (Circle.exp t) = Exponential.expValue (G := SU₂) (t • s.symm diagonal))
    (q : letI := TangentLie.tangentLieRingValue (E := V) (G := G)
         letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
         SU2Lie →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, V) G) :
    ∃ φ : LieGroups.SmoothGroupHomValue (E := SU2Model) (F := V) SU₂ G,
      (∀ X, LieGroups.groupHomDifferentialValue (E := SU2Model) (F := V) φ.val X = q (s X)) ∧
      ∀ t : ℝ, φ.val (δ (Circle.exp t)) = Exponential.expValue (G := G) (t • q diagonal) := by
  letI := TangentLie.tangentLieRingValue (E := V) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  letI := TangentLie.tangentLieRingValue (E := SU2Model) (G := SU₂)
  letI := TangentLie.tangentLieAlgebraValue (E := SU2Model) (G := SU₂)
  obtain ⟨φ, hd, _, _⟩ := GeoEleven.LieII.existsUnique_integratingHom (q.comp s.toLieHom)
  refine ⟨φ, hd, fun t => ?_⟩
  rw [hδ, GeoEleven.Exponential.map_exp φ.val φ.prop, hd]
  change Exponential.expValue (G := G) (q (s (t • s.symm diagonal))) = _
  rw [map_smul, s.apply_symm_apply, map_smul]

private theorem pairing_eq_differential
    {U T : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace U T] [LieGroup 𝓘(ℝ, U) ∞ T] [CompactSpace T] [ConnectedSpace T]
    (v : TangentSpace 𝓘(ℝ, U) (1 : T)) (x : space (TangentSpace 𝓘(ℝ, U) (1 : T)))
    (hx : (1 : ℂ) ⊗ₜ[ℝ] v = Complex.I • x)
    (c : SmoothCocharacterValue U T)
    (hc : ∀ t : ℝ, cocharacterHomValue c (Circle.exp t) = Exponential.expValue (G := T) (t • v))
    (χ : SmoothCharacterValue U T) :
    (characterPairingValue χ c : ℂ) = complexCharacterDifferentialValue χ x := by
  obtain ⟨l, ⟨_, hex, hdiff⟩, _⟩ := GeoEleven.C05.TorusLattices.characterLinearForm χ
  have hp := (GeoEleven.C05.TorusLattices.pairingInteger χ c l v hex hc).2
  have he := congrArg (complexCharacterDifferentialValue χ) hx
  change complexCharacterDifferentialValue χ ((1 : ℂ) ⊗ₜ[ℝ] v) = _ at he
  rw [map_smul] at he
  change (1 : ℂ) * characterDifferentialValue χ v =
    Complex.I * complexCharacterDifferentialValue χ x at he
  rw [one_mul] at he
  have he' := (hdiff v).symm.trans he
  rw [mul_comm (↑(l v) : ℂ) Complex.I] at he'
  rw [← Complex.ofReal_intCast, hp]
  exact mul_left_cancel₀ Complex.I_ne_zero he'

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem compactCoroot : compactCorootType := by
  classical
  intro V G _ _ _ _ _ _ _ _ _ _ _ _
  let L := GroupLieAlgebra 𝓘(ℝ, V) G
  letI := TangentLie.tangentLieRingValue (E := V) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  let D := LieAlgebra.derivedSeries ℝ L 1
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ V›
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  obtain ⟨_, atlasSU, _, gSU, expSU⟩ := GeoEleven.MatrixExp.unitaryExp 2 (by decide)
  letI : ChartedSpace SU2Model SU₂ := atlasSU
  obtain ⟨t2SU, countSU, _, _, grpSU, s, hs⟩ := gSU
  letI : T2Space SU₂ := t2SU
  letI : SecondCountableTopology SU₂ := countSU
  letI : LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂ := grpSU
  letI : SimplyConnectedSpace SU₂ := GeoEleven.SU2Sphere.su2SimplyConnected
  obtain ⟨δ, hδ, hδexp⟩ := exists_diagonalCircle s hs expSU
  refine ⟨atlasSU, grpSU, δ, hδ, s, hs, hδexp, ?_⟩
  intro T hMax
  obtain ⟨A, hA, atlas, grp, emb, e, he, core, ρ, hρ, i, hi, r, hr, hw, _, hCartan, hTriple⟩ :=
    GeoEleven.C05.CompactTriple.compactTriple (E := V) T hMax
  let U : Submodule ℝ V := A.toSubmodule
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := grp
  letI : SecondCountableTopology T := emb.2.secondCountableTopology
  letI : NormedAddCommGroup (space L) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (space L) := InnerProductSpace.ofCore core.toCore
  refine ⟨A, hA, atlas, grp, emb, e, he, core, ρ, hρ, i, hi, r, hr, hw, ?_⟩
  intro α
  let B := complexSubalgebra (A.comap D.incl)
  let h := coroot_value B (r α).val
  have hrnonzero := (r α).property.2
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrnonzero
  obtain ⟨hTwo, hConj, _, _, hNorm⟩ := hTriple α
  obtain ⟨_, a, _, hu0, huRoot, hwRoot, heig, hnegEig, hbracket, hConjF⟩ := hNorm x hx hx0
  let u := (a : ℂ) • x
  let w := -Specs.GeoEleven.C05.Complexification.conjugation D u
  have hConjE : Specs.GeoEleven.C05.Complexification.conjugation D u = -w := (neg_neg _).symm
  have htr : IsCompactTriple (h : space D) u w :=
    ⟨hu0, heig, hnegEig, hbracket, hConjE, hConjF, hConj⟩
  refine ⟨⟨u, w, htr, huRoot, hwRoot⟩, ?_⟩
  have rankOne (u w : space D) (ht : IsCompactTriple (h : space D) u w) :=
    GeoEleven.C05.CompactRankOneLie.compactRankOneLie (L := L) A (r α) u w
      hCartan ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2.1 ht.2.2.2.2.2.2
  obtain ⟨_, q₀, _, _, _, _, hmem, himag⟩ := rankOne u w htr
  let d := LieGroups.groupHomDifferentialValue (E := U) (F := V) T.subtype
  let v : TangentSpace 𝓘(ℝ, U) (1 : T) := e.symm ⟨q₀ diagonal, hmem⟩
  have hd : d v = q₀ diagonal := (he v).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply ⟨q₀ diagonal, hmem⟩))
  have hv : ofReal L (d v) = Complex.I • map D.incl (h : space D) := by rw [hd, himag]
  have htensor : (1 : ℂ) ⊗ₜ[ℝ] v =
      Complex.I • (e.symm.toLinearMap.baseChange ℂ) (i h) := by
    have hA' : (1 : ℂ) ⊗ₜ[ℝ] e v = Complex.I • i h := by
      have hinj : Function.Injective (map A.incl) :=
        Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
          A.incl.toLinearMap Subtype.val_injective
      apply hinj
      rw [map_smul, hi h]
      change ofReal L (↑(e v)) = Complex.I • map D.incl (h : space D)
      rw [he v]
      exact hv
    simpa only [map_smul, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using congrArg (e.symm.toLinearMap.baseChange ℂ) hA'
  have hinc (t : ℝ) : (T.subtype (Exponential.expValue (G := T) (t • v))) =
      Exponential.expValue (G := G) (t • d v) := by
    rw [GeoEleven.Exponential.map_exp T.subtype emb.1.1]
    exact congrArg (Exponential.expValue (G := G)) (d.map_smul t v)
  obtain ⟨φ₀, _, hφ₀⟩ := integrateCoroot δ s hδexp q₀
  have hperiod : Exponential.expValue (G := T) ((2 * Real.pi) • v) = 1 := by
    apply T.subtype_injective
    rw [hinc, hd, ← hφ₀, Circle.exp_two_pi, map_one, map_one, map_one]
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hMax.1.2.2 }
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hMax.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hMax.1.2.1
  obtain ⟨c, hc, _⟩ := GeoEleven.C05.TorusLattices.cocharacterDescent (E := U) (T := T) v hperiod
  have hp (χ : SmoothCharacterValue U T) := pairing_eq_differential v _ htensor c hc χ
  have hαEval := congrArg (fun f : Module.Dual ℂ B => f h) (hr α)
  have hpRoot : characterPairingValue (E := U) (G := T) α.val c = 2 := by
    have ht : (characterPairingValue (E := U) (G := T) α.val c : ℂ) = 2 :=
      (hp α.val).trans (hαEval.symm.trans hTwo)
    exact_mod_cast ht
  refine ⟨v, hv, htensor, c, hc, fun t => ?_, hp, hpRoot, ?_⟩
  · rw [hc t]
    exact hinc t
  · intro u' w' ht
    obtain ⟨p, q, hpE, hpF, hpH, hpq, _, hq⟩ := rankOne u' w' ht
    obtain ⟨φ, hφ, hφexp⟩ := integrateCoroot δ s hδexp q
    refine ⟨p, q, φ, hpE, hpF, hpH, hpq, hφ, fun z => ?_⟩
    have hqd : q diagonal = d v := one_tmul_injective (hq.trans hv.symm)
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hφexp, hqd, hc t]
    exact (hinc t).symm

end

end GeoEleven.C05.CompactCoroot
