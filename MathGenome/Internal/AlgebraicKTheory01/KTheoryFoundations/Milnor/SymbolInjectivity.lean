import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DeterminantCalculations
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.SpecialLinearExtension
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.SymbolHomomorphism
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.SymbolInjectivity
import Batteries.Tactic.OpenPrivate

/-! The stable special linear extension retracts the degree-two symbol comparison. -/

noncomputable section

universe u

namespace KTheoryFoundations.Milnor

open scoped commutatorElement
open _root_.Specs.KTheoryFoundations.Milnor.Monomial (Coeff Model Stage diagonalMatrix diagonalWeights matrix_apply)
open _root_.Specs.KTheoryFoundations.Milnor.Diagonal (coordinateTuple pair)
open _root_.Specs.KTheoryFoundations.Milnor.SpecialLinearExtension (Tower)
open _root_.Specs.KTheoryFoundations.Milnor.BruhatActions (diagonalSL)
open ALG02GroupTheory.Extensions (IsCentralExtension isCentralExtension_iff_ker_le_center)
open ALG02GroupTheory.Extensions.StableSteinberg (existsUnique_steinbergHomOver)

open private coverInclusion from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.SpecialLinearExtension
open private monomial_entries_pad from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.RootLifts
open private commutator_eq_of_map_eq from
  MathGenome.Internal.GroupTheorySupplement.ALG02GroupTheory.Extensions.SteinbergUniversality

variable {F : Type u} [Field F]

private theorem stableDeterminant_eq :
    (SpecialLinearExtension.stableDeterminant : StableGL F →* Fˣ) = StableGL.det F := by
  apply StableGL.hom_ext
  intro n g
  rfl

variable {M : ∀ n : Stage, Model F n}
variable {b : ∀ (n k : Stage), n ≤ k → (M n).E →* (M k).E}

/-- Over a field the base of the stable Bruhat extension is the stable elementary group. -/
private def elementaryBaseEquiv (T : Tower M b) : T.StableSL ≃* Elementary F :=
  (SpecialLinearExtension.stableBaseEquiv T).trans (MulEquiv.subgroupCongr (by
    rw [stableDeterminant_eq]
    exact (DeterminantCalculations.fieldElementaryEqStableSL F).symm))

private theorem elementaryBaseEquiv_at (T : Tower M b) (n : Stage)
    (g : Matrix.SpecialLinearGroup (Fin n.val) F) :
    ((elementaryBaseEquiv T (T.baseAt n g) : Elementary F) : StableGL F) =
      StableGL.ofFinite n.val (Matrix.SpecialLinearGroup.toGL g) := rfl

private def transportBase {N D G H : Type*} [Group N] [Group D] [Group G] [Group H]
    (S : GroupExtension N D G) (e : G ≃* H) : GroupExtension N D H where
  inl := S.inl
  rightHom := e.toMonoidHom.comp S.rightHom
  inl_injective := S.inl_injective
  rightHom_surjective := e.surjective.comp S.rightHom_surjective
  range_inl_eq_ker_rightHom := by
    rw [S.range_inl_eq_ker_rightHom]
    ext x
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← e.map_one, e.injective.eq_iff]

private theorem project_h_eq_diagonal (n : Stage) (i j : Fin n.val) (hij : i ≠ j)
    (a : Fˣ) {d : (M n).specialSubgroup}
    (hd : (M n).matrixOf d.val =
      diagonalMatrix i j a) :
    RootLifts.project (RootLifts.h (Fin.val_injective.ne hij) a) =
      StableGL.ofFinite n.val (Matrix.SpecialLinearGroup.toGL (diagonalSL (M n) d)) := by
  obtain ⟨m, A, hA, hout, hentries⟩ := RootLifts.h_image (Fin.val_injective.ne hij) a
  let B := Matrix.SpecialLinearGroup.toGL (diagonalSL (M n) d)
  have hB : ∀ (p q : Fin n.val), B.val p q =
      if (p : ℕ) = (1 : Equiv.Perm ℕ) q then
        (RootLifts.diagonalScale i j a q : F) else 0 := by
    intro p q
    change (M n).matrixOf d.val p q = _
    rw [hd, diagonalMatrix,
      matrix_apply]
    simp only [Equiv.Perm.one_apply, Fin.ext_iff]
    by_cases hpq : (p : ℕ) = q
    · have hpq' : p = q := Fin.ext hpq
      subst p
      by_cases hqi : (q : ℕ) = i
      · simp [RootLifts.diagonalScale, Specs.RootLifts.diagonalScale, diagonalWeights,
          coordinateTuple, Fin.ext_iff, hqi, Fin.val_injective.ne hij]
      · simp [RootLifts.diagonalScale, Specs.RootLifts.diagonalScale, diagonalWeights,
          coordinateTuple, Fin.ext_iff, hqi]
    · simp [hpq]
  have htail (k : ℕ) (hk : n.val ≤ k) :
      (1 : Equiv.Perm ℕ) k = k ∧ RootLifts.diagonalScale i j a k = 1 := by
    have hi := i.isLt
    have hj := j.isLt
    exact ⟨rfl, by simp [RootLifts.diagonalScale, Specs.RootLifts.diagonalScale,
      show k ≠ i.val by omega, show k ≠ j.val by omega]⟩
  change RootLifts.project (RootLifts.h (Fin.val_injective.ne hij) a) =
    StableGL.ofFinite n.val B
  let k := max m n.val
  have hm : m ≤ k := le_max_left _ _
  have hn : n.val ≤ k := le_max_right _ _
  rw [hA, ← StableGL.ofFinite_blockGL hm A, ← StableGL.ofFinite_blockGL hn B]
  apply congrArg (StableGL.ofFinite k)
  apply Units.ext
  ext p q
  rw [monomial_entries_pad hm A hout hentries, monomial_entries_pad hn B htail hB]

/-- A lift of the Steinberg projection to the Bruhat extension, restricted to its kernel. -/
private def restrictKernel {D : Type u} [Group D]
    (S : GroupExtension (Coeff F) D (Elementary F)) (f : Steinberg F →* D)
    (hf : S.rightHom.comp f = Steinberg.toElementary) : K₂ F →* S.rightHom.ker :=
  (f.comp (K₂ F).subtype).codRestrict S.rightHom.ker fun z =>
    MonoidHom.mem_ker.mpr ((DFunLike.congr_fun hf (z : Steinberg F)).trans z.prop)

/-- Apply the stable Steinberg universal property and evaluate the induced kernel map. -/
theorem symbolMap_hasRetraction (F : Type u) [Field F] :
    ∃ r : Additive (K₂ F) →+ MilnorK F 2, r.comp (symbolMap F) = AddMonoidHom.id _ := by
  obtain ⟨M, p, b, _, hM, A, T, _, _, S, hcentral, hinl, hprojection⟩ :=
    SpecialLinearExtension.construction F
  let E := transportBase S (elementaryBaseEquiv T)
  have hE : IsCentralExtension E := hcentral
  obtain ⟨f, hf, _⟩ := existsUnique_steinbergHomOver F E hE
  let centerEquiv : Coeff F ≃* E.rightHom.ker :=
    (MonoidHom.ofInjective E.inl_injective).trans
      (MulEquiv.subgroupCongr E.range_inl_eq_ker_rightHom)
  let m := centerEquiv.symm.toMonoidHom.comp (restrictKernel E f hf)
  let r : Additive (K₂ F) →+ MilnorK F 2 :=
    { toFun := fun x => (m x.toMul).toAdd
      map_zero' := m.map_one
      map_add' := fun x y => m.map_mul x.toMul y.toMul }
  refine ⟨r, MilnorAlgebra.addHom_ext_symbols F fun a => ?_⟩
  let n : Stage := ⟨3, le_rfl⟩
  obtain ⟨_, _, _, _, rootLaws, _⟩ := hM n
  obtain ⟨_, hMatrix, _, hMem, _, _, _, _, hRootComm, _⟩ := rootLaws
  let d₁ : (M n).specialSubgroup :=
    ⟨(M n).H 0 1 (by decide) (a 0), hMem 0 1 (by decide) (a 0)⟩
  let d₂ : (M n).specialSubgroup :=
    ⟨(M n).H 0 2 (by decide) (a 1), hMem 0 2 (by decide) (a 1)⟩
  let l := (coverInclusion T n).comp (T.finite n).monomial
  have hl (i j : Fin n.val) (hij : i ≠ j) (a : Fˣ) (d : (M n).specialSubgroup)
      (hd : (M n).matrixOf d.val =
        diagonalMatrix i j a) :
      E.rightHom (f (RootLifts.h (Fin.val_injective.ne hij) a)) = E.rightHom (l d) := by
    apply Subtype.ext
    change ((E.rightHom.comp f) (RootLifts.h (Fin.val_injective.ne hij) a)).val =
      ((elementaryBaseEquiv T) (S.rightHom (T.coverAt n ((T.finite n).monomial d)))).val
    rw [hf, hprojection, (T.finite n).monomial_projection, elementaryBaseEquiv_at]
    exact project_h_eq_diagonal n i j hij a hd
  let h₁₂ := RootLifts.h (i := 0) (j := 1) (by decide) (a 0)
  let h₁₃ := RootLifts.h (i := 0) (j := 2) (by decide) (a 1)
  have h₁ : E.rightHom (f h₁₂) = E.rightHom (l d₁) :=
    hl 0 1 (by decide) (a 0) d₁ (hMatrix 0 1 (by decide) (a 0))
  have h₂ : E.rightHom (f h₁₃) = E.rightHom (l d₂) :=
    hl 0 2 (by decide) (a 1) d₂ (hMatrix 0 2 (by decide) (a 1))
  let z : Coeff F := Multiplicative.ofAdd (pair F (a 0) (a 1))
  have hz : z.toAdd = MilnorAlgebra.symbol F a := by
    change MilnorAlgebra.symbol F (Fin.cons (a 0) fun _ => a 1) = MilnorAlgebra.symbol F a
    apply congrArg (MilnorAlgebra.symbol F)
    funext i
    fin_cases i <;> rfl
  obtain ⟨d, hd, hdz⟩ := (T.finite n).monomial_center z
  have hcomm : ⁅d₁, d₂⁆ = d := by
    apply Subtype.ext
    rw [hd]
    exact hRootComm 0 1 2 (by decide) (by decide) (by decide)
      (a 0) (a 1)
  have hvalue : f (RootLifts.symbol (a 0) (a 1) : Steinberg F) = E.inl z := by
    rw [RootLifts.symbol_coe]
    change f ⁅h₁₂, h₁₃⁆ = E.inl z
    calc
      _ = ⁅f h₁₂, f h₁₃⁆ := map_commutatorElement f _ _
      _ = ⁅l d₁, l d₂⁆ :=
        commutator_eq_of_map_eq ((isCentralExtension_iff_ker_le_center E).mp hE) h₁ h₂
      _ = l d := (map_commutatorElement l d₁ d₂).symm.trans (congrArg l hcomm)
      _ = E.inl z := by
        change T.coverAt n ((T.finite n).monomial d) = S.inl z
        rw [hdz, hinl n]
  rw [AddMonoidHom.comp_apply, symbolMap_symbol, AddMonoidHom.id_apply, ← hz]
  change (centerEquiv.symm (restrictKernel E f hf (RootLifts.symbol (a 0) (a 1)))).toAdd =
    z.toAdd
  apply congrArg Multiplicative.toAdd
  apply centerEquiv.injective
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext hvalue

theorem symbolMap_injective (F : Type u) [Field F] : Function.Injective (symbolMap F) := by
  obtain ⟨r, hr⟩ := symbolMap_hasRetraction F
  have hleft : Function.LeftInverse r (symbolMap F) := fun x => DFunLike.congr_fun hr x
  exact hleft.injective

end KTheoryFoundations.Milnor
