import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSeries
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
namespace LocalUniformity.Eisenstein.ZSeries

open Classical Matrix Hyperbolic ZSeriesSpec
open KubSpec (Group Row Primitive rowMul level W ratio upperShear)
open private principal_nonzero principal_mem principal_mul exists_generator primary_not_lambda
  primary_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private mem_principal_nat from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue
open private finite_symbol_support val_pos_prime val_pos_iff residue_root_spec
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

noncomputable section

def criticalParameter_conditional : criticalParameterType := ZSeriesSpec.criticalParameter
def E_conditional : eSeriesType := ZSeriesSpec.E
def U_conditional : auxiliarySeriesType := ZSeriesSpec.U
def V_conditional : auxiliarySeriesType := ZSeriesSpec.V

private lemma primary_cube (r : primaryResidues) : r ^ 3 = 1 := by
  rcases Ideal.Quotient.mk_surjective (I := principal level) r.val with ⟨x, hx⟩
  have h₁ : IsPrimary x := (primary_iff x).mpr (by
    change reduceThree (Ideal.Quotient.mk (principal level) x) = 1
    rw [hx]
    exact r.property)
  obtain ⟨a, ha⟩ := (principal_mem _ _).mp h₁
  have H : x = 1 + 3 * a := by linear_combination ha
  apply Subtype.ext
  change r.val ^ 3 = 1
  rw [← hx, ← map_pow, ← map_one (Ideal.Quotient.mk (principal level)),
    Ideal.Quotient.mk_eq_mk_iff_sub_mem, level_eq_nine, principal_mem]
  use a + 3 * a ^ 2 + 3 * a ^ 3
  rw [H]
  ring

private lemma reduceAt_eq_iff {m x y : Integer} :
    reduceAt m x = reduceAt m y ↔ m ∣ x - y :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).trans (principal_mem _ _)

private lemma reduceAt_eq_of_dvd {m n x y : Integer} (hd : m ∣ n)
    (h : reduceAt n x = reduceAt n y) : reduceAt m x = reduceAt m y :=
  reduceAt_eq_iff.mpr (hd.trans (reduceAt_eq_iff.mp h))

theorem primary_residue_exponent_conditional : exponentStatement := by
  refine ⟨primary_cube, ?_⟩
  have h₄ : IsPrimary (4 : Integer) := (principal_mem _ _).mpr ⟨1, by decide⟩
  use primaryClass 4 h₄
  intro h
  have he : reduceAt level (4 : Integer) = reduceAt level 1 :=
    (congrArg Subtype.val h).trans (map_one _).symm
  have hd := reduceAt_eq_iff.mp he
  rw [level_eq_nine, ← principal_mem] at hd
  have hcoord := (mem_principal_nat 9 _).mp hd
  exact (by decide : ¬ (9 : ℤ) ∣ 3) hcoord.1

private lemma character_residue {m x y : Integer} (hm : level ∣ m) (ν : Character)
    (h : reduceAt m x = reduceAt m y) : characterValue ν x = characterValue ν y := by
  have h' : KubSpec.reduce x = KubSpec.reduce y := reduceAt_eq_of_dvd hm h
  have hp : IsPrimary x ↔ IsPrimary y := by
    simp only [primary_iff]
    exact Iff.of_eq (congrArg (· = 1) (congrArg reduceThree h'))
  by_cases hx : IsPrimary x
  · have hy := hp.mp hx
    rw [characterValue, dite_eq_left hx, characterValue, dite_eq_left hy]
    exact congrArg (fun a : primaryResidues => (ν a : ℂ)) (Subtype.ext h')
  · simp [characterValue, hx, mt hp.mpr hx]

private lemma primaryIdeal_witness {x : Integer} (hx : x ≠ 0) :
    ∃ (u : Integerˣ) (k : ℕ) (c : Integer),
      IsPrimary c ∧ principal c = (KubSpec.primaryIdeal x).val ∧
        x = (u : Integer) * ramifiedInteger ^ k * c := by
  let I : NonzeroIdeal := ⟨principal x, (principal_nonzero x).mpr hx⟩
  obtain ⟨hg, k, c, hc, hnorm⟩ := (Eis.normalized_generator_spec I).1
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (show principal (normalizedGenerator I) = principal x from hg)
  have hcn : c ≠ 0 := by
    intro hc0
    apply hx
    rw [← hu, hnorm, hc0, mul_zero, zero_mul]
  have hex : ∃ I : NonzeroIdeal, ∃ (u : Integerˣ) (k : ℕ) (c : Integer),
      IsPrimary c ∧ principal c = I.val ∧ x = (u : Integer) * ramifiedInteger ^ k * c := by
    refine ⟨⟨principal c, (principal_nonzero c).mpr hcn⟩, u, k, c, hc, rfl, ?_⟩
    rw [← hu, hnorm]
    ring
  exact Classical.epsilon_spec hex

private lemma primary_three_not_mem {c : Integer} (hc : IsPrimary c)
    {P : Ideal Integer} (hP : P.IsPrime) (hmem : c ∈ P) : (3 : Integer) ∉ P := by
  intro h3
  have hs : principal (3 : Integer) ≤ P := (P.span_singleton_le_iff_mem).mpr h3
  exact hP.ne_top ((P.eq_top_iff_one).mpr
    (by simpa using P.sub_mem hmem (hs hc)))

private lemma cubic_coprime_pow (I : NonzeroIdeal) (a : Integer)
    (h : ∀ P : NonzeroIdeal, P.val.IsPrime → I.val ≤ P.val → (3 : Integer) ∉ P.val ∧ a ∉ P.val) :
    cubicSymbol I a ^ 3 = 1 := by
  let pow3 : ℂ →* ℂ := powMonoidHom 3
  change pow3 (∏ᶠ P : NonzeroIdeal, localSymbolPower 3 P 1 a ^ idealValuation P.val I) = 1
  rw [pow3.map_finprod (finite_symbol_support 3 I 1 a)]
  apply finprod_eq_one_of_forall_eq_one
  intro P
  by_cases hv : idealValuation P.val I = 0
  · simp [hv, pow3]
  have hp := val_pos_prime P I (Nat.pos_of_ne_zero hv)
  obtain ⟨h3, ha⟩ := h P hp ((val_pos_iff P I hp).mp (Nat.pos_of_ne_zero hv))
  have hz : Ideal.Quotient.mk P.val a ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp ha
  have hr := (residue_root_spec (Or.inr (Or.inl rfl)) hp h3 hz).1
  have hroot : residueSymbol 3 P (Ideal.Quotient.mk P.val a) ^ 3 = 1 := by
    simp only [residueSymbol, ← map_pow, hr, map_one]
  rw [map_pow]
  change ((localSymbolPower 3 P 1 a) ^ 3) ^ idealValuation P.val I = 1
  simp [localSymbolPower, ha, hroot]

private lemma primaryIdeal_symbol_pow {c d : Integer} (hc : c ≠ 0) (hcop : IsCoprime c d) :
    cubicSymbol (KubSpec.primaryIdeal c) d ^ 3 = 1 := by
  obtain ⟨u, k, a, ha, heq, hfac⟩ := primaryIdeal_witness hc
  apply cubic_coprime_pow
  intro P hP hle
  have hap : a ∈ P.val := hle (heq ▸ Ideal.subset_span (Set.mem_singleton a))
  refine ⟨primary_three_not_mem ha hP hap, ?_⟩
  intro hdp
  have hcp : c ∈ P.val := hfac ▸ P.val.mul_mem_left _ hap
  obtain ⟨x, y, hxy⟩ := hcop
  exact hP.ne_top ((P.val.eq_top_iff_one).mpr (hxy ▸ P.val.add_mem
    (P.val.mul_mem_left x hcp) (P.val.mul_mem_left y hdp)))

private lemma W_pow (v : PrimitiveRow) : W v.val ^ 3 = 1 := by
  by_cases hz : v.val 0 = 0 ∨ v.val 1 = 0
  · simp [W, hz]
  by_cases hl : ramifiedInteger ∣ v.val 0
  · simpa only [W, ite_eq_right hz, ite_eq_left hl] using primaryIdeal_symbol_pow
      (fun he => hz (Or.inr he)) v.property.symm
  · simpa only [W, ite_eq_right hz, ite_eq_right hl, KubSpec.J] using primaryIdeal_symbol_pow
      (fun he => hz (Or.inl he)) v.property

private lemma W_ne_zero (v : PrimitiveRow) : W v.val ≠ 0 :=
  fun hz => by simpa [hz] using W_pow v

private def move (v : PrimitiveRow) (g : Group) : PrimitiveRow :=
  ⟨rowMul v.val g, v.property.vecMulSL g⟩

@[simp] private lemma move_one (v : PrimitiveRow) : move v 1 = v := by
  apply Subtype.ext
  exact Matrix.vecMul_one v.val

private lemma move_mul (v : PrimitiveRow) (g h : Group) :
    move (move v g) h = move v (g * h) :=
  Subtype.ext (Matrix.vecMul_vecMul v.val g.val h.val)

private lemma rowResidue_move (m : Integer) (v : PrimitiveRow) (g : Group) :
    rowResidue m (move v g) = rowResidue m v ᵥ* (reducedGroup m g).val := by
  exact funext (RingHom.map_vecMul (reduceAt m) g.val v.val)

private def cubeRatio (v : PrimitiveRow) (g : Group) : CubeRoot :=
  rootsOfUnity.mkOfPowEq (ratio v.val g) (by
    change (W (move v g).val / W v.val) ^ 3 = 1
    rw [div_pow, W_pow, W_pow, div_one])

private lemma cubeRoot_ext {a b : CubeRoot} (h : (a.val : ℂ) = (b.val : ℂ)) : a = b :=
  Subtype.ext (Units.ext h)

private lemma cubeRatio_one (v : PrimitiveRow) : cubeRatio v 1 = 1 := by
  apply cubeRoot_ext
  change W (move v 1).val / W v.val = 1
  rw [move_one, div_self (W_ne_zero v)]

private lemma cubeRatio_mul (v : PrimitiveRow) (g h : Group) :
    cubeRatio v g * cubeRatio (move v g) h = cubeRatio v (g * h) := by
  apply cubeRoot_ext
  change (W (move v g).val / W v.val) *
    (W (move (move v g) h).val / W (move v g).val) = W (move v (g * h)).val / W v.val
  rw [move_mul]
  field_simp [W_ne_zero v, W_ne_zero (move v g)]

private lemma cubeRatio_residue (hres : KubSpec.residueStatement) {m : Integer}
    (hm : level ∣ m) {v w : PrimitiveRow} (he : residueRow m v = residueRow m w)
    (g : Group) : cubeRatio v g = cubeRatio w g := by
  apply cubeRoot_ext
  exact hres g v.val w.val v.property w.property fun i =>
    reduceAt_eq_of_dvd hm (congrFun (congrArg Subtype.val he) i)

private def liftedRow {m : Integer} (r : ResidueRows m) : PrimitiveRow :=
  r.property.choose

private lemma residueRow_liftedRow {m : Integer} (r : ResidueRows m) :
    residueRow m (liftedRow r) = r := Subtype.ext r.property.choose_spec

private def monomialMap (m : Integer) (g : Group)
    (x : ResidueRows m × CubeRoot) : ResidueRows m × CubeRoot :=
  let v := liftedRow x.1
  (residueRow m (move v g⁻¹), x.2 * cubeRatio v g⁻¹)

private lemma monomialMap_apply (hres : KubSpec.residueStatement) {m : Integer}
    (hm : level ∣ m) (g : Group) (v : PrimitiveRow) (ζ : CubeRoot) :
    monomialMap m g (residueRow m v, ζ) =
      (residueRow m (move v g⁻¹), ζ * cubeRatio v g⁻¹) := by
  have he := residueRow_liftedRow (residueRow m v)
  apply Prod.ext
  · apply Subtype.ext
    change rowResidue m (move (liftedRow (residueRow m v)) g⁻¹) =
      rowResidue m (move v g⁻¹)
    have he' : rowResidue m (liftedRow (residueRow m v)) = rowResidue m v :=
      congrArg Subtype.val he
    rw [rowResidue_move, rowResidue_move, he']
  · change ζ * cubeRatio (liftedRow (residueRow m v)) g⁻¹ = ζ * cubeRatio v g⁻¹
    rw [cubeRatio_residue hres hm he]

private lemma monomialMap_one (hres : KubSpec.residueStatement) {m : Integer}
    (hm : level ∣ m) (x : ResidueRows m × CubeRoot) : monomialMap m 1 x = x := by
  obtain ⟨r, ζ⟩ := x
  rw [← residueRow_liftedRow r, monomialMap_apply hres hm]
  simp [cubeRatio_one]

private lemma monomialMap_mul (hres : KubSpec.residueStatement) {m : Integer}
    (hm : level ∣ m) (g h : Group) (x : ResidueRows m × CubeRoot) :
    monomialMap m (g * h) x = monomialMap m g (monomialMap m h x) := by
  obtain ⟨r, ζ⟩ := x
  rw [← residueRow_liftedRow r]
  simp only [monomialMap_apply hres hm, _root_.mul_inv_rev, move_mul, mul_assoc, cubeRatio_mul]

private def monomialRepresentation (hres : KubSpec.residueStatement) {m : Integer}
    (hm : level ∣ m) : Group →* Equiv.Perm (ResidueRows m × CubeRoot) where
  toFun g :=
    { toFun := monomialMap m g
      invFun := monomialMap m g⁻¹
      left_inv := fun x => by
        rw [← monomialMap_mul hres hm, inv_mul_cancel, monomialMap_one hres hm]
      right_inv := fun x => by
        rw [← monomialMap_mul hres hm, mul_inv_cancel, monomialMap_one hres hm] }
  map_one' := Equiv.ext (monomialMap_one hres hm)
  map_mul' g h := Equiv.ext (monomialMap_mul hres hm g h)

private lemma monomialRepresentation_formula (hres : KubSpec.residueStatement) {m : Integer}
    (hm : level ∣ m) : MonomialFormula m (monomialRepresentation hres hm) := by
  intro g v w hw ζ
  have he : w = move v g⁻¹ := Subtype.ext hw
  subst w
  change (monomialMap m g (residueRow m v, ζ)).1 = _ ∧
    (((monomialMap m g (residueRow m v, ζ)).2 : ℂˣ) : ℂ) = _
  rw [monomialMap_apply hres hm]
  exact ⟨rfl, rfl⟩


private lemma symbol_residue {m x y : Integer} (π : PrimaryPrime) (hm : π.val ∣ m)
    (h : reduceAt m x = reduceAt m y) :
    cubicSymbol (primeIdeal π) x = cubicSymbol (primeIdeal π) y :=
  Symbols.symbol_mk_eq 3 (primeIdeal π) 1 x y (reduceAt_eq_of_dvd hm h)

private lemma divisibility_residue {m x y : Integer} (π : PrimaryPrime) (hm : π.val ∣ m)
    (h : reduceAt m x = reduceAt m y) : π.val ∣ x ↔ π.val ∣ y := by
  have he : reduceAt π.val x = reduceAt π.val y := reduceAt_eq_of_dvd hm h
  simpa only [reduceAt, Ideal.Quotient.eq_zero_iff_mem, primeIdeal, principal_mem] using
    (Iff.of_eq (congrArg (· = 0) he))

private lemma embedded_det (g : Group) : (g.val.map embedding).det = 1 := by
  change (embedding.toRingHom.mapMatrix g.val).det = 1
  rw [← RingHom.map_det]
  exact (congrArg embedding g.property).trans (map_one embedding)

private lemma rowHeight_action (v : PrimitiveRow) (g : Group) {p : Coordinates}
    (hp : p ∈ upper) :
    rowHeight (embedding (v.val 0)) (embedding (v.val 1)) (integralAction g p) =
    rowHeight (embedding ((move v g).val 0)) (embedding ((move v g).val 1)) p := by
  obtain ⟨a, ha₀, ha₁⟩ := v.property.exists_SL2_row 1
  have ha : (fun j => a.val 1 j) = v.val := by
    funext j
    fin_cases j
    · exact ha₀
    · exact ha₁
  have hmul : (a * g).val.map embedding = a.val.map embedding * g.val.map embedding := by
    ext i j
    exact RingHom.map_matrix_mul a.val g.val i j embedding.toRingHom
  have hv (j : Fin 2) : (a * g).val.map embedding 1 j = embedding ((move v g).val j) := by
    change embedding ((a.val * g.val) 1 j) = _
    congr 1
    change ((fun i => a.val 1 i) ᵥ* g.val) j = (v.val ᵥ* g.val) j
    rw [ha]
  have hheight := Hyperbolic.Implementation.heightFormula (a.val.map embedding)
    (integralAction g p) (embedded_det a)
    ((Hyperbolic.Implementation.actionFormula _ p (embedded_det g) hp).1)
  rw [Matrix.map_apply, Matrix.map_apply, ha₀, ha₁] at hheight
  rw [← hheight]
  change action (a.val.map embedding) (action (g.val.map embedding) p) 2 = _
  rw [← Hyperbolic.Implementation.actionLaws.2 _ _ p (embedded_det a) (embedded_det g) hp,
    ← hmul, Hyperbolic.Implementation.heightFormula _ p (embedded_det (a * g)) hp, hv, hv]

private def moveEquiv (g : Group) : PrimitiveRow ≃ PrimitiveRow where
  toFun v := move v g
  invFun v := move v g⁻¹
  left_inv v := by
    change move (move v g) g⁻¹ = v
    rw [move_mul, mul_inv_cancel, move_one]
  right_inv v := by
    change move (move v g⁻¹) g = v
    rw [move_mul, inv_mul_cancel, move_one]

private lemma series_action (w : Weight) (g : Group) {p : Coordinates} (hp : p ∈ upper)
    (s : ℂ) (hw : ∀ v, w (move v g⁻¹) = w v) :
    series w (integralAction g p) s = series w p s := by
  unfold series
  rw [← (moveEquiv g⁻¹).tsum_eq (f := fun v => summand w s v (integralAction g p))]
  apply tsum_congr
  intro v
  change summand w s (move v g⁻¹) (integralAction g p) = _
  unfold summand kernelTerm
  rw [hw, rowHeight_action _ _ hp, move_mul, inv_mul_cancel, move_one]

private lemma finite_residue_level {m : Integer} (hm : m ≠ 0) :
    Finite (Integer ⧸ principal m) :=
  Symbols.finite_residue ⟨principal m, (principal_nonzero m).mpr hm⟩

private lemma finite_cubeRoot : Finite CubeRoot :=
  Finite.of_equiv _ (rootsOfUnityEquivNthRoots ℂ 3).symm

private lemma upperShear_inverse (t : Integer) :
    (upperShear t)⁻¹ = upperShear (-t) := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  change (!![1, -t; 0, 1] : Matrix (Fin 2) (Fin 2) Integer) * !![1, t; 0, 1] = 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma reduce_shear {m t : Integer} (ht : m ∣ t) :
    reducedGroup m (upperShear t) = 1 := by
  have hz : reduceAt m t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((principal_mem _ _).mpr ht)
  apply Subtype.ext
  change (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) Integer).map (reduceAt m) = 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hz]

private lemma reduced_row_fixed {m : Integer} {g : Group} (hg : reducedGroup m g = 1)
    (v : PrimitiveRow) : rowResidue m (move v g) = rowResidue m v := by
  rw [rowResidue_move]
  exact (congrArg (fun x : SpecialLinearGroup (Fin 2) (Integer ⧸ principal m) =>
    rowResidue m v ᵥ* x.val) hg).trans (Matrix.vecMul_one _)

private lemma ratio_of_monomial_fixed {m : Integer}
    (ρ : Group →* Equiv.Perm (ResidueRows m × CubeRoot)) (hρ : MonomialFormula m ρ)
    {g : Group} (hg : ρ g = 1) (v : PrimitiveRow) : W (move v g⁻¹).val = W v.val := by
  have h := (hρ g v (move v g⁻¹) rfl 1).2
  rw [hg] at h
  have he : (1 : ℂ) = ratio v.val g⁻¹ := by simpa using h
  change 1 = W (move v g⁻¹).val / W v.val at he
  simpa using ((eq_div_iff (W_ne_zero v)).mp he).symm

private def PreservedByResidues (m : Integer) (w : Weight) : Prop :=
  ∀ v w' : PrimitiveRow, rowResidue m v = rowResidue m w' → W v.val = W w'.val → w v = w w'

private lemma eWeight_preserved {m : Integer} (hm : level ∣ m) (ν : Character) :
    PreservedByResidues m (eWeight ν) := by
  intro v w he hW
  unfold eWeight
  rw [hW, character_residue hm ν (congrFun he 0)]

private lemma uWeight_preserved {m : Integer} (hm : level ∣ m) (π : PrimaryPrime)
    (hπ : π.val ∣ m) (ν : Character) : PreservedByResidues m (uWeight ν π) := by
  intro v w he hW
  unfold uWeight
  rw [eWeight_preserved hm ν v w he hW, symbol_residue π hπ (congrFun he 0)]

private lemma vWeight_preserved {m : Integer} (hm : level ∣ m) (π : PrimaryPrime)
    (hπ : π.val ∣ m) (ν : Character) : PreservedByResidues m (vWeight ν π) := by
  intro v w he hW
  unfold vWeight
  rw [divisibility_residue π hπ (congrFun he 0), eWeight_preserved hm ν v w he hW,
    symbol_residue π hπ (congrFun he 1)]

private lemma subgroup_of_residues (hres : KubSpec.residueStatement)
    (hshear : KubSpec.shearStatement) {m : Integer} (hm : level ∣ m) (hn : m ≠ 0)
    (S : Set Series)
    (hS : ∀ f ∈ S, ∃ w : Weight, f = series w ∧ PreservedByResidues m w) :
    invariantStatement m S := by
  let := finite_residue_level hn
  let := finite_cubeRoot
  let ρ := monomialRepresentation hres hm
  have hρ := monomialRepresentation_formula hres hm
  let H := ρ.ker ⊓ (reducedGroup m).ker
  let : Finite (Equiv.Perm (ResidueRows m × CubeRoot)) :=
    Finite.of_injective _ (show Function.Injective Equiv.toFun from fun _ _ h => Equiv.ext (congrFun h))
  let : Finite (SpecialLinearGroup (Fin 2) (Integer ⧸ principal m)) :=
    Finite.of_injective _ (show Function.Injective Subtype.val from Subtype.val_injective)
  refine ⟨ρ, H, hρ, inferInstance, rfl, inferInstance, inferInstance, ?_, ?_⟩
  · intro t ht g
    have red := reduce_shear ht
    have redInv : reducedGroup m (upperShear t)⁻¹ = 1 := by rw [map_inv, red, inv_one]
    have hmono : ρ (upperShear t) = 1 := by
      apply Equiv.ext
      intro x
      obtain ⟨r, ζ⟩ := x
      rw [← residueRow_liftedRow r]
      let v := liftedRow r
      change ρ (upperShear t) (residueRow m v, ζ) = (residueRow m v, ζ)
      obtain ⟨hr, hz⟩ := hρ (upperShear t) v (move v (upperShear t)⁻¹) rfl ζ
      have hrow : residueRow m (move v (upperShear t)⁻¹) = residueRow m v :=
        Subtype.ext (reduced_row_fixed redInv v)
      refine Prod.ext (hr.trans hrow) (cubeRoot_ext ?_)
      rw [hz, upperShear_inverse, hshear (-t) (dvd_neg.mpr (hm.trans ht)) v.val v.property,
        mul_one]
    have hmem : upperShear t ∈ H := ⟨hmono, red⟩
    exact Subgroup.Normal.conj_mem inferInstance _ hmem g
  · intro f hf g hg s _ p hp
    obtain ⟨w, rfl, hw⟩ := hS f hf
    obtain ⟨hg₁, hg₂⟩ := hg
    change ρ g = 1 at hg₁
    change reducedGroup m g = 1 at hg₂
    have redInv : reducedGroup m g⁻¹ = 1 := by rw [map_inv, hg₂, inv_one]
    exact series_action w g hp s fun v =>
      hw _ _ (reduced_row_fixed redInv v) (ratio_of_monomial_fixed ρ hρ hg₁ v)

theorem common_normal_subgroup_conditional (hres : KubSpec.residueStatement)
    (hshear : KubSpec.shearStatement) : commonGroupStatement := by
  intro ν π
  have hR : level ∣ level * π.val := dvd_mul_right _ _
  have hπ : π.val ∣ level * π.val := dvd_mul_left _ _
  have hn : level * π.val ≠ 0 := mul_ne_zero (by decide) π.property.2.ne_zero
  apply subgroup_of_residues hres hshear hR hn
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨eWeight ν, rfl, eWeight_preserved hR ν⟩
  · exact ⟨uWeight ν π, rfl, uWeight_preserved hR π hπ ν⟩
  · exact ⟨vWeight ν π, rfl, vWeight_preserved hR π hπ ν⟩

theorem base_normal_subgroup_conditional (hres : KubSpec.residueStatement)
    (hshear : KubSpec.shearStatement) : baseGroupStatement := by
  intro ν
  apply subgroup_of_residues hres hshear (dvd_refl level) (by decide)
  intro f hf
  obtain rfl := Set.mem_singleton_iff.mp hf
  exact ⟨eWeight ν, rfl, eWeight_preserved (dvd_refl level) ν⟩


private lemma primary_nonzero {x : Integer} (hx : IsPrimary x) : x ≠ 0 :=
  fun h => primary_not_lambda hx (h ▸ dvd_zero _)

private def primaryDenominator (x : Integer) (hx : IsPrimary x) : NonzeroIdeal :=
  ⟨principal x, (principal_nonzero x).mpr (primary_nonzero hx)⟩

private lemma primaryIdeal_eq {x : Integer} (hx : IsPrimary x) :
    KubSpec.primaryIdeal x = primaryDenominator x hx := by
  obtain ⟨u, k, c, _, hg, hfac⟩ := primaryIdeal_witness (primary_nonzero hx)
  cases k with
  | zero =>
    apply Subtype.ext
    change (KubSpec.primaryIdeal x).val = principal x
    rw [← hg, hfac, pow_zero, mul_one]
    exact (Ideal.span_singleton_mul_left_unit u.isUnit c).symm
  | succ k =>
    exfalso
    apply primary_not_lambda hx
    use (u : Integer) * ramifiedInteger ^ k * c
    rw [hfac, pow_succ]
    ring

private lemma W_primary (v : PrimitiveRow) (h : IsPrimary (v.val 0)) :
    W v.val = cubicSymbol (primaryDenominator (v.val 0) h) (v.val 1) := by
  by_cases hz : v.val 1 = 0
  · have hu : IsUnit (v.val 0) := isCoprime_zero_right.mp (hz ▸ v.property)
    have htop : (primaryDenominator (v.val 0) h).val = ⊤ :=
      (Ideal.span_singleton_eq_top).mpr hu
    exact (ite_eq_left (Or.inr hz)).trans (Symbols.symbol_unit_denominator _ _ _ _ htop).symm
  · simp [W, KubSpec.J, primary_nonzero h, hz, primary_not_lambda h, primaryIdeal_eq h]

private lemma shear_first (v : PrimitiveRow) (t : Integer) :
    (move v (upperShear t)).val 0 = v.val 0 := by
  simp [move, rowMul, upperShear, Matrix.vecHead, Matrix.vecTail]

private lemma shear_second (v : PrimitiveRow) (t : Integer) :
    (move v (upperShear t)).val 1 = v.val 0 * t + v.val 1 := by
  simp [move, rowMul, upperShear, Matrix.vecHead, Matrix.vecTail]

private lemma eWeight_shear (ν : Character) (t : Integer) (v : PrimitiveRow) :
    eWeight ν (move v (upperShear t)) = eWeight ν v := by
  have hc := shear_first v t
  by_cases h : IsPrimary (v.val 0)
  · have h' : IsPrimary ((move v (upperShear t)).val 0) := hc ▸ h
    unfold eWeight
    rw [W_primary _ h, W_primary _ h', shear_second]
    simp only [primaryDenominator, hc]
    congr 1
    apply Symbols.symbol_mk_eq
    apply reduceAt_eq_iff.mpr
    rw [add_sub_cancel_right]
    exact dvd_mul_right _ _
  · simp [eWeight, hc, characterValue, h]

private lemma uWeight_shear (ν : Character) (π : PrimaryPrime) (t : Integer) (v : PrimitiveRow) :
    uWeight ν π (move v (upperShear t)) = uWeight ν π v := by
  simp only [uWeight, eWeight_shear, shear_first]

private lemma vWeight_shear (ν : Character) (π : PrimaryPrime) (t : Integer) (v : PrimitiveRow) :
    vWeight ν π (move v (upperShear t)) = vWeight ν π v := by
  unfold vWeight
  rw [shear_first, eWeight_shear, shear_second]
  split_ifs with hd
  · congr 2
    apply Symbols.symbol_mk_eq
    apply reduceAt_eq_iff.mpr
    rw [add_sub_cancel_right]
    exact hd.trans (dvd_mul_right _ _)
  · rfl

private lemma height_translate (v : PrimitiveRow) (t : Integer) (p : Coordinates) :
    rowHeight (embedding (v.val 0)) (embedding (v.val 1)) (translate t p) =
    rowHeight (embedding ((move v (upperShear t)).val 0))
      (embedding ((move v (upperShear t)).val 1)) p := by
  have h : horizontal (translate t p) = horizontal p + embedding t := by
    apply Complex.ext <;> rfl
  have hy : translate t p 2 = p 2 := rfl
  rw [rowHeight, rowHeight, h, hy, shear_first, shear_second, map_add, map_mul, mul_add,
    add_assoc]

private lemma series_periodic (w : Weight)
    (hw : ∀ (t : Integer) (v : PrimitiveRow), w (move v (upperShear t)) = w v) :
    PeriodicAtInfinity (series w) := by
  intro s _ p _ t
  unfold series
  rw [← (moveEquiv (upperShear t)⁻¹).tsum_eq
    (f := fun v => summand w s v (translate t p))]
  apply tsum_congr
  intro v
  change summand w s (move v (upperShear t)⁻¹) (translate t p) = _
  unfold summand kernelTerm
  rw [height_translate, move_mul, inv_mul_cancel, move_one, upperShear_inverse, hw]

theorem periodicity_at_infinity_conditional : periodicityStatement := by
  intro ν
  refine ⟨series_periodic _ (eWeight_shear ν), fun π => ⟨?_, ?_⟩⟩
  · exact series_periodic _ (uWeight_shear ν π)
  · exact series_periodic _ (vWeight_shear ν π)


open Set Filter
open scoped Topology ContDiff

private lemma locally_differentiate_series {ι : Type*} (f : ι → Coordinates → ℂ)
    (B : Set Coordinates) (ho : IsOpen B) (hc : IsPreconnected B)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) B) (b : ℕ → ι → ℝ)
    (hb : ∀ n, Summable (b n))
    (hbound : ∀ n i x, x ∈ B → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ b n i) :
    ContDiffOn ℝ ∞ (fun x => ∑' i, f i x) B ∧
      ∀ n x, x ∈ B → iteratedFDeriv ℝ n (fun x => ∑' i, f i x) x =
        ∑' i, iteratedFDeriv ℝ n (f i) x := by
  have hs (n : ℕ) (x : Coordinates) (hx : x ∈ B) :
      Summable fun i => iteratedFDeriv ℝ n (f i) x :=
    Summable.of_norm_bounded (hb n) fun i => hbound n i x hx
  have hd (n : ℕ) (x : Coordinates) (hx : x ∈ B) :
      HasFDerivAt (fun y => ∑' i, iteratedFDeriv ℝ n (f i) y)
        (∑' i, fderiv ℝ (iteratedFDeriv ℝ n (f i)) x) x := by
    apply hasFDerivAt_tsum_of_isPreconnected (hb (n + 1)) ho hc _ _ hx (hs n x hx) hx
    · intro i y hy
      have hcont := (hf i).contDiffAt (ho.mem_nhds hy)
      exact (hcont.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).hasFDerivAt
    · intro i y hy
      rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
      exact hbound (n + 1) i y hy
  have he (n : ℕ) : EqOn (iteratedFDeriv ℝ n (fun x => ∑' i, f i x))
      (fun x => ∑' i, iteratedFDeriv ℝ n (f i) x) B := by
    induction n with
    | zero =>
      intro x _
      simp_rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ Coordinates ℂ).symm.toContinuousLinearEquiv.map_tsum
    | succ n ih =>
      intro x hx
      have hEq := (ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      rw [hEq, (hd n x hx).fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) => Coordinates) ℂ).symm.toContinuousLinearEquiv.map_tsum
  refine ⟨?_, fun n x hx => he n hx⟩
  rw [contDiffOn_iff_continuousOn_differentiableOn ho.uniqueDiffOn]
  refine ⟨fun n _ x hx => ?_, fun n _ x hx => ?_⟩
  · refine ((hd n x hx).continuousAt.congr ?_).continuousWithinAt
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [iteratedFDerivWithin_of_isOpen n ho hy, he n hy]
  · refine ((hd n x hx).differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [iteratedFDerivWithin_of_isOpen n ho hy, he n hy]


open private horizontalL horizontalL_apply upper_open from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace

private abbrev HeightParameters := (ℂ × ℂ) × Coordinates
private abbrev SpectralHeightParameters := (ℂ × (ℂ × ℂ)) × Coordinates

private def jointHeightFamily (x : SpectralHeightParameters) : ℂ :=
  (rowHeight x.1.2.1 x.1.2.2 x.2 : ℂ) ^ x.1.1

private def heightFamily (s : ℂ) (x : HeightParameters) : ℂ :=
  jointHeightFamily ((s, x.1), x.2)

private lemma height_denominator_pos {a : ℂ × ℂ} (ha : a ≠ 0) {p : Coordinates}
    (hp : p ∈ upper) :
    0 < normSquared (a.1 * horizontal p + a.2) + normSquared a.1 * p 2 ^ 2 := by
  have hy : 0 < p 2 := hp
  by_cases h : a.1 = 0
  · have h₂ : a.2 ≠ 0 := fun h₂ => ha (Prod.ext h h₂)
    simpa [h, normSquared] using sq_pos_of_pos (norm_pos_iff.mpr h₂)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_pos_of_pos hy))

private lemma height_pos {a : ℂ × ℂ} (ha : a ≠ 0) {p : Coordinates} (hp : p ∈ upper) :
    0 < rowHeight a.1 a.2 p :=
  div_pos hp (height_denominator_pos ha hp)

private lemma normSquared_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → ℂ} {x : D} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => normSquared (f y)) x := by
  have hre : ContDiffAt ℝ ∞ (fun y => (f y).re) x := Complex.reCLM.contDiff.contDiffAt.comp x hf
  have him : ContDiffAt ℝ ∞ (fun y => (f y).im) x := Complex.imCLM.contDiff.contDiffAt.comp x hf
  simpa only [normSquared, Complex.sq_norm, Complex.normSq_apply] using
    (hre.mul hre).add (him.mul him)

private lemma cpow_variable_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → ℝ} {g : D → ℂ} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (f y : ℂ) ^ g y) x := by
  have hlog : ContDiffAt ℝ ∞ (fun y => (Real.log (f y) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hf.log hp.ne')
  apply (hlog.mul hg).cexp.congr_of_eventuallyEq
  have hpos : ∀ᶠ y in 𝓝 x, 0 < f y := hf.continuousAt.eventually (eventually_gt_nhds hp)
  filter_upwards [hpos] with y hy
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log hy.le]

private lemma cpow_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → ℝ} {x : D} (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < f x) (s : ℂ) :
    ContDiffAt ℝ ∞ (fun y => (f y : ℂ) ^ s) x :=
  cpow_variable_smooth hf hp contDiffAt_const

private lemma jointHeightFamily_smooth (x : SpectralHeightParameters)
    (ha : x.1.2 ≠ 0) (hp : x.2 ∈ upper) : ContDiffAt ℝ ∞ jointHeightFamily x := by
  have hz : ContDiffAt ℝ ∞ (fun q : SpectralHeightParameters => horizontal q.2) x := by
    simp only [← horizontalL_apply]
    exact horizontalL.contDiff.contDiffAt.comp x (by fun_prop)
  have hC : ContDiffAt ℝ ∞ (fun q : SpectralHeightParameters => q.1.2.1) x := by fun_prop
  have hD : ContDiffAt ℝ ∞ (fun q : SpectralHeightParameters => q.1.2.2) x := by fun_prop
  have hy : ContDiffAt ℝ ∞ (fun q : SpectralHeightParameters => q.2 2) x := by fun_prop
  exact cpow_variable_smooth (hy.div ((normSquared_smooth ((hC.mul hz).add hD)).add
    ((normSquared_smooth hC).mul (hy.pow 2))) (height_denominator_pos ha hp).ne')
    (height_pos ha hp) (by fun_prop)

private lemma heightFamily_smooth (s : ℂ) (x : HeightParameters)
    (ha : x.1 ≠ 0) (hp : x.2 ∈ upper) : ContDiffAt ℝ ∞ (heightFamily s) x := by
  exact (jointHeightFamily_smooth ((s, x.1), x.2) ha hp).comp x
    (show ContDiffAt ℝ ∞ (fun y : HeightParameters => ((s,y.1),y.2)) x by fun_prop)

private lemma primitive_parameter_ne_zero (v : PrimitiveRow) :
    (embedding (v.val 0), embedding (v.val 1)) ≠ (0 : ℂ × ℂ) := by
  intro h
  have h₀ : v.val 0 = 0 :=
    embedding_injective ((congrArg Prod.fst h).trans (map_zero embedding).symm)
  have h₁ : v.val 1 = 0 :=
    embedding_injective ((congrArg Prod.snd h).trans (map_zero embedding).symm)
  obtain ⟨a, b, hab⟩ := v.property
  rw [h₀, h₁, mul_zero, mul_zero, add_zero] at hab
  exact zero_ne_one hab

private lemma primitive_kernel_smooth (s : ℂ) (v : PrimitiveRow) {p : Coordinates}
    (hp : p ∈ upper) : ContDiffAt ℝ ∞ (fun q => kernelTerm v q s) p := by
  exact (heightFamily_smooth s (_, p) (primitive_parameter_ne_zero v) hp).comp p
    ((contDiffAt_const).prodMk (contDiffAt_id) :
      ContDiffAt ℝ ∞ (fun q => ((embedding (v.val 0), embedding (v.val 1)), q)) p)

private lemma kernel_height_rescale {a : ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    (p : Coordinates) :
    rowHeight ((r : ℂ) * a.1) ((r : ℂ) * a.2) p =
      (r ^ 2)⁻¹ * rowHeight a.1 a.2 p := by
  simp only [rowHeight, normSquared, mul_assoc (r : ℂ), ← mul_add, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  rw [show r ^ 2 * ‖a.1 * horizontal p + a.2‖ ^ 2 +
    r ^ 2 * ‖a.1‖ ^ 2 * p 2 ^ 2 =
    r ^ 2 * (‖a.1 * horizontal p + a.2‖ ^ 2 + ‖a.1‖ ^ 2 * p 2 ^ 2) by ring]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring


private lemma height_section_derivative_le (s : ℂ) (n : ℕ) (a : ℂ × ℂ)
    (ha : a ≠ 0) (p : Coordinates) (hp : p ∈ upper) :
    ‖iteratedFDeriv ℝ n (fun q => heightFamily s (a, q)) p‖ ≤
      ‖iteratedFDeriv ℝ n jointHeightFamily ((s,a), p)‖ := by
  let L := ContinuousLinearMap.inr ℝ (ℂ × (ℂ × ℂ)) Coordinates
  let A : Set SpectralHeightParameters := {x | x.1.2 ≠ 0} ∩ Prod.snd ⁻¹' upper
  have hA : IsOpen A :=
    (isOpen_ne_fun (continuous_snd.comp continuous_fst) continuous_const).inter
      (upper_open.preimage continuous_snd)
  have hs : ContDiffOn ℝ ∞ jointHeightFamily A :=
    fun x hx => (jointHeightFamily_smooth x hx.1 hx.2).contDiffWithinAt
  let B := (fun x : SpectralHeightParameters => x + ((s,a), 0)) ⁻¹' A
  have hB : IsOpen B := hA.preimage (continuous_id.add continuous_const)
  have hpre : IsOpen (L ⁻¹' B) := hB.preimage L.continuous
  have hLp : L p ∈ B := by
    change ((0 : ℂ × (ℂ × ℂ)) + (s,a), p + 0) ∈ A
    simpa only [zero_add, add_zero] using (show ((s,a),p) ∈ A from ⟨ha, hp⟩)
  let f : SpectralHeightParameters → ℂ := fun q => jointHeightFamily (q + ((s,a), 0))
  have hf : ContDiffOn ℝ ∞ f B :=
    hs.comp ((contDiff_id.add contDiff_const).contDiffOn) (fun _ h => h)
  have hc : (fun q => heightFamily s (a, q)) = f ∘ L := by
    funext q
    change jointHeightFamily ((s,a),q) =
      jointHeightFamily ((0 : ℂ × (ℂ × ℂ)) + (s,a), q + 0)
    rw [zero_add, add_zero]
  rw [hc, ← iteratedFDerivWithin_of_isOpen n hpre hLp,
    L.iteratedFDerivWithin_comp_right hf hB.uniqueDiffOn hpre.uniqueDiffOn hLp (by simp),
    iteratedFDerivWithin_of_isOpen n hB hLp]
  have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := jointHeightFamily) n ((s,a), 0) (L p)
  change iteratedFDeriv ℝ n f (L p) = _ at he
  rw [he, show L p + ((s,a), 0) = ((s,a), p) by simp [L]]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le (𝕜 := ℝ) _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  calc
    (∏ _ : Fin n, ‖L‖) ≤ ∏ _ : Fin n, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ (ℂ × (ℂ × ℂ)) Coordinates)
    _ = 1 := by simp

private lemma height_family_compact_bound (n : ℕ) {K : Set Coordinates} {J : Set ℂ}
    (hK : IsCompact K) (hKu : K ⊆ upper) (hJ : IsCompact J) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℂ) (a : ℂ × ℂ) (p : Coordinates),
      s ∈ J → ‖a‖ = 1 → p ∈ K →
      ‖iteratedFDeriv ℝ n (fun q => heightFamily s (a,q)) p‖ ≤ B := by
  let L := (J ×ˢ Metric.sphere (0 : ℂ × ℂ) 1) ×ˢ K
  have hL : IsCompact L := (hJ.prod (isCompact_sphere _ _)).prod hK
  have hs : ∀ x ∈ L, ContDiffAt ℝ ∞ jointHeightFamily x := by
    intro x hx
    have he : ‖x.1.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx.1.2
    exact jointHeightFamily_smooth x (fun h => by simp [h] at he) (hKu hx.2)
  have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ n jointHeightFamily x‖) L := by
    intro x hx
    exact ((hs x hx).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := hL.bddAbove_image hc
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro s a p hj ha hp
  have hmem : ((s,a), p) ∈ L :=
    ⟨⟨hj, by simpa [Metric.mem_sphere, dist_zero_right] using ha⟩, hp⟩
  exact (height_section_derivative_le s n a (fun h => by simp [h] at ha) p (hKu hp)).trans
    ((hB (mem_image_of_mem _ hmem)).trans (le_max_right _ _))

private def rowCoordinates (v : PrimitiveRow) : Fin 4 → ℤ :=
  ![(v.val 0).re, (v.val 0).im, (v.val 1).re, (v.val 1).im]

private lemma rowCoordinates_injective : Function.Injective rowCoordinates := by
  intro v w h
  apply Subtype.ext
  funext i
  fin_cases i
  · exact QuadraticAlgebra.ext (congrFun h 0) (congrFun h 1)
  · exact QuadraticAlgebra.ext (congrFun h 2) (congrFun h 3)

private abbrev CoordinateLattice :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))

private def latticeRow (v : PrimitiveRow) : CoordinateLattice :=
  ⟨fun i => (rowCoordinates v i : ℝ),
    ((Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ _).mpr (fun i =>
      ⟨rowCoordinates v i, by simp⟩)⟩

private lemma latticeRow_injective : Function.Injective latticeRow := by
  intro v w h
  apply rowCoordinates_injective
  funext i
  have he : (rowCoordinates v i : ℝ) = (rowCoordinates w i : ℝ) :=
    congrArg (fun x : CoordinateLattice => x.val i) h
  exact_mod_cast he

private lemma latticeRow_ne_zero (v : PrimitiveRow) : latticeRow v ≠ 0 := by
  intro hx
  have h (i : Fin 4) : rowCoordinates v i = 0 := by
    have he : (rowCoordinates v i : ℝ) = 0 :=
      congrArg (fun x : CoordinateLattice => x.val i) hx
    exact_mod_cast he
  have h₀ : v.val 0 = 0 := QuadraticAlgebra.ext (h 0) (h 1)
  have h₁ : v.val 1 = 0 := QuadraticAlgebra.ext (h 2) (h 3)
  have he : (embedding (v.val 0), embedding (v.val 1)) = (0 : ℂ × ℂ) := by
    simp [h₀, h₁]
  exact primitive_parameter_ne_zero v he

private lemma abs_re_im_le (x : Integer) :
    |(x.re : ℝ)| ≤ 2 * ‖embedding x‖ ∧ |(x.im : ℝ)| ≤ 2 * ‖embedding x‖ := by
  have h := (embedding_norm x).1.trans (embedding_norm x).2
  change ‖embedding x‖ ^ 2 = _ at h
  constructor <;> apply abs_le_of_sq_le_sq _ (by positivity) <;>
    nlinarith [sq_nonneg ((x.re : ℝ) - x.im), sq_nonneg (x.re : ℝ), sq_nonneg (x.im : ℝ)]

private def rowSize (v : PrimitiveRow) : ℝ :=
  ‖(embedding (v.val 0), embedding (v.val 1))‖

private lemma rowSize_pos (v : PrimitiveRow) : 0 < rowSize v :=
  norm_pos_iff.mpr (primitive_parameter_ne_zero v)

private lemma latticeRow_norm_le (v : PrimitiveRow) : ‖latticeRow v‖ ≤ 2 * rowSize v := by
  change ‖(fun i : Fin 4 => (rowCoordinates v i : ℝ))‖ ≤ _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (rowSize_pos v).le)]
  have h₀ : ‖embedding (v.val 0)‖ ≤ rowSize v := le_max_left _ _
  have h₁ : ‖embedding (v.val 1)‖ ≤ rowSize v := le_max_right _ _
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (abs_re_im_le (v.val 0)).1.trans (by gcongr)
  · exact (abs_re_im_le (v.val 0)).2.trans (by gcongr)
  · exact (abs_re_im_le (v.val 1)).1.trans (by gcongr)
  · exact (abs_re_im_le (v.val 1)).2.trans (by gcongr)

private lemma summable_rowSize (s : ℂ) (hs : 2 < s.re) :
    Summable fun v => rowSize v ^ (-2 * s.re) := by
  let r : ℝ := -2 * s.re
  have hr : r < -4 := by dsimp [r]; linarith
  have hrank : Module.finrank ℤ CoordinateLattice = 4 := by
    rw [ZLattice.rank ℝ]
    simp
  have hl := ZLattice.summable_norm_rpow CoordinateLattice r (by rw [hrank]; exact hr)
  have hl' : Summable (fun v : PrimitiveRow => ‖latticeRow v‖ ^ r) :=
    hl.comp_injective latticeRow_injective
  have h := hl'.mul_left ((1 / 2 : ℝ) ^ r)
  refine h.of_nonneg_of_le (fun v => Real.rpow_nonneg (rowSize_pos v).le _) fun v => ?_
  rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (norm_pos_iff.mpr (latticeRow_ne_zero v)))
    (by linarith [latticeRow_norm_le v]) (by linarith)


private lemma characterValue_norm {ν : Character} {c : Integer} (hc : IsPrimary c) :
    ‖characterValue ν c‖ = 1 := by
  rw [characterValue, dite_eq_left hc]
  apply Complex.norm_eq_one_of_pow_eq_one (n := 3) _ (by decide)
  have h := congrArg (fun x : primaryResidues => (ν x : ℂ))
    (primary_cube (primaryClass c hc))
  simpa using h

private lemma characterValue_norm_le (ν : Character) (c : Integer) :
    ‖characterValue ν c‖ ≤ 1 := by
  by_cases hc : IsPrimary c
  · exact (characterValue_norm hc).le
  · simp [characterValue, hc]

private lemma primeSymbol_norm_le (π : PrimaryPrime) (a : Integer) :
    ‖cubicSymbol (primeIdeal π) a‖ ≤ 1 := by
  have hP : (primeIdeal π).val.IsPrime :=
    Ideal.span_singleton_prime π.property.2.ne_zero |>.mpr π.property.2
  have h3 := primary_three_not_mem π.property.1 hP (Ideal.mem_span_singleton_self _)
  rw [cubicSymbol, Symbols.symbol_prime_power 3 1 _ _ 1 a hP (by simp)]
  by_cases ha : a ∈ (primeIdeal π).val
  · simp [localSymbolPower, ha]
  · simp only [pow_one, localSymbolPower, ite_eq_right ha, zpow_one]
    apply le_of_eq
    apply Complex.norm_eq_one_of_pow_eq_one (n := 3) _ (by decide)
    have hn : Ideal.Quotient.mk (primeIdeal π).val a ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp ha
    have hroot := (residue_root_spec (Or.inr (Or.inl rfl)) hP h3 hn).1
    simp only [residueSymbol, ← map_pow, hroot, map_one]

private lemma eWeight_norm_le (ν : Character) (v : PrimitiveRow) : ‖eWeight ν v‖ ≤ 1 := by
  rw [eWeight, norm_mul, Complex.norm_eq_one_of_pow_eq_one (W_pow v) (by decide), mul_one]
  exact characterValue_norm_le ν _

private lemma uWeight_norm_le (ν : Character) (π : PrimaryPrime) (v : PrimitiveRow) :
    ‖uWeight ν π v‖ ≤ 1 := by
  rw [uWeight, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (eWeight_norm_le ν v)).trans
    (primeSymbol_norm_le π _)

private lemma vWeight_norm_le (ν : Character) (π : PrimaryPrime) (v : PrimitiveRow) :
    ‖vWeight ν π v‖ ≤ 1 := by
  unfold vWeight
  split_ifs with hd
  · have hP : (primeIdeal π).val.IsPrime :=
      Ideal.span_singleton_prime π.property.2.ne_zero |>.mpr π.property.2
    have h3 := primary_three_not_mem π.property.1 hP (Ideal.mem_span_singleton_self _)
    have hs : cubicSymbol (primeIdeal π) (v.val 1) ^ 3 = 1 := by
      apply cubic_coprime_pow
      intro P hP' hle
      have he : (primeIdeal π).val = P.val :=
        (Residue.prime_residue _ hP).1.eq_of_le hP'.ne_top hle
      rw [← he]
      refine ⟨h3, ?_⟩
      intro hm
      obtain ⟨a,b,hab⟩ := v.property
      have hm₀ : v.val 0 ∈ (primeIdeal π).val := (principal_mem _ _).mpr hd
      exact hP.ne_top ((primeIdeal π).val.eq_top_iff_one.mpr (hab ▸
        (primeIdeal π).val.add_mem
          ((primeIdeal π).val.mul_mem_left a hm₀) ((primeIdeal π).val.mul_mem_left b hm)))
    rw [norm_mul, norm_mul, norm_inv, norm_inv, characterValue_norm π.property.1,
      Complex.norm_eq_one_of_pow_eq_one hs (by decide), inv_one, mul_one, mul_one]
    exact eWeight_norm_le ν v
  · simp

private lemma kernel_compact_estimate (n : ℕ) {K : Set Coordinates} {J : Set ℂ}
    (hK : IsCompact K) (hKu : K ⊆ upper) (hJ : IsCompact J) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : PrimitiveRow) (p : Coordinates) (s : ℂ), p ∈ K → s ∈ J →
      ‖iteratedFDeriv ℝ n (fun q => kernelTerm v q s) p‖ ≤ B * rowSize v ^ (-2 * s.re) := by
  obtain ⟨B, hB, hbound⟩ := height_family_compact_bound n hK hKu hJ
  refine ⟨B, hB, fun v p s hp hj => ?_⟩
  let a : ℂ × ℂ := (embedding (v.val 0), embedding (v.val 1))
  let r := rowSize v
  let a' : ℂ × ℂ := ((r : ℂ)⁻¹ * a.1, (r : ℂ)⁻¹ * a.2)
  have hr := rowSize_pos v
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hunit : ‖a'‖ = 1 := by
    change ‖(r : ℂ)⁻¹ • a‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      show ‖a‖ = r from rfl, inv_mul_cancel₀ hr.ne']
  have hna' : a' ≠ 0 := fun h => by simp [h] at hunit
  let c := (((r ^ 2)⁻¹ : ℝ) : ℂ) ^ s
  have hl : (fun q => kernelTerm v q s) =ᶠ[𝓝 p] fun q => c • heightFamily s (a', q) := by
    filter_upwards [upper_open.mem_nhds (hKu hp)] with q hq
    have hscale := kernel_height_rescale (a := a') hr q
    have hscale₁ : (r : ℂ) * a'.1 = a.1 := by simp [a', hc]
    have hscale₂ : (r : ℂ) * a'.2 = a.2 := by simp [a', hc]
    rw [hscale₁, hscale₂] at hscale
    change (rowHeight a.1 a.2 q : ℂ) ^ s = c * (rowHeight a'.1 a'.2 q : ℂ) ^ s
    rw [hscale, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (height_pos hna' hq).le]
  have hsm : ContDiffAt ℝ ∞ (fun q => heightFamily s (a', q)) p :=
    (heightFamily_smooth s (a',p) hna' (hKu hp)).comp p
      ((contDiffAt_const).prodMk contDiffAt_id :
        ContDiffAt ℝ ∞ (fun q => (a',q)) p)
  have hn : ‖c‖ = r ^ (-2 * s.re) := by
    dsimp [c]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hr.le,
      ← Real.rpow_neg hr.le]
    rw [neg_mul]
    rfl
  rw [(hl.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_smul_apply'
    (hsm.of_le (by simp)), norm_smul, hn, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hbound s a' p hj hunit hp) (Real.rpow_nonneg hr.le _)

private lemma normal_for_bounded_weight (w : Weight) (hw : ∀ v, ‖w v‖ ≤ 1)
    (s : ℂ) (hs : 2 < s.re) : NormalSpatial w s := by
  have hsm (v : PrimitiveRow) : ContDiffOn ℝ ∞ (summand w s v) upper := by
    intro p hp
    exact (contDiffAt_const.mul (primitive_kernel_smooth s v hp)).contDiffWithinAt
  have hmaj (K : Set Coordinates) (hK : IsCompact K) (hKu : K ⊆ upper) (n : ℕ) :
      ∃ b : PrimitiveRow → ℝ, Summable b ∧
        ∀ v p, p ∈ K → ‖iteratedFDeriv ℝ n (summand w s v) p‖ ≤ b v := by
    obtain ⟨B, hB, hbound⟩ := kernel_compact_estimate n hK hKu (J := {s}) isCompact_singleton
    refine ⟨fun v => B * rowSize v ^ (-2 * s.re), (summable_rowSize s hs).mul_left B, ?_⟩
    intro v p hp
    change ‖iteratedFDeriv ℝ n (fun q => w v • kernelTerm v q s) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((primitive_kernel_smooth s v (hKu hp)).of_le
      (by simp)), norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw v)).trans (hbound v p s hp rfl)
  have hloc (p : Coordinates) (hp : p ∈ upper) :
      ∃ B, IsOpen B ∧ p ∈ B ∧ ContDiffOn ℝ ∞ (fun q => series w q s) B ∧
        ∀ n x, x ∈ B → iteratedFDeriv ℝ n (fun q => series w q s) x =
          ∑' v, iteratedFDeriv ℝ n (summand w s v) x := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (upper_open.mem_nhds hp)
    let B := Metric.ball p (r / 2)
    let K := Metric.closedBall p (r / 2)
    have hBK : B ⊆ K := Metric.ball_subset_closedBall
    have hKu : K ⊆ upper := (Metric.closedBall_subset_ball (by linarith)).trans hsub
    choose b hb hbound using hmaj K (isCompact_closedBall _ _) hKu
    have h := locally_differentiate_series (summand w s) B Metric.isOpen_ball
      (convex_ball _ _).isPreconnected (fun i => (hsm i).mono (hBK.trans hKu)) b hb
      (fun n i x hx => hbound n i x (hBK hx))
    exact ⟨B, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), h⟩
  refine ⟨hsm, hmaj, ?_, ?_⟩
  · intro p hp
    obtain ⟨B, hB, hpB, hdiff, _⟩ := hloc p hp
    exact (hdiff.contDiffAt (hB.mem_nhds hpB)).contDiffWithinAt
  · intro n p hp
    obtain ⟨B, _, hpB, _, he⟩ := hloc p hp
    exact he n p hpB

open private norm_positive from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private lemma rowSize_at_least_one (v : PrimitiveRow) : 1 ≤ rowSize v := by
  have hnorm (x : Integer) (hx : x ≠ 0) : 1 ≤ ‖embedding x‖ := by
    have h : (1 : ℝ) ≤ (x.norm : ℝ) := by exact_mod_cast (norm_positive hx)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [one_pow]
    change 1 ≤ normSquared (embedding x)
    rwa [(embedding_norm x).1]
  change 1 ≤ max ‖embedding (v.val 0)‖ ‖embedding (v.val 1)‖
  by_cases h : v.val 0 = 0
  · have h' : v.val 1 ≠ 0 := by
      intro he
      exact primitive_parameter_ne_zero v (by simp [h, he])
    exact (hnorm _ h').trans (le_max_right _ _)
  · exact (hnorm _ h).trans (le_max_left _ _)

private lemma uniform_normal_for_bounded_weight (w : Weight) (hw : ∀ v, ‖w v‖ ≤ 1) :
    UniformNormalSpatial w := by
  intro K J hK hKu hJ hJu n
  by_cases hJ' : J.Nonempty
  · obtain ⟨s₀, hs₀, hmin⟩ := hJ.exists_isMinOn hJ' Complex.continuous_re.continuousOn
    obtain ⟨B, hB, hbound⟩ := kernel_compact_estimate n hK hKu hJ
    refine ⟨fun v => B * rowSize v ^ (-2 * s₀.re),
      (summable_rowSize s₀ (hJu hs₀)).mul_left B, ?_⟩
    intro v p s hp hs
    change ‖iteratedFDeriv ℝ n (fun q => w v • kernelTerm v q s) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((primitive_kernel_smooth s v (hKu hp)).of_le
      (by simp)), norm_smul]
    have hre : s₀.re ≤ s.re := hmin hs
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hw v)).trans (hbound v p s hp hs)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (rowSize_at_least_one v) (by linarith)) hB)
  · refine ⟨0, summable_zero, ?_⟩
    exact fun _ _ x _ hx => False.elim (hJ' ⟨x, hx⟩)

theorem normal_convergence_conditional : convergenceStatement := by
  refine ⟨?_, ?_⟩
  · intro ν s hs
    exact ⟨normal_for_bounded_weight _ (eWeight_norm_le ν) s hs, fun π =>
      ⟨normal_for_bounded_weight _ (uWeight_norm_le ν π) s hs,
        normal_for_bounded_weight _ (vWeight_norm_le ν π) s hs⟩⟩
  · intro ν
    exact ⟨uniform_normal_for_bounded_weight _ (eWeight_norm_le ν), fun π =>
      ⟨uniform_normal_for_bounded_weight _ (uWeight_norm_le ν π),
        uniform_normal_for_bounded_weight _ (vWeight_norm_le ν π)⟩⟩

private def heightPower (s : ℂ) (p : Coordinates) : ℂ :=
  (p 2 : ℂ) ^ s

private lemma heightPower_smooth (s : ℂ) {p : Coordinates} (hp : p ∈ upper) :
    ContDiffAt ℝ ∞ (heightPower s) p :=
  cpow_smooth ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt) hp s

private lemma partial_heightPower (s : ℂ) (i : Fin 3) {p : Coordinates} (hp : p ∈ upper) :
    partialDerivative i (heightPower s) p =
      if i = 2 then s * heightPower (s - 1) p else 0 := by
  let Q : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hd : HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * (p 2 : ℂ) ^ (s - 1)) (Q p) :=
    (Complex.hasStrictDerivAt_cpow_const (c := s)
      (Complex.ofReal_mem_slitPlane.mpr hp)).hasDerivAt.comp_ofReal
  have h := hd.hasFDerivAt.comp p Q.hasFDerivAt
  change HasFDerivAt (heightPower s) _ p at h
  unfold partialDerivative
  rw [h.fderiv]
  by_cases hi : i = 2
  · subst i
    simp [heightPower, Q]
  · simp [hi, Q]

private lemma partial_partial_heightPower (s : ℂ) (i : Fin 3) {p : Coordinates} (hp : p ∈ upper) :
    partialDerivative i (partialDerivative i (heightPower s)) p =
      if i = 2 then s * ((s - 1) * heightPower (s - 2) p) else 0 := by
  have he : (partialDerivative i (heightPower s)) =ᶠ[𝓝 p]
      (fun q => if i = 2 then s • heightPower (s - 1) q else 0) := by
    filter_upwards [upper_open.mem_nhds hp] with q hq
    exact partial_heightPower s i hq
  change fderiv ℝ (partialDerivative i (heightPower s)) p (Pi.single i 1) = _
  rw [he.fderiv_eq (𝕜 := ℝ)]
  by_cases hi : i = 2
  · subst i
    simp only [ite_true]
    change fderiv ℝ (s • heightPower (s - 1)) p (Pi.single 2 1) = _
    rw [congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := heightPower (s - 1)) s) p]
    change s * partialDerivative 2 (heightPower (s - 1)) p = _
    rw [partial_heightPower _ _ hp, ite_eq_left rfl, show s - 1 - 1 = s - 2 by ring]
  · simp [hi]

private lemma laplacian_heightPower (s : ℂ) {p : Coordinates} (hp : p ∈ upper) :
    laplacian (heightPower s) p = s * (2 - s) * heightPower s p := by
  have hy : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  simp [laplacian, partial_heightPower s _ hp, partial_partial_heightPower s _ hp,
    heightPower, Complex.cpow_sub _ _ hy, Complex.cpow_one]
  field_simp
  ring

private lemma kernel_eigenvalue (s : ℂ) (v : PrimitiveRow) {p : Coordinates} (hp : p ∈ upper) :
    laplacian (fun q => kernelTerm v q s) p = s * (2 - s) * kernelTerm v p s := by
  obtain ⟨a, ha₀, ha₁⟩ := v.property.exists_SL2_row 1
  let A := a.val.map embedding
  have ha : A.det = 1 := embedded_det a
  have he : (fun q => kernelTerm v q s) =ᶠ[𝓝 p] heightPower s ∘ action A := by
    filter_upwards [upper_open.mem_nhds hp] with q hq
    have ht := Hyperbolic.Implementation.heightFormula A q ha hq
    rw [show A 1 0 = embedding (v.val 0) from congrArg embedding ha₀,
      show A 1 1 = embedding (v.val 1) from congrArg embedding ha₁] at ht
    simp only [kernelTerm, Function.comp_apply, heightPower, ht]
  have he₁ (i : Fin 3) : partialDerivative i (fun q => kernelTerm v q s) =ᶠ[𝓝 p]
      partialDerivative i (heightPower s ∘ action A) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with q hq
    exact congrArg (fun L : Coordinates →L[ℝ] ℂ => L (Pi.single i 1)) hq
  have he₂ (i : Fin 3) : partialDerivative i (partialDerivative i (fun q => kernelTerm v q s)) p =
      partialDerivative i (partialDerivative i (heightPower s ∘ action A)) p := by
    unfold partialDerivative at *
    rw [(he₁ i).fderiv_eq (𝕜 := ℝ)]
  have he₀ := (he₁ 2).eq_of_nhds
  have heL : laplacian (fun q => kernelTerm v q s) p =
      laplacian (heightPower s ∘ action A) p := by simp only [laplacian, he₀, he₂]
  rw [heL, Hyperbolic.Implementation.laplacianInvariance A (heightPower s) p ha hp,
    laplacian_heightPower s (Hyperbolic.Implementation.actionFormula A p ha hp).1,
    he.eq_of_nhds]
  · rfl
  · exact fun q hq => ((heightPower_smooth s hq).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffWithinAt

private lemma partial_one (f : Coordinates → ℂ) (i : Fin 3) (p : Coordinates) :
    partialDerivative i f p = iteratedFDeriv ℝ 1 f p (fun _ => Pi.single i 1) := by
  rw [iteratedFDeriv_one_apply]
  rfl

private lemma partial_two (f : Coordinates → ℂ) (i : Fin 3) (p : Coordinates)
    (hf : ContDiffAt ℝ 2 f p) :
    partialDerivative i (partialDerivative i f) p =
      iteratedFDeriv ℝ 2 f p (fun _ => Pi.single i 1) := by
  rw [(hf.differentiableAt_iteratedFDeriv (m := 1) (by decide)).iteratedFDeriv_succ_apply_left']
  simp_rw [iteratedFDeriv_one_apply]
  rfl

private def evalDerivative (n : ℕ) (i : Fin 3) : (Coordinates [×n]→L[ℝ] ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L => L (fun _ => Pi.single i 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (∏ _ : Fin n, ‖Pi.single i 1‖)
    (fun L => by
      change ‖L (fun _ => Pi.single i 1)‖ ≤ _
      simpa only [mul_comm] using L.le_opNorm (fun _ => Pi.single i 1))

private lemma summand_eigenvalue (w : Weight) (s : ℂ) (v : PrimitiveRow)
    {p : Coordinates} (hp : p ∈ upper) :
    laplacian (summand w s v) p = s * (2 - s) * summand w s v p := by
  have hf := primitive_kernel_smooth s v hp
  have hsm : ContDiffAt ℝ ∞ (summand w s v) p := contDiffAt_const.mul hf
  have h₁ (i : Fin 3) : partialDerivative i (summand w s v) p =
      w v * partialDerivative i (fun q => kernelTerm v q s) p := by
    simp only [partial_one]
    change iteratedFDeriv ℝ 1 (fun q => w v • kernelTerm v q s) p _ = _
    rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by simp))]
    rfl
  have h₂ (i : Fin 3) : partialDerivative i (partialDerivative i (summand w s v)) p =
      w v * partialDerivative i (partialDerivative i (fun q => kernelTerm v q s)) p := by
    rw [partial_two _ _ _ (hsm.of_le (by simp)), partial_two _ _ _ (hf.of_le (by simp))]
    change iteratedFDeriv ℝ 2 (fun q => w v • kernelTerm v q s) p _ = _
    rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by simp))]
    rfl
  have hh := kernel_eigenvalue s v hp
  unfold laplacian at hh ⊢
  simp only [h₁, h₂, ← Finset.mul_sum, summand]
  linear_combination w v * hh

private lemma eigen_for_bounded_weight (w : Weight) (hw : ∀ v, ‖w v‖ ≤ 1)
    (s : ℂ) (hs : 2 < s.re) : Eigenfunction (series w) s := by
  intro p hp
  obtain ⟨hsm, hmaj, hdiff, hd⟩ := normal_for_bounded_weight w hw s hs
  have hsum (n : ℕ) : Summable fun v => iteratedFDeriv ℝ n (summand w s v) p := by
    obtain ⟨b, hb, hle⟩ := hmaj {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp) n
    exact Summable.of_norm_bounded hb (fun v => hle v p rfl)
  have hd₂ : ContDiffAt ℝ 2 (fun q => series w q s) p :=
    (hdiff.contDiffAt (upper_open.mem_nhds hp)).of_le (by simp)
  have ht₂ (v : PrimitiveRow) : ContDiffAt ℝ 2 (summand w s v) p :=
    ((hsm v).contDiffAt (upper_open.mem_nhds hp)).of_le (by simp)
  have hp₁ (i : Fin 3) : partialDerivative i (fun q => series w q s) p =
      ∑' v, partialDerivative i (summand w s v) p := by
    simp only [partial_one]
    change evalDerivative 1 i (iteratedFDeriv ℝ 1 (fun q => series w q s) p) =
      ∑' v, evalDerivative 1 i (iteratedFDeriv ℝ 1 (summand w s v) p)
    rw [hd 1 p hp, (evalDerivative 1 i).map_tsum (hsum 1)]
  have hp₂ (i : Fin 3) : partialDerivative i (partialDerivative i (fun q => series w q s)) p =
      ∑' v, partialDerivative i (partialDerivative i (summand w s v)) p := by
    rw [partial_two _ _ _ hd₂]
    simp_rw [partial_two _ _ _ (ht₂ _)]
    change evalDerivative 2 i (iteratedFDeriv ℝ 2 (fun q => series w q s) p) =
      ∑' v, evalDerivative 2 i (iteratedFDeriv ℝ 2 (summand w s v) p)
    rw [hd 2 p hp, (evalDerivative 2 i).map_tsum (hsum 2)]
  have hL (i : Fin 3) : Summable (fun v => partialDerivative i (summand w s v) p) := by
    simp only [partial_one]
    exact (hsum 1).mapL (evalDerivative 1 i)
  have hL₂ (i : Fin 3) : Summable (fun v => partialDerivative i (partialDerivative i (summand w s v)) p) := by
    simp_rw [partial_two _ _ _ (ht₂ _)]
    exact (hsum 2).mapL (evalDerivative 2 i)
  have hsumL : Summable (fun v : PrimitiveRow => ∑ i : Fin 3,
      partialDerivative i (partialDerivative i (summand w s v)) p) :=
    summable_sum fun i _ => hL₂ i
  unfold laplacian
  simp only [hp₁, hp₂]
  rw [← Summable.tsum_finsetSum (fun i _ => hL₂ i), ← tsum_mul_left, ← tsum_mul_left,
    ← ((hsumL.mul_left _).tsum_add ((hL 2).mul_left _)),
    series, ← tsum_mul_left]
  exact tsum_congr (fun v => summand_eigenvalue w s v hp)

theorem laplacian_eigenvalue_conditional : eigenvalueStatement := by
  intro ν s hs
  exact ⟨eigen_for_bounded_weight _ (eWeight_norm_le ν) s hs, fun π =>
    ⟨eigen_for_bounded_weight _ (uWeight_norm_le ν π) s hs,
      eigen_for_bounded_weight _ (vWeight_norm_le ν π) s hs⟩⟩


open private norm_nonnegative norm_one_iff_unit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private lemma primary_mul {x y : Integer} (hx : IsPrimary x) (hy : IsPrimary y) :
    IsPrimary (x * y) := by
  rw [primary_iff] at *
  rw [map_mul, hx, hy, mul_one]

private lemma cubic_multiplicative (I : NonzeroIdeal)
    (hI : ∀ P : NonzeroIdeal, P.val.IsPrime → I.val ≤ P.val → (3 : Integer) ∉ P.val)
    (a b : Integer) :
    cubicSymbol I (a * b) = cubicSymbol I a * cubicSymbol I b := by
  change (∏ᶠ P : NonzeroIdeal, localSymbolPower 3 P 1 (a * b) ^ idealValuation P.val I) = _
  unfold cubicSymbol residueSymbolPower
  rw [← finprod_mul_distrib (finite_symbol_support 3 I 1 a) (finite_symbol_support 3 I 1 b)]
  apply finprod_congr
  intro P
  by_cases hv : idealValuation P.val I = 0
  · simp [hv]
  have hp := val_pos_prime P I (Nat.pos_of_ne_zero hv)
  have h3 := hI P hp ((val_pos_iff P I hp).mp (Nat.pos_of_ne_zero hv))
  obtain ⟨A, hA, _⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hp h3
  let : P.val.IsPrime := hp
  have hchar (x : Integer) : localSymbolPower 3 P 1 x = A (Ideal.Quotient.mk P.val x) := by
    by_cases hx : x ∈ P.val
    · rw [show Ideal.Quotient.mk P.val x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, A.map_zero]
      simp [localSymbolPower, hx]
    · simp [localSymbolPower, hx, hA]
  rw [hchar, hchar, hchar, map_mul, map_mul, mul_pow]

private lemma primary_cubic_mul {c : Integer} (hc : IsPrimary c) (a b : Integer) :
    cubicSymbol (primaryDenominator c hc) (a * b) =
      cubicSymbol (primaryDenominator c hc) a * cubicSymbol (primaryDenominator c hc) b := by
  apply cubic_multiplicative
  intro P hP hle
  exact primary_three_not_mem hc hP (hle (Ideal.mem_span_singleton_self _))

private lemma primary_cubic_coprime_pow {c d : Integer} (hc : IsPrimary c)
    (hcd : IsCoprime c d) : cubicSymbol (primaryDenominator c hc) d ^ 3 = 1 := by
  rw [← primaryIdeal_eq hc]
  exact primaryIdeal_symbol_pow (primary_nonzero hc) hcd

private lemma primary_cubic_neg {c : Integer} (hc : IsPrimary c) (d : Integer) :
    cubicSymbol (primaryDenominator c hc) (-d) = cubicSymbol (primaryDenominator c hc) d := by
  let χ := cubicSymbol (primaryDenominator c hc)
  have h₃ := primary_cubic_coprime_pow hc (isCoprime_one_right :
    IsCoprime c 1)
  have hunit : IsCoprime c (-1 : Integer) := ⟨0, -1, by simp⟩
  have hcube : χ (-1) ^ 3 = 1 := primary_cubic_coprime_pow hc hunit
  have hsq : χ (-1) ^ 2 = 1 := by
    have hmul := primary_cubic_mul hc (-1) (-1)
    change χ (-1 * -1) = χ (-1) * χ (-1) at hmul
    rw [neg_mul_neg, one_mul, ← sq] at hmul
    have hone : χ 1 = 1 := by
      have hx := primary_cubic_mul hc 1 1
      change χ (1 * 1) = χ 1 * χ 1 at hx
      rw [one_mul] at hx
      have hn : χ 1 ≠ 0 := fun h => by simp [χ, h] at h₃
      exact (mul_left_cancel₀ hn (show χ 1 * χ 1 = χ 1 * 1 by simpa using hx.symm))
    exact hmul.symm.trans hone
  have hone : χ (-1) = 1 := by
    rw [pow_succ, hsq, one_mul] at hcube
    exact hcube
  have hm := primary_cubic_mul hc (-1) d
  change χ (-1 * d) = χ (-1) * χ d at hm
  simpa only [neg_one_mul, hone, one_mul] using hm

private def primitivePair (a b : Integer) (h : IsCoprime a b) : PrimitiveRow :=
  ⟨![a, b], h⟩

private def swap : Group := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩

private lemma swap_row (v : PrimitiveRow) :
    (move v swap).val = ![v.val 1, -v.val 0] := by
  funext i
  fin_cases i <;> simp [move, rowMul, swap, Matrix.vecHead, Matrix.vecTail]

private lemma ratio_swap_primary (v : PrimitiveRow)
    (h₀ : IsPrimary (v.val 0)) (h₁ : IsPrimary (v.val 1)) :
    ratio v.val swap = cubicSymbol (primaryDenominator (v.val 1) h₁) (v.val 0) /
      cubicSymbol (primaryDenominator (v.val 0) h₀) (v.val 1) := by
  change W (move v swap).val / W v.val = _
  have h : IsPrimary ((move v swap).val 0) := by rw [swap_row]; exact h₁
  rw [W_primary v h₀, W_primary _ h]
  have hfirst : (move v swap).val 0 = v.val 1 := by rw [swap_row]; rfl
  have hsecond : (move v swap).val 1 = - v.val 0 := by rw [swap_row]; rfl
  simp only [primaryDenominator, hfirst, hsecond]
  exact congrArg (· / cubicSymbol (primaryDenominator _ h₀) (v.val 1))
    (primary_cubic_neg h₁ _)

private def primaryRepresentative : Fin 9 → Integer :=
  ![⟨-8, -9⟩, ⟨1, 3⟩, ⟨1, -3⟩, ⟨-5, -9⟩, ⟨-5, -6⟩,
    ⟨-5, -3⟩, ⟨-2, -9⟩, ⟨7, 3⟩, ⟨7, 6⟩]

private lemma primary_representative (i : Fin 9) : IsPrimary (primaryRepresentative i) := by
  apply (mem_principal_nat 3 _).mpr
  revert i
  decide

private lemma primary_representative_cover {c : Integer} (hc : IsPrimary c) :
    ∃ i : Fin 9, KubSpec.reduce c = KubSpec.reduce (primaryRepresentative i) := by
  have h := (mem_principal_nat 3 _).mp hc
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one, sub_zero] at h
  let a := c.re % 9
  let b := c.im % 9
  have ha : a = 1 ∨ a = 4 ∨ a = 7 := by omega
  have hb : b = 0 ∨ b = 3 ∨ b = 6 := by omega
  have hex : ∃ i : Fin 9,
      (primaryRepresentative i).re % 9 = a ∧ (primaryRepresentative i).im % 9 = b := by
    rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;> rw [h, h'] <;> decide
  obtain ⟨i, hi, hj⟩ := hex
  use i
  change reduceAt level c = reduceAt level (primaryRepresentative i)
  rw [level_eq_nine, reduceAt_eq_iff, ← principal_mem]
  apply (mem_principal_nat 9 _).mpr
  change 9 ∣ (c.re - (primaryRepresentative i).re) ∧
    9 ∣ (c.im - (primaryRepresentative i).im)
  constructor <;> omega

private lemma norm_of_level_rep_is_prime (i : Fin 9) :
    (primaryRepresentative i).norm.natAbs.Prime := by
  revert i
  decide

private lemma prime_of_prime_norm {x : Integer} (h : x.norm.natAbs.Prime) : Prime x := by
  apply irreducible_iff_prime.mp
  constructor
  · intro hx
    have he := (norm_one_iff_unit x).mpr hx
    exact h.ne_one (by simp [he])
  · intro a b hab
    have he : x.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
      rw [hab, map_mul, Int.natAbs_mul]
    obtain ha | hb := h.eq_one_or_self_of_dvd a.norm.natAbs ⟨_, he⟩
    · exact Or.inl ((norm_one_iff_unit a).mp (by
        have hna := Int.natAbs_of_nonneg (norm_nonnegative a)
        omega))
    · have h₁ : b.norm.natAbs = 1 := by
        have hu : a.norm.natAbs ≠ 0 := by rw [hb]; exact h.ne_zero
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu) (by
          calc a.norm.natAbs * b.norm.natAbs = x.norm.natAbs := he.symm
               _ = a.norm.natAbs * 1 := by simp [hb])
      exact Or.inr ((norm_one_iff_unit b).mp (by
        have hnb := Int.natAbs_of_nonneg (norm_nonnegative b)
        omega))

private lemma norm_eq_idealNorm {c : Integer} (hc : IsPrimary c) :
    idealNorm (primaryDenominator c hc) = c.norm.natAbs := by
  have h := (Eis.norm_index c (primary_nonzero hc)).trans (embedding_norm c).1
  have hn := Int.natAbs_of_nonneg (norm_nonnegative c)
  change ((idealNorm (primaryDenominator c hc) : ℕ) : ℝ) = (c.norm : ℝ) at h
  have hrs : (c.norm : ℝ) = (c.norm.natAbs : ℝ) := by
    rw [← Int.cast_natCast, hn]
  exact_mod_cast h.trans hrs

private lemma norm_dvd (a : Integer) : a ∣ (a.norm.natAbs : Integer) := by
  use star a
  have he : (a.norm.natAbs : Integer) = (a.norm : Integer) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (norm_nonnegative a)]
  rw [he]
  exact QuadraticAlgebra.algebraMap_norm_eq_mul_star a

private lemma rep_coprime {i j : Fin 9} (h : i ≠ j) :
    IsCoprime (primaryRepresentative i) (primaryRepresentative j) := by
  have hn : ∀ i j : Fin 9, i ≠ j →
      Nat.Coprime (primaryRepresentative i).norm.natAbs (primaryRepresentative j).norm.natAbs := by
    decide
  exact (((hn i j h).isCoprime.map (Int.castRingHom Integer)).of_isCoprime_of_dvd_left
    (norm_dvd _)).of_isCoprime_of_dvd_right (norm_dvd _)

private def dividesInCoordinates (d x : Integer) : Prop :=
  (d.norm.natAbs : ℤ) ∣ (x * star d).re ∧ (d.norm.natAbs : ℤ) ∣ (x * star d).im

private instance (d x : Integer) : Decidable (dividesInCoordinates d x) := by
  unfold dividesInCoordinates
  infer_instance

private lemma dvd_of_dividesInCoordinates {d x : Integer} (hd : d ≠ 0)
    (h : dividesInCoordinates d x) : d ∣ x := by
  obtain ⟨y, hy⟩ := (principal_mem _ _).mp ((mem_principal_nat d.norm.natAbs _).mpr h)
  have hz' : (d.norm.natAbs : Integer) = d * star d := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (norm_nonnegative d)]
    exact QuadraticAlgebra.algebraMap_norm_eq_mul_star d
  refine ⟨y, mul_right_cancel₀ (star_ne_zero.mpr hd) ?_⟩
  rw [hy, hz']
  ring

private lemma euler_rep_table : ∀ i j : Fin 9, i ≠ j → ∃ k : Fin 3,
    dividesInCoordinates (primaryRepresentative i)
      (primaryRepresentative j ^ (((primaryRepresentative i).norm.natAbs - 1) / 3) -
        integralOmega ^ k.val) ∧
    dividesInCoordinates (primaryRepresentative j)
      (primaryRepresentative i ^ (((primaryRepresentative j).norm.natAbs - 1) / 3) -
        integralOmega ^ k.val) := by decide


private lemma prime_euler_value {c a : Integer} (hc : IsPrimary c) (hprime : Prime c)
    (hcop : IsCoprime c a) (k : ℕ)
    (hk : c ∣ a ^ ((c.norm.natAbs - 1) / 3) - integralOmega ^ k) :
    cubicSymbol (primaryDenominator c hc) a = embedding (integralOmega ^ k) := by
  let P := primaryDenominator c hc
  have hP : P.val.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  have h3 := primary_three_not_mem hc hP (Ideal.mem_span_singleton_self c)
  have ha : a ∉ P.val := by
    intro ha'
    have hunit := hcop.isUnit_of_dvd' (dvd_refl c) ((principal_mem _ _).mp ha')
    exact hprime.not_isUnit hunit
  let f := Ideal.Quotient.mk P.val
  have hne : f a ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp ha
  have hroot : (integralOmega ^ k) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm k 3, pow_mul, show integralOmega ^ 3 = 1 by decide, one_pow]
  have hEuler : f (integralOmega ^ k) = f a ^ ((idealNorm P - 1) / 3) := by
    rw [norm_eq_idealNorm hc, ← map_pow]
    exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ((principal_mem _ _).mpr hk)).symm
  have he := ((Symbols.residue_root 3 P (Or.inr (Or.inl rfl)) hP h3).2 _ hne _).mp
    ⟨hroot, hEuler⟩
  change residueSymbolPower 3 P 1 a = _
  rw [Symbols.symbol_prime_power 3 1 P P 1 a hP (by simp)]
  simp only [pow_one, localSymbolPower, ite_eq_right ha, zpow_one, residueSymbol]
  exact congrArg embedding he.symm

private lemma reciprocity_for_level_reps {i j : Fin 9} (h : i ≠ j) :
    cubicSymbol (primaryDenominator _ (primary_representative i)) (primaryRepresentative j) =
    cubicSymbol (primaryDenominator _ (primary_representative j)) (primaryRepresentative i) := by
  obtain ⟨k, hi, hj⟩ := euler_rep_table i j h
  rw [prime_euler_value (primary_representative i) (prime_of_prime_norm (norm_of_level_rep_is_prime i))
      (rep_coprime h) k.val (dvd_of_dividesInCoordinates (primary_nonzero (primary_representative i)) hi),
    prime_euler_value (primary_representative j) (prime_of_prime_norm (norm_of_level_rep_is_prime j))
      (rep_coprime h).symm k.val
      (dvd_of_dividesInCoordinates (primary_nonzero (primary_representative j)) hj)]

/-- The frozen row-residue theorem propagates the checked cubic-symbol
comparisons at the nine primary classes to arbitrary coprime primary pairs. -/
private lemma reciprocity_from_residues (hres : KubSpec.residueStatement)
    {c d : Integer} (hc : IsPrimary c) (hd : IsPrimary d) (hcop : IsCoprime c d) :
    cubicSymbol (primaryDenominator c hc) d = cubicSymbol (primaryDenominator d hd) c := by
  let v := primitivePair c d hcop
  let A := cubicSymbol (primaryDenominator c hc) d
  let B := cubicSymbol (primaryDenominator d hd) c
  have hA : A ^ 3 = 1 := primary_cubic_coprime_pow hc hcop
  have hB : B ^ 3 = 1 := primary_cubic_coprime_pow hd hcop.symm
  have hAn : A ≠ 0 := fun h => by simp [h] at hA
  have hBn : B ≠ 0 := fun h => by simp [h] at hB
  have hv : ratio v.val swap = B / A := ratio_swap_primary v hc hd
  obtain ⟨i, hi⟩ := primary_representative_cover hc
  obtain ⟨j, hj⟩ := primary_representative_cover hd
  by_cases h : i = j
  · subst j
    let w := primitivePair d c hcop.symm
    have hw : ratio w.val swap = A / B := ratio_swap_primary w hd hc
    have he := hres swap v.val w.val v.property w.property (by
      intro k
      fin_cases k
      · exact hi.trans hj.symm
      · exact hj.trans hi.symm)
    rw [hv, hw] at he
    have hpow : B * B = A * A := by
      have h' := (div_eq_div_iff hAn hBn).mp he
      simpa only [mul_comm] using h'
    have hmul : A * (B * B) = B * (A * A) := by
      rw [hpow]
      calc
        A * (A * A) = A ^ 3 := by ring
        _ = B ^ 3 := hA.trans hB.symm
        _ = B * (B * B) := by ring
        _ = B * (A * A) := by rw [hpow]
    rw [hpow] at hmul
    exact mul_right_cancel₀ (mul_ne_zero hAn hAn) hmul
  · let w := primitivePair (primaryRepresentative i) (primaryRepresentative j) (rep_coprime h)
    have hw₀ := primary_representative i
    have hw₁ := primary_representative j
    have hw : ratio w.val swap = 1 := by
      rw [ratio_swap_primary w hw₀ hw₁]
      change cubicSymbol (primaryDenominator _ hw₁) (primaryRepresentative i) /
        cubicSymbol (primaryDenominator _ hw₀) (primaryRepresentative j) = 1
      rw [reciprocity_for_level_reps h]
      apply div_self
      have he := primary_cubic_coprime_pow hw₁ (rep_coprime h).symm
      intro hz
      simp [hz] at he
    have he := hres swap v.val w.val v.property w.property (by
      intro k
      fin_cases k
      · exact hi
      · exact hj)
    rw [hv, hw] at he
    simpa only [one_mul] using ((div_eq_iff hAn).mp he).symm


private lemma primary_mul_iff {a b : Integer} (ha : IsPrimary a) :
    IsPrimary (a * b) ↔ IsPrimary b := by
  rw [primary_iff] at ha ⊢
  rw [map_mul, ha, one_mul, primary_iff]

private lemma characterValue_mul {ν : Character} {a b : Integer} (ha : IsPrimary a) :
    characterValue ν (a * b) = characterValue ν a * characterValue ν b := by
  by_cases hb : IsPrimary b
  · rw [characterValue, dite_eq_left (primary_mul ha hb), characterValue, dite_eq_left ha,
      characterValue, dite_eq_left hb]
    have hp : primaryClass (a * b) (primary_mul ha hb) =
        primaryClass a ha * primaryClass b hb := Subtype.ext (map_mul KubSpec.reduce _ _)
    rw [hp, map_mul, Units.val_mul]
  · simp [characterValue, hb, primary_mul_iff ha]

private lemma primeIdeal_eq_primaryDenominator (π : PrimaryPrime) :
    primeIdeal π = primaryDenominator π.val π.property.1 := rfl

private lemma primary_cubic_mul_denominator {a b : Integer} (ha : IsPrimary a)
    (hb : IsPrimary b) (d : Integer) :
    cubicSymbol (primaryDenominator (a * b) (primary_mul ha hb)) d =
      cubicSymbol (primaryDenominator a ha) d * cubicSymbol (primaryDenominator b hb) d :=
  Symbols.symbol_mul_denominator 3 1 _ _ _ d (principal_mul a b)

private lemma prime_dvd_not_coprime {a b : Integer} (π : PrimaryPrime)
    (h : IsCoprime a b) (ha : π.val ∣ a) : ¬ π.val ∣ b :=
  fun hb => π.property.2.not_isUnit (h.isUnit_of_dvd' ha hb)

private def multiplySecond (π : PrimaryPrime) (v : {v : PrimitiveRow // ¬ π.val ∣ v.val 0}) :
    {v : PrimitiveRow // π.val ∣ v.val 1} := by
  let a := v.val.val 0
  let b := v.val.val 1
  have hcop : IsCoprime a π.val :=
    ((π.property.2.irreducible.coprime_iff_not_dvd).mpr v.property).symm
  exact ⟨primitivePair a (π.val * b) (hcop.mul_right v.val.property), dvd_mul_right _ _⟩

private lemma multiplySecond_bijective (π : PrimaryPrime) :
    Function.Bijective (multiplySecond π) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have he (j : Fin 2) := congrArg (fun v : {v : PrimitiveRow // π.val ∣ v.val 1} =>
      v.val.val j) h
    fin_cases i
    · exact he 0
    · exact mul_left_cancel₀ π.property.2.ne_zero (he 1)
  · intro v
    obtain ⟨b, hb⟩ := v.property
    have hn : ¬ π.val ∣ v.val.val 0 := prime_dvd_not_coprime π v.val.property.symm v.property
    have hc : IsCoprime (v.val.val 0) b :=
      v.val.property.of_isCoprime_of_dvd_right (hb.symm ▸ dvd_mul_left b π.val)
    use ⟨primitivePair (v.val.val 0) b hc, hn⟩
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · exact hb.symm

private def multiplyFirst (π : PrimaryPrime) (v : {v : PrimitiveRow // ¬ π.val ∣ v.val 1}) :
    {v : PrimitiveRow // π.val ∣ v.val 0} := by
  let a := v.val.val 0
  let b := v.val.val 1
  have hcop : IsCoprime π.val b := (π.property.2.irreducible.coprime_iff_not_dvd).mpr v.property
  exact ⟨primitivePair (π.val * a) b (hcop.mul_left v.val.property), dvd_mul_right _ _⟩

private lemma multiplyFirst_bijective (π : PrimaryPrime) :
    Function.Bijective (multiplyFirst π) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have he (j : Fin 2) := congrArg (fun v : {v : PrimitiveRow // π.val ∣ v.val 0} =>
      v.val.val j) h
    fin_cases i
    · exact mul_left_cancel₀ π.property.2.ne_zero (he 0)
    · exact he 1
  · intro v
    obtain ⟨a, ha⟩ := v.property
    have hn : ¬ π.val ∣ v.val.val 1 := prime_dvd_not_coprime π v.val.property v.property
    have hc : IsCoprime a (v.val.val 1) :=
      v.val.property.of_isCoprime_of_dvd_left (ha.symm ▸ dvd_mul_left a π.val)
    use ⟨primitivePair a (v.val.val 1) hc, hn⟩
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact ha.symm
    · rfl

private lemma primeNorm_eq_norm_sq (π : PrimaryPrime) :
    primeNorm π = ‖embedding π.val‖ ^ 2 := Eis.norm_index π.val π.property.2.ne_zero

private lemma dilate_height (π : PrimaryPrime) (p : Coordinates) :
    dilate π p 2 = ‖embedding π.val‖ * p 2 := rfl

private lemma dilate_horizontal (π : PrimaryPrime) (p : Coordinates) :
    horizontal (dilate π p) = embedding π.val * horizontal p := by
  apply Complex.ext <;> rfl

private lemma dilation_first_height (π : PrimaryPrime) (p : Coordinates) (a d : Integer) :
    rowHeight (embedding a) (embedding (π.val * d)) (dilate π p) =
      ‖embedding π.val‖⁻¹ * rowHeight (embedding a) (embedding d) p := by
  let r := ‖embedding π.val‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (fun he => π.property.2.ne_zero
    (embedding_injective (he.trans (map_zero embedding).symm)))
  rw [rowHeight, rowHeight, dilate_height, dilate_horizontal, map_mul]
  have hd : embedding a * (embedding π.val * horizontal p) + embedding π.val * embedding d =
      embedding π.val * (embedding a * horizontal p + embedding d) := by ring
  rw [hd]
  simp only [normSquared, norm_mul, mul_pow]
  change (r * p 2) / _ = r⁻¹ * _
  rw [show r ^ 2 * ‖embedding a * horizontal p + embedding d‖ ^ 2 +
      ‖embedding a‖ ^ 2 * (r ^ 2 * p 2 ^ 2) =
      r ^ 2 * (‖embedding a * horizontal p + embedding d‖ ^ 2 +
        ‖embedding a‖ ^ 2 * p 2 ^ 2) by ring, div_mul_eq_div_div]
  simp only [div_eq_mul_inv]
  calc
    _ = (r * (r ^ 2)⁻¹) * (p 2 * (‖embedding a * horizontal p + embedding d‖ ^ 2 +
        ‖embedding a‖ ^ 2 * p 2 ^ 2)⁻¹) := by ring
    _ = _ := by field_simp

private lemma dilation_second_height (π : PrimaryPrime) (p : Coordinates) (a d : Integer) :
    rowHeight (embedding a) (embedding d) (dilate π p) =
      ‖embedding π.val‖ * rowHeight (embedding (π.val * a)) (embedding d) p := by
  rw [rowHeight, rowHeight, dilate_height, dilate_horizontal, map_mul,
    show embedding a * (embedding π.val * horizontal p) =
      (embedding π.val * embedding a) * horizontal p by ring]
  simp only [normSquared, norm_mul, mul_pow, div_eq_mul_inv]
  ring_nf

private lemma dilation_factor_eq (π : PrimaryPrime) (s : ℂ) :
    (primeNorm π : ℂ) ^ (s / 2) = (‖embedding π.val‖ : ℂ) ^ s := by
  have hp : 0 ≤ ‖embedding π.val‖ := norm_nonneg _
  rw [primeNorm_eq_norm_sq, Complex.ofReal_pow]
  have ha := Complex.arg_ofReal_of_nonneg hp
  rw [← Complex.cpow_nat_mul' (x := (‖embedding π.val‖ : ℂ)) (n := 2)
    (by rw [ha, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos)
    (by rw [ha, mul_zero]; exact Real.pi_pos.le)]
  congr 1
  push_cast
  ring

private lemma inverse_dilation_factor_eq (π : PrimaryPrime) (s : ℂ) :
    (primeNorm π : ℂ) ^ (-s / 2) = ((‖embedding π.val‖⁻¹ : ℝ) : ℂ) ^ s := by
  rw [show -s / 2 = -(s / 2) by ring, Complex.cpow_neg, dilation_factor_eq, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (norm_nonneg _)]


private lemma prime_norm_pos (π : PrimaryPrime) : 0 < ‖embedding π.val‖ :=
  norm_pos_iff.mpr fun h => π.property.2.ne_zero
    (embedding_injective (h.trans (map_zero embedding).symm))

private lemma prime_symbol_zero {π : PrimaryPrime} {a : Integer} (ha : π.val ∣ a) :
    cubicSymbol (primeIdeal π) a = 0 := by
  have hP : (primeIdeal π).val.IsPrime :=
    (Ideal.span_singleton_prime π.property.2.ne_zero).mpr π.property.2
  have hm : a ∈ (primeIdeal π).val := (principal_mem _ _).mpr ha
  rw [cubicSymbol, Symbols.symbol_prime_power 3 1 _ _ 1 a hP (by simp)]
  simp [localSymbolPower, hm]

private lemma prime_symbol_nonzero {π : PrimaryPrime} {a : Integer} (ha : ¬ π.val ∣ a) :
    cubicSymbol (primeIdeal π) a ≠ 0 := by
  rw [primeIdeal_eq_primaryDenominator]
  have hc := π.property.2.irreducible.coprime_iff_not_dvd.mpr ha
  have h := primary_cubic_coprime_pow π.property.1 hc
  intro hz
  simp [hz] at h

private lemma summand_multiplySecond (hres : KubSpec.residueStatement)
    (ν : Character) (π : PrimaryPrime) (s : ℂ) (p : Coordinates) (hp : p ∈ upper)
    (v : {v : PrimitiveRow // ¬ π.val ∣ v.val 0}) :
    summand (eWeight ν) s (multiplySecond π v).val (dilate π p) =
      (primeNorm π : ℂ) ^ (-s / 2) * summand (uWeight ν π) s v.val p := by
  let u := v.val
  let a := u.val 0
  let d := u.val 1
  let w := (multiplySecond π v).val
  have hc : w.val 0 = a := rfl
  have hd : w.val 1 = π.val * d := rfl
  have hpos := height_pos (primitive_parameter_ne_zero u) hp
  have hker : kernelTerm w (dilate π p) s =
      (primeNorm π : ℂ) ^ (-s / 2) * kernelTerm u p s := by
    unfold kernelTerm
    rw [hc, hd, dilation_first_height, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr (norm_nonneg _)) hpos.le, inverse_dilation_factor_eq]
  by_cases ha : IsPrimary a
  · have ha' : IsPrimary (w.val 0) := ha
    have hpia : IsCoprime π.val a := π.property.2.irreducible.coprime_iff_not_dvd.mpr v.property
    have hW : W w.val = cubicSymbol (primaryDenominator a ha) (π.val * d) :=
      W_primary w ha'
    change summand (eWeight ν) s w (dilate π p) =
      (primeNorm π : ℂ) ^ (-s / 2) * summand (uWeight ν π) s u p
    rw [summand, summand, hker, eWeight, uWeight, eWeight, hc, hW, W_primary u ha,
      primary_cubic_mul ha, reciprocity_from_residues hres ha π.property.1 hpia.symm]
    change (characterValue ν a * (cubicSymbol (primeIdeal π) a * _) * _) = _
    ring
  · have ha' : ¬ IsPrimary (w.val 0) := ha
    change summand (eWeight ν) s w (dilate π p) =
      (primeNorm π : ℂ) ^ (-s / 2) * summand (uWeight ν π) s u p
    simp [summand, uWeight, eWeight, characterValue, ha, ha', a]

private lemma summand_multiplyFirst (ν : Character) (π : PrimaryPrime) (s : ℂ)
    (p : Coordinates) (hp : p ∈ upper) (v : {v : PrimitiveRow // ¬ π.val ∣ v.val 1}) :
    summand (eWeight ν) s v.val (dilate π p) =
      (primeNorm π : ℂ) ^ (s / 2) * summand (vWeight ν π) s (multiplyFirst π v).val p := by
  let u := v.val
  let a := u.val 0
  let d := u.val 1
  let w := (multiplyFirst π v).val
  have hc : w.val 0 = π.val * a := rfl
  have hd : w.val 1 = d := rfl
  have hpos : 0 < rowHeight (embedding (π.val * a)) (embedding d) p := by
    have ht := height_pos (primitive_parameter_ne_zero w) hp
    change 0 < rowHeight (embedding (w.val 0)) (embedding (w.val 1)) p at ht
    rwa [hc, hd] at ht
  have hker : kernelTerm u (dilate π p) s =
      (primeNorm π : ℂ) ^ (s / 2) * kernelTerm w p s := by
    unfold kernelTerm
    rw [hc, hd, dilation_second_height, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) hpos.le, dilation_factor_eq]
  change summand (eWeight ν) s u (dilate π p) =
    (primeNorm π : ℂ) ^ (s / 2) * summand (vWeight ν π) s w p
  by_cases ha : IsPrimary a
  · have hW : W w.val = cubicSymbol (primaryDenominator (π.val * a)
        (primary_mul π.property.1 ha)) d :=
      W_primary w (show IsPrimary (w.val 0) from primary_mul π.property.1 ha)
    have hpν : characterValue ν π.val ≠ 0 := by
      rw [characterValue, dite_eq_left π.property.1]
      exact Units.ne_zero _
    have hpχ : cubicSymbol (primeIdeal π) d ≠ 0 := prime_symbol_nonzero v.property
    rw [summand, summand, hker, eWeight, vWeight, ite_eq_left (multiplyFirst π v).property,
      eWeight, hc, hd, hW, W_primary u ha, characterValue_mul π.property.1,
      primary_cubic_mul_denominator π.property.1 ha, ← primeIdeal_eq_primaryDenominator]
    field_simp
    ring
  · have ha' : ¬ IsPrimary (w.val 0) := by
      rw [hc, primary_mul_iff π.property.1]
      exact ha
    simp [summand, vWeight, eWeight, characterValue, ha, ha', a]

private lemma e_summable (ν : Character) (s : ℂ) (hs : 2 < s.re) {p : Coordinates}
    (hp : p ∈ upper) : Summable fun v => summand (eWeight ν) s v p := by
  have hn := normal_for_bounded_weight _ (eWeight_norm_le ν) s hs
  obtain ⟨b, hb, hle⟩ := hn.2.1 {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp) 0
  exact Summable.of_norm_bounded hb (fun v => by simpa using hle v p rfl)

theorem dilation_identity_conditional (hres : KubSpec.residueStatement) : dilationStatement := by
  intro ν π s hs p hp
  have hE := e_summable ν s hs (p := dilate π p) (by
    change 0 < dilate π p 2
    rw [dilate_height]
    exact mul_pos (prime_norm_pos π) hp)
  let e₁ := Equiv.ofBijective (multiplySecond π) (multiplySecond_bijective π)
  let e₂ := Equiv.ofBijective (multiplyFirst π) (multiplyFirst_bijective π)
  have hU : U ν π p s = ∑' v : {v : PrimitiveRow // ¬ π.val ∣ v.val 0},
      summand (uWeight ν π) s v.val p := by
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun v => summand (uWeight ν π) s v p)
      (s := {v | ¬ π.val ∣ v.val 0})
    intro v hv
    change ¬ π.val ∣ v.val 0
    intro hh
    apply hv
    simp [summand, uWeight, prime_symbol_zero hh]
  have hV : V ν π p s = ∑' v : {v : PrimitiveRow // π.val ∣ v.val 0},
      summand (vWeight ν π) s v.val p := by
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun v => summand (vWeight ν π) s v p)
      (s := {v | π.val ∣ v.val 0})
    intro v hv
    change π.val ∣ v.val 0
    by_contra hh
    apply hv
    simp [summand, vWeight, hh]
  have h₁ : (∑' v : {v : PrimitiveRow // π.val ∣ v.val 1},
      summand (eWeight ν) s v.val (dilate π p)) =
      (primeNorm π : ℂ) ^ (-s / 2) * U ν π p s := by
    rw [← e₁.tsum_eq, hU, ← tsum_mul_left]
    exact tsum_congr (summand_multiplySecond hres ν π s p hp)
  have h₂ : (∑' v : {v : PrimitiveRow // ¬ π.val ∣ v.val 1},
      summand (eWeight ν) s v.val (dilate π p)) =
      (primeNorm π : ℂ) ^ (s / 2) * V ν π p s := by
    rw [hV, ← tsum_mul_left, ← e₂.tsum_eq]
    exact tsum_congr (summand_multiplyFirst ν π s p hp)
  change (∑' v, summand (eWeight ν) s v (dilate π p)) = _
  rw [← hE.tsum_subtype_add_tsum_subtype_compl {v | π.val ∣ v.val 1}, add_comm]
  exact congrArg₂ (· + ·) h₂ h₁

end
end LocalUniformity.Eisenstein.ZSeries

noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZSeries».«E» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«eSeriesType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«E_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZSeries».«U» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«auxiliarySeriesType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«U_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZSeries».«V» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«auxiliarySeriesType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«V_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZSeries».«base_normal_subgroup» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«baseGroupStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«base_normal_subgroup_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_depends_on_residue») (@_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_upper_shear»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZSeries».«common_normal_subgroup» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«commonGroupStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«common_normal_subgroup_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_depends_on_residue») (@_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_upper_shear»)
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZSeries».«criticalParameter» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«criticalParameterType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«criticalParameter_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZSeries».«dilation_identity» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«dilationStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«dilation_identity_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_depends_on_residue»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZSeries».«laplacian_eigenvalue» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«eigenvalueStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«laplacian_eigenvalue_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZSeries».«normal_convergence» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«convergenceStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«normal_convergence_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZSeries».«periodicity_at_infinity» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«periodicityStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«periodicity_at_infinity_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZSeries».«primary_residue_exponent» : _root_.«LocalUniformity».«Eisenstein».«ZSeriesSpec».«exponentStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSeries».«primary_residue_exponent_conditional»
