import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridD
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.GridD

open GridDSpec NewtonGridSpec

universe u v
noncomputable section

def boundedLogGrids.{a,b} : boundedLogGridsType.{a,b} := @BoundedLogGrids.{a,b}
def quotientLogGrids.{a,b} : quotientLogGridsType.{a,b} := @QuotientLogGrids.{a,b}
def controlledModel.{a,b} : controlledModelType.{a,b} := @ControlledModel.{a,b}
def isHorizontal.{a,b} : isHorizontalType.{a,b} := @IsHorizontal.{a,b}
def characterValue.{a,b} : characterValueType.{a,b} := @GridDSpec.characterValue.{a,b}
def integralOn.{a,b} : integralOnType.{a,b} := @IntegralOn.{a,b}
def characterHeightAtMost.{a,b} : characterHeightAtMostType.{a,b} := @CharacterHeightAtMost.{a,b}
def obstructionFor.{a,b} : obstructionForType.{a,b} := @ObstructionFor.{a,b}
def gridObstruction.{a,b} : gridObstructionType.{a,b} := @GridObstruction.{a,b}
def unitGridObstruction.{a,b} : unitGridObstructionType.{a,b} := @UnitGridObstruction.{a,b}
def gridConstant : gridConstantType := GridDSpec.gridConstant
def primeInBand : primeInBandType := PrimeInBand

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
  {X : FilteredNilmanifold N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
  {g : ℝ → N.G} {I : ShortInterval} {A : ℝ}

open private law_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial

theorem horizontalAdditive : horizontalAdditiveStatement.{u,v} := by
  intro N χ hχ x y
  let : LieRing ℝ := LieRing.ofAssociativeRing
  let : LieAlgebra ℝ ℝ := LieAlgebra.ofAssociativeAlgebra
  have hz (a b : ℝ) : ⁅a, b⁆ = 0 := by
    rw [LieRing.of_associative_ring_bracket, mul_comm a b, sub_self]
  let f : N.Algebra →ₗ⁅ℝ⁆ ℝ :=
    { χ with
      map_lie' := fun {a b} => by
        change χ ⁅a, b⁆ = ⁅χ a, χ b⁆
        rw [hχ a b, hz] }
  have hab : IsLieAbelian ℝ := ⟨hz⟩
  have hR := (LieModule.trivial_iff_lower_central_eq_bot (R := ℝ) (L := ℝ) (M := ℝ)).mp hab
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ N.Algebra N.Algebra).mp
    (ExpDerivative.nilpotentAlgebra N)
  have hcut : N.lowerCentral (s + 1) = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have h := BchPolynomial.naturality s 1 hs hR f (N.log x) (N.log y)
  rw [law_one] at h
  change χ (N.log (x * y)) = χ (N.log x) + χ (N.log y)
  rw [Bch.coordinateLaw N s hcut]
  exact h

theorem integralOfLe : integralOfLeStatement.{u,v} := by
  intro N Γ Λ χ hΓ hχ γ hγ
  exact hχ γ (hΓ hγ)

private theorem degree_add {E P : ℝ → ℝ}
    (hE : HasDegreeAtMost k E) (hP : HasDegreeAtMost k P) :
    HasDegreeAtMost k (fun t => E t + P t) := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨p, hp⟩ := hP
  refine ⟨fun j => e j + p j, fun t => ?_⟩
  simp only [he t, hp t, evalCoefficients, smul_eq_mul, mul_add, Finset.sum_add_distrib]

theorem coprimeObstructions : coprimeObstructionsStatement.{u,v} := by
  intro N k d X b g I A m n χ hcop hlong hobsM hobsN
  rcases hobsM with ⟨hm, hI, hA, hg, hne, hhorizontal, hint, hheight,
    Eₘ, Pₘ, hEₘ, hPₘ, hnormM, hgridM, hidentityM⟩
  rcases hobsN with ⟨hn, _, _, _, _, _, _, _,
    Eₙ, Pₙ, hEₙ, hPₙ, hnormN, hgridN, hidentityN⟩
  have hlength : max 16 ((k : ℝ) + 3) * A * (m.lcm n : ℝ) ≤ I.length := by
    rw [hcop.lcm_eq_mul, Nat.cast_mul, ← mul_assoc]
    exact hlong
  have hdegree : HasDegreeAtMost k (fun t => GridDSpec.characterValue χ (g t)) := by
    simpa only [hidentityM] using degree_add hEₘ hPₘ
  obtain ⟨_, hgrid⟩ := NewtonGrids.errorRigidity k m n I.v I.length A
    (fun t => GridDSpec.characterValue χ (g t)) Eₘ Eₙ Pₘ Pₙ hm hn hA hlength
    hdegree hEₘ hEₙ hPₘ hPₙ hidentityM hidentityN hgridM hgridN hnormM hnormN
  rw [hcop.gcd_eq_one] at hgrid
  exact ⟨Nat.zero_lt_one, hI, hA, hg, hne, hhorizontal, hint, hheight,
    Eₘ, Pₘ, hEₘ, hPₘ, hnormM, hgrid, hidentityM⟩

private theorem gridConstant_nonneg : 0 ≤ GridDSpec.gridConstant k :=
  (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left _ _)

theorem uniqueBadPrime : uniqueBadPrimeStatement.{u,v} := by
  intro N k d X b g I A T χ hT hlong hunit p q hp hq hpobs hqobs
  by_contra hne
  have hcop := (Nat.coprime_primes hp.1 hq.1).2 hne
  have hprod : (p : ℝ) * (q : ℝ) ≤ (2 * T) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hp.2.2.le hq.2.2.le (by positivity) (by positivity)
  have hbound : GridDSpec.gridConstant k * A * (p : ℝ) * (q : ℝ) ≤ I.length := by
    rw [mul_assoc (GridDSpec.gridConstant k * A)]
    exact (mul_le_mul_of_nonneg_left hprod
      (mul_nonneg gridConstant_nonneg (zero_le_one.trans hpobs.2.2.1))).trans hlong
  exact hunit ⟨χ, coprimeObstructions p q χ hcop hbound hpobs hqobs⟩

theorem badPairsMeet : badPairsMeetStatement.{u,v} := by
  intro N k d X b g I A T χ hT hlong hunit p q hp hq _ hpq r s hr hs _ hrs
  by_contra hdisjoint
  push Not at hdisjoint
  obtain ⟨hrp, hrq, hsp, hsq⟩ := hdisjoint
  have hcop : (p * q).Coprime (r * s) :=
    (((Nat.coprime_primes hp.1 hr.1).2 (Ne.symm hrp)).mul_right
      ((Nat.coprime_primes hp.1 hs.1).2 (Ne.symm hsp))).mul_left
    (((Nat.coprime_primes hq.1 hr.1).2 (Ne.symm hrq)).mul_right
      ((Nat.coprime_primes hq.1 hs.1).2 (Ne.symm hsq)))
  have hprod {a b : ℕ} (ha : PrimeInBand T a) (hb : PrimeInBand T b) :
      ((a * b : ℕ) : ℝ) ≤ (2 * T) ^ 2 := by
    rw [Nat.cast_mul, pow_two]
    exact mul_le_mul ha.2.2.le hb.2.2.le (by positivity) (by positivity)
  have hprods : ((p * q : ℕ) : ℝ) * ((r * s : ℕ) : ℝ) ≤ (2 * T) ^ 4 := by
    calc
      _ ≤ (2 * T) ^ 2 * (2 * T) ^ 2 :=
        mul_le_mul (hprod hp hq) (hprod hr hs) (by positivity) (by positivity)
      _ = _ := by ring
  have hbound : GridDSpec.gridConstant k * A * ((p * q : ℕ) : ℝ) *
      ((r * s : ℕ) : ℝ) ≤ I.length := by
    rw [mul_assoc (GridDSpec.gridConstant k * A)]
    exact (mul_le_mul_of_nonneg_left hprods
      (mul_nonneg gridConstant_nonneg (zero_le_one.trans hpq.2.2.1))).trans hlong
  exact hunit ⟨χ, coprimeObstructions (p * q) (r * s) χ hcop hbound hpq hrs⟩

private def ratCode (M : ℕ) (a : {a : ℚ // rationalHeight a ≤ M}) :
    Fin (2 * M + 1) × Fin (M + 1) :=
  (⟨(a.val.num + (M : ℤ)).toNat, by
    have h := (le_max_left a.val.num.natAbs a.val.den).trans a.property
    omega⟩,
   ⟨a.val.den, Nat.lt_succ_of_le
     ((le_max_right a.val.num.natAbs a.val.den).trans a.property)⟩)

private theorem ratCode_injective (M : ℕ) : Function.Injective (ratCode M) := by
  intro a b h
  have ha := (le_max_left a.val.num.natAbs a.val.den).trans a.property
  have hb := (le_max_left b.val.num.natAbs b.val.den).trans b.property
  have hn := congrArg (fun x : Fin (2 * M + 1) × Fin (M + 1) => x.1.val) h
  have hd := congrArg (fun x : Fin (2 * M + 1) × Fin (M + 1) => x.2.val) h
  change (a.val.num + (M : ℤ)).toNat = (b.val.num + (M : ℤ)).toNat at hn
  change a.val.den = b.val.den at hd
  have heq : a.val.num = b.val.num := by omega
  apply Subtype.ext
  rw [← a.val.num_div_den, ← b.val.num_div_den, heq, hd]

theorem characterCount : characterCountStatement.{u,v} := by
  classical
  intro N d b A hA
  let S : Set (N.Algebra →ₗ[ℝ] ℝ) := {χ | CharacterHeightAtMost b χ A}
  let M := ⌊A⌋₊
  have hrational (χ : S) (i : Fin d) :
      ∃ a : {a : ℚ // rationalHeight a ≤ M}, (a.val : ℝ) = χ.val (b i) := by
    obtain ⟨a, ha, hh⟩ := χ.property i
    exact ⟨⟨a, Nat.le_floor hh⟩, ha⟩
  choose coord hcoord using hrational
  have hinj : Function.Injective coord := by
    intro χ ψ heq
    apply Subtype.ext
    apply b.ext
    intro i
    rw [← hcoord χ i, ← hcoord ψ i, heq]
  let f : S → Fin d → Fin (2 * M + 1) × Fin (M + 1) :=
    fun χ i => ratCode M (coord χ i)
  have hf : Function.Injective f := by
    intro χ ψ heq
    apply hinj
    funext i
    exact ratCode_injective M (congrFun heq i)
  let : Finite S := Finite.of_injective f hf
  refine ⟨Set.toFinite S, ?_⟩
  have hcard : S.ncard ≤ ((2 * M + 1) * (M + 1)) ^ d := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective f hf
  have hM : (M : ℝ) ≤ A := Nat.floor_le (zero_le_one.trans hA)
  have hbase : ((2 * M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ≤ (2 * A) ^ 4 := by
    push_cast
    have hn : 2 * (M : ℝ) + 1 ≤ (2 * A) ^ 2 := by
      nlinarith [sq_nonneg (A - 1)]
    have hd : (M : ℝ) + 1 ≤ (2 * A) ^ 2 := by
      linarith
    calc
      _ ≤ (2 * A) ^ 2 * (2 * A) ^ 2 := mul_le_mul hn hd (by positivity) (by positivity)
      _ = _ := by ring
  calc
    (S.ncard : ℝ) ≤ ((((2 * M + 1) * (M + 1)) ^ d : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ((2 * A) ^ 4) ^ d := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by simpa using hbase) _
    _ = (2 * A) ^ (4 * d) := (pow_mul _ _ _).symm

private theorem degree_div {E : ℝ → ℝ} (hE : HasDegreeAtMost k E) (a : ℝ) :
    HasDegreeAtMost k (fun t => E (t / a)) := by
  obtain ⟨c, hc⟩ := hE
  refine ⟨fun j => a⁻¹ ^ j * c j, fun t => ?_⟩
  change E (t / a) = _
  rw [hc]
  simp only [evalCoefficients, smul_eq_mul, div_eq_mul_inv, mul_pow, mul_assoc]

theorem dilatedObstruction : dilatedObstructionStatement.{u,v} := by
  intro N k d X b g I A p χ hp hg hobs
  rcases hobs with ⟨_, hI, hA, _, hχ, hhor, hint, hheight,
    E, P, hE, hP, hnorm, hgrid, heq⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hI' : 0 < I.length := (div_pos_iff_of_pos_right hp').mp hI
  refine ⟨hp, hI', hA, hg, hχ, hhor, hint, hheight,
    (fun t => E (t / p)), (fun t => P (t / p)), degree_div hE _, degree_div hP _, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hbound⟩ := hnorm
    refine ⟨c, fun t => ?_, hbound⟩
    change E ((I.v + I.length * t) / p) = evalCoefficients k c t
    rw [add_div, mul_div_right_comm]
    exact hc t
  · intro z
    change P (((p : ℝ) * z) / p) ∈ integerLattice
    rw [mul_div_cancel_left₀ _ hp'.ne']
    simpa using hgrid z
  · intro t
    have ht := heq (t / (p : ℝ))
    unfold FilteredNilmanifold.dilate at ht
    rwa [mul_div_cancel₀ _ hp'.ne'] at ht

end

end LocalUniformity.GridD
