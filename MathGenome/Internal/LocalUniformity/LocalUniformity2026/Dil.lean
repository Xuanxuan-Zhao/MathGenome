import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dil

namespace LocalUniformity.Dil

noncomputable section

def ExactPrimeDilations : DilSpec.exactPrimeDilationsType := DilSpec.ExactPrimeDilations
def DilationHypotheses : DilSpec.dilationHypothesesType := DilSpec.DilationHypotheses
def TransferAdmissible : DilSpec.transferAdmissibleType := DilSpec.TransferAdmissible
def DilationAlong : DilSpec.dilationAlongType := DilSpec.DilationAlong
def dilationCoefficient : DilSpec.dilationCoefficientType := DilSpec.dilationCoefficient
def longTwistedSum : DilSpec.longTwistedSumType := @DilSpec.longTwistedSum
def LongTwistBound : DilSpec.longTwistBoundType := DilSpec.LongTwistBound
def LongCriterion : DilSpec.longCriterionType := DilSpec.LongCriterion

private theorem dilationOfList (R : ℝ) (r a : ArithmeticSequence)
    (h : ExactPrimeDilations R r a) (ps : List ℕ)
    (hps : ∀ p ∈ ps, p.Prime ∧ (p : ℝ) ≤ R) :
    ‖(ps.map a).prod‖ ≤ 1 ∧
      ∀ n : ℕ, 0 < n → r (ps.prod * n) = (ps.map a).prod * r n := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hpR⟩ := hps p (List.mem_cons_self ..)
    obtain ⟨ha, hpDil⟩ := h p hp hpR
    obtain ⟨hNorm, hDil⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    simp only [List.prod_cons, List.map_cons]
    constructor
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hNorm
    · intro n hn
      calc
        r (p * ps.prod * n) = r (ps.prod * (p * n)) := by
          congr 1
          ac_rfl
        _ = (ps.map a).prod * r (p * n) := hDil _ (Nat.mul_pos hp.pos hn)
        _ = (a p * (ps.map a).prod) * r n := by
          rw [hpDil n hn]
          ac_rfl

theorem dilationOfProduct : DilSpec.dilationOfProductStatement := by
  intro R r a d h hd hSmooth
  have hFactors : ∀ p ∈ d.primeFactorsList, p.Prime ∧ (p : ℝ) ≤ R := by
    intro p hp
    have hpPrime := Nat.prime_of_mem_primeFactorsList hp
    exact ⟨hpPrime, hSmooth p hpPrime (Nat.dvd_of_mem_primeFactorsList hp)⟩
  have hProduct := dilationOfList R r a h d.primeFactorsList hFactors
  rw [Nat.prod_primeFactorsList hd.ne'] at hProduct
  exact hProduct

end

end LocalUniformity.Dil
