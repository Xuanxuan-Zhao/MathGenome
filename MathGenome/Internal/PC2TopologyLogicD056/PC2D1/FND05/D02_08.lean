import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Integral
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Bumps
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02

namespace PC2D1.FND05.D02_08
open MetricNames RationalCodes Enumeration RealOperations PrefixOpen
open FND04.PairData FND04.Pair
noncomputable section

private def target (e : ℕ) := dyBall (code 0) (e+1)

private theorem detects (e : ℕ) :
    Bumps.c e ∈ (deriv Bumps.series) ⁻¹' basic center (target e) ↔ e ∉ K := by
  classical
  rw [Set.mem_preimage, target, dyBall_mem, Bumps.smooth.2.2, center, rat_code,
    Rat.cast_zero, Real.dist_eq, sub_zero]
  by_cases he : e ∈ K
  · rw [ite_eq_left he, Bumps.h, abs_of_pos (pos e)]
    have h : error (e+1) < error e := by
      unfold error
      exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
        (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))
    simp [he, h.not_gt]
  · simp [he, pos]

private def inside (e k : ℕ) :=
  |eps (e+1) - rat k.unpair.1| < radius k.unpair.2

private theorem inside_iff (e k : ℕ) :
    inside e k ↔ Bumps.c e ∈ basic center k := by
  unfold inside
  rw [← Rat.cast_lt (K := ℝ)]
  simp [basic, Metric.mem_ball, Real.dist_eq, Bumps.c, center]

private instance (e k : ℕ) : Decidable (inside e k) := by
  unfold inside
  infer_instance

-- A stage encodes the input e, an enumeration time t, and a proposed ball k.
private def emit (z v : ℕ) :=
  if v = sndT (sndT z) + 1 ∧ inside (fstT z) (sndT (sndT z)) then fstT z + 1 else 0

private theorem emitPR : Primrec (fun x => emit (fstT x) (sndT x)) := by
  have e := fstT_pr.comp fstT_pr
  have k := sndT_pr.comp (sndT_pr.comp fstT_pr)
  have qr := Q.read (radiusTheorem.2.2.comp (Primrec.snd.comp (Primrec.unpair.comp k)))
  have hd := qlt (((qeps (Primrec.succ.comp e)).sub
    (Q.read (Primrec.fst.comp (Primrec.unpair.comp k)))).absolute) qr
  simp only [rat_code] at hd
  exact Primrec.ite ((Primrec.eq.comp sndT_pr (Primrec.succ.comp k)).and hd)
    (Primrec.succ.comp e) (.const 0)

private def stream (p : Name) (z : ℕ) :=
  emit z (p (pairT (target (fstT z)) (fstT (sndT z))))

private theorem streamComp {p : Name} (hp : Computable p) : Computable (stream p) := by
  have ht : Primrec target :=
    Primrec₂.natPair.comp (.const _) (dyadicTheorem.2.2.1.comp Primrec.succ)
  have hv := hp.comp (pairT_pr.comp (ht.comp fstT_pr) (fstT_pr.comp sndT_pr)).to_comp
  have h := emitPR.to_comp.comp (pairT_pr.to_comp.comp Computable.id hv)
  simp only [(projections _ _).1, (projections _ _).2, id_eq] at h
  exact h

private theorem streamEntries {p : Name} (hn : FunctionName center center p (deriv Bumps.series)) :
    entries (stream p) = Kᶜ := by
  ext e
  change (∃ z, stream p z = e+1) ↔ e ∉ K
  rw [← detects, hn (target e) (Bumps.c e)]
  constructor
  · rintro ⟨z,hz⟩
    unfold stream emit at hz
    split at hz
    · next h =>
        have he := Nat.succ.inj hz
        subst e
        exact ⟨_,_,h.1,(inside_iff ..).mp h.2⟩
    · omega
  · rintro ⟨t,k,ht,hk⟩
    refine ⟨pairT e (pairT t k),?_⟩
    simp only [stream, emit, (projections e _).1, (projections e _).2,
      (projections t k).1, (projections t k).2, ht, inside_iff, hk, and_self, ite_true]

theorem integrationAndDerivative : statement := by
  refine ⟨Integral.integral, Bumps.series, Bumps.effective, Bumps.smooth.1, ?_⟩
  rintro ⟨p,hp,hn⟩
  exact C02_02.notCEComplK ((C02_01.presentations Kᶜ).2.2.1.mpr
    ⟨stream p, streamComp hp, streamEntries hn⟩)

end
end PC2D1.FND05.D02_08
