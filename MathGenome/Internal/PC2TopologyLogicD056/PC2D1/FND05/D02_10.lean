import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Weihrauch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SparseSum
import Mathlib.Data.Rat.Floor

namespace PC2D1.FND05.D02_10
open MetricNames RationalCodes Weihrauch FND04.PairData FND04.Pair RealOperations SparseSum Filter
noncomputable section

theorem graphs (p : Name) : MetricNames.graph p = OracleBlocks.graph p := by
  ext z
  constructor
  · rintro ⟨n,rfl⟩
    exact (OracleBlocks.sequences.1 p n _).mpr rfl
  · intro h
    change p (fstT z) = sndT z at h
    exact ⟨fstT z, by dsimp; rw [h]; exact (reconstruction z).1⟩

theorem uniform {I : Type} (a : I → Name) {f : Op} (hf : Runs f) :
    UniformOn a (fun i => f (a i)) := by
  obtain ⟨e,he⟩ := hf.index
  exact ⟨e,fun i => by rw [← graphs]; exact he _⟩

def lower (n a : ℕ) := ⌊max 0 (rat a * 2^(n+1))⌋₊

theorem lowerPR : Primrec₂ lower := by
  have pow : Q (fun z : ℕ × ℕ => 2^(z.1+1)) := by
    simpa using Q.nat (dyadicTheorem.1.comp (Primrec.succ.comp
      (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))))
  have h := (Q.const 0).maximum ((Q.read Primrec.snd).mul pow)
  apply (Primrec.nat_div.comp h.1.1 h.2).of_eq
  intro z
  let q := max 0 (rat z.2 * 2^(z.1+1))
  change q.num.toNat / q.den = ⌊q⌋₊
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (le_max_left ..)
  rw [← Int.floor_toNat, Rat.floor_def', ← Int.toNat_of_nonneg hn, Int.ofNat_ediv_ofNat]
  rfl

def rounds (p : Name) : Name := fun z => lower (fstT z) (p (sndT z))
def report (q : Name) : Name := fun n => code (grid (n+1) (q n))

theorem roundsRuns : Runs rounds := by
  unfold rounds
  simpa using! (fixed (lowerPR.comp fstT_pr sndT_pr)).comp
    ((fixed fstT_pr).pair (readName.comp (fixed sndT_pr)))

theorem reportRuns : Runs report := by
  unfold report
  simpa using! (fixed (dyadicTheorem.2.2.2.1.comp
    (Primrec.succ.comp fstT_pr) sndT_pr)).comp ((fixed Primrec.id).pair readName)

theorem stable {p} (hp : p ∈ supProblem.dom) : rounds p ∈ limProblem.dom := by
  intro n
  let f := fun s => lower n (p s)
  have hm : Monotone f := fun i j hij => Nat.floor_mono
    (max_le_max le_rfl (mul_le_mul_of_nonneg_right (hp.1 hij) (by positivity)))
  have hb : BddAbove (Set.range f) := by
    refine ⟨⌊max 0 ((1:ℚ) * 2^(n+1))⌋₊, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact Nat.floor_mono (max_le_max le_rfl
      (mul_le_mul_of_nonneg_right (hp.2 s).2 (by positivity)))
  obtain ⟨s,hs⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  refine ⟨sSup (Set.range f),s,fun t ht => ?_⟩
  simp only [rounds,OracleBlocks.Machine.left,OracleBlocks.Machine.right]
  exact le_antisymm (le_csSup hb (Set.mem_range_self t)) (hs ▸ hm ht : sSup (Set.range f) ≤ f t)

theorem accurate {p q} (hp : p ∈ supProblem.dom) (hq : limProblem.solves (rounds p) q) :
    supProblem.solves p (report q) := by
  have hb : BddAbove (Set.range fun s => center (p s)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨s,rfl⟩
    exact (show (rat (p s) : ℝ) ≤ 1 by exact_mod_cast (hp.2 s).2)
  let x := sSup (Set.range fun s => center (p s))
  have hx : IsLUB (Set.range fun s => center (p s)) x := isLUB_csSup (Set.range_nonempty _) hb
  refine ⟨x,hx,fun n => ?_⟩
  obtain ⟨s,hs⟩ := hq n
  have eq (t) (ht : s ≤ t) : ⌊rat (p t) * 2^(n+1)⌋₊ = q n := by
    have hn := (hp.2 t).1
    simpa [rounds, lower, max_eq_right (show 0 ≤ rat (p t) * 2^(n+1) by positivity)]
      using hs t ht
  have lo : grid (n+1) (q n) ≤ rat (p s) := by
    rw [grid,div_le_iff₀ (by positivity),← eq s le_rfl]
    exact Nat.floor_le (mul_nonneg (hp.2 s).1 (by positivity))
  have l : center (report q n) ≤ x := by
    refine le_trans ?_ (hx.1 (Set.mem_range_self s))
    simpa [center,report,rat_code] using Rat.cast_le (K := ℝ) |>.mpr lo
  have u : x ≤ center (report q n) + error (n+1) := by
    apply hx.2
    rintro _ ⟨t,rfl⟩
    have h := Nat.lt_floor_add_one (rat (p (max s t)) * 2^(n+1))
    rw [eq _ (le_max_left ..)] at h
    have hu : rat (p t) ≤ grid (n+1) (q n) + eps (n+1) := by
      refine (hp.1 (le_max_right s t)).trans ?_
      rw [grid,eps,← one_div,← add_div,le_div_iff₀ (by positivity)]
      exact h.le
    simpa [center,report,rat_code] using Rat.cast_le (K := ℝ) |>.mpr hu
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr l)]
  have he : error (n+1) < error n := by
    unfold error
    rw [← one_div, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by rw [pow_succ]; linarith [show (0:ℝ) < 2^n by positivity])
  linarith

theorem supToLim : Reducible supProblem limProblem := by
  refine ⟨rounds,fun _ => report, uniform _ roundsRuns,?_,fun _ => stable,
    fun _ hp _ hq => accurate hp hq⟩
  exact (UniformOn.projections _ _).2.comp (uniform _ reportRuns)

/-- At (j,d) compare entry j = (i,s) with (i,s+d). Repeated emissions
are harmless because the sparse sum uses a set of seen indices. -/
def later (z : ℕ) := pairT (fstT (fstT z)) (sndT (fstT z) + sndT z)
def changes (p : Name) : Name := fun z =>
  if p (fstT z) = p (later z) then 0 else fstT z + 1

theorem changesRuns : Runs changes := by
  have hl : Primrec later := pairT_pr.comp (fstT_pr.comp fstT_pr)
    (Primrec.nat_add.comp (sndT_pr.comp fstT_pr) sndT_pr)
  have ht := Primrec.ite (Primrec.eq.comp (fstT_pr.comp sndT_pr) (sndT_pr.comp sndT_pr))
    (Primrec.const 0) (Primrec.succ.comp fstT_pr)
  unfold changes
  simpa using! (fixed ht).comp ((fixed fstT_pr).pair
    ((readName.comp (fixed fstT_pr)).pair (readName.comp (fixed hl))))

theorem absent (p : Name) (i s : ℕ) :
    pairT i s ∉ Enumeration.entries (changes p) ↔
    ∀ t ≥ s, p (pairT i t) = p (pairT i s) := by
  constructor
  · intro h t ht
    by_contra hn
    apply h
    exact ⟨pairT (pairT i s) (t-s), by simp [changes,later,Nat.add_sub_of_le ht,Ne.symm hn]⟩
  · rintro h ⟨z,hz⟩
    unfold changes at hz
    split at hz
    · omega
    · rename_i hn
      have he := Nat.succ.inj hz
      apply hn
      simp [later,he,h _ (Nat.le_add_right s (sndT z))]

def sums (p : Name) := stage (changes p)

theorem sumsSpec (p : Name) :
    sums p ∈ supProblem.dom ∧
    IsLUB (Set.range fun s => center (sums p s)) (value (Enumeration.entries (changes p))) := by
  obtain ⟨hm,hi,_,_,ht⟩ := approximation.2.2 (changes p) _ rfl
  exact ⟨⟨hm,hi⟩,isLUB_of_tendsto_atTop (fun _ _ h => Rat.cast_le.mpr (hm h)) ht⟩

open scoped Classical in
def answer (p : Name) : Name := fun i =>
  if h : ∃ v, settles p i v then h.choose else 0

theorem answers {p} (hp : p ∈ limProblem.dom) : limProblem.solves p (answer p) := by
  intro i
  simpa only [answer,dif_pos (hp i)] using (hp i).choose_spec

theorem limToSup : Reducible limProblem supProblem := by
  refine ⟨sums,fun p _ => answer p, (uniform _ changesRuns).comp (uniform _ stages),
    ?_,fun p _ => (sumsSpec p).1,fun _ hp _ _ => answers hp⟩
  let D := replies limProblem supProblem sums
  let p : D → Name := fun z => z.val.1
  let q : D → Name := fun z => z.val.2
  obtain ⟨e,decode,hd,_,correct⟩ := recovery
  have ud : UniformOn q (fun z => decode (q z)) :=
    ⟨e,fun z => by rw [← graphs]; exact hd _⟩
  obtain ⟨up,uq⟩ := UniformOn.projections p q
  apply (up.pair (uq.comp ud)).comp
  obtain ⟨k,hk⟩ := seekResult ((fixed sndT_pr).comp readName) ((fixed fstT_pr).comp readName)
  refine ⟨k,fun z => ?_⟩
  have hp : p z ∈ limProblem.dom := z.property.1
  have hq : supProblem.solves (sums (p z)) (q z) := z.property.2
  obtain ⟨x,hx,hv⟩ := hq
  rw [hx.unique (sumsSpec (p z)).2] at hv
  let a := Weihrauch.pack (p z) (decode (q z))
  have zero (i s) : sndT (a (pairT i s)) = 0 ↔
      ∀ t ≥ s, p z (pairT i t) = p z (pairT i s) := by
    rw [← absent]
    simp [a,Weihrauch.pack,correct _ _ hv]
  have ex (i) : ∃ s, sndT (a (pairT i s)) = 0 := by
    obtain ⟨s,hs⟩ := answers hp i
    exact ⟨s,(zero i s).mpr (fun t ht => (hs t ht).trans (hs s le_rfl).symm)⟩
  have ok (i s) (hs : sndT (a (pairT i s)) = 0) :
      fstT (a (pairT i s)) = answer (p z) i := by
    obtain ⟨u,hu⟩ := answers hp i
    have h := ((zero i s).mp hs (max s u) (le_max_left ..)).symm.trans
      (hu _ (le_max_right ..))
    simpa [a,Weihrauch.pack] using h
  obtain ⟨r,hr,_,he⟩ := hk a (fun i v => v = answer (p z) i) ex ok
  rw [show r = answer (p z) from funext he, graphs] at hr
  exact hr

theorem equivalence : Equivalent limProblem supProblem := ⟨limToSup,supToLim⟩

end
end PC2D1.FND05.D02_10
