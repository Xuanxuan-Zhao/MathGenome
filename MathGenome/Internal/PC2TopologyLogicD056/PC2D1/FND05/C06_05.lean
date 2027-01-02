import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C06_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.AffineNormalize

namespace PC2D1.FND05.Affine
namespace Projection

def diff (t u : Term) := t ++ mulTerm 1 true u

lemma value_diff (y : Env) (t u : Term) :
    value y (diff t u) = value y t - value y u := by
  have h : value y (diff t u) = value y t + value y (mulTerm 1 true u) := by
    simp [diff, value]
  rw [h, value_mul]
  simp [signed, sub_eq_add_neg]

def substBound (t : Term) (b : Bound) : ℕ × Term :=
  if b.1 = 0 then (0, diff b.2.2 t)
  else if b.1 = 1 then (0, diff t b.2.2)
  else if b.1 = 2 then b.2
  else (b.2.1 + 1, diff t b.2.2)

lemma subst_ok (y : Env) (t : Term) (b : Bound) :
    test (substBound t b).1 (value y (substBound t b).2) ↔ checkBound y (value y t) b := by
  rcases b with ⟨_|_|_|n,m,u⟩ <;>
    simp [substBound, checkBound, test, value_diff]

def period (c : List Bound) := c.foldr (fun b m => (b.2.1 + 1) * m) 1

lemma period_ok (c : List Bound) :
    0 < period c ∧ ∀ b ∈ c, b.2.1 + 1 ∣ period c := by
  induction c with
  | nil => simp [period]
  | cons b c ih =>
    change 0 < (b.2.1 + 1) * period c ∧ _
    refine ⟨Nat.mul_pos (Nat.succ_pos _) ih.1, fun a ha => ?_⟩
    change a.2.1 + 1 ∣ (b.2.1 + 1) * period c
    rcases List.mem_cons.mp ha with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih.2 _ h) _

def trials (m : ℕ) (c : List Bound) : List Term :=
  ([] :: c.map (fun b => b.2.2)).flatMap fun t =>
    (List.range m).flatMap fun i => [(false,i,0) :: t, (true,i,0) :: t]

lemma near (y : Env) (m : ℕ) (c : List Bound) (z : ℤ) (t : Term)
    (ht : t ∈ ([] :: c.map (fun b => b.2.2))) (hl : value y t - m < z)
    (hu : z < value y t + m) : ∃ u ∈ trials m c, value y u = z := by
  by_cases h : value y t ≤ z
  · let i := (z - value y t).toNat
    refine ⟨(false,i,0) :: t, List.mem_flatMap.mpr ⟨t, ht,
      List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by unfold i; omega), by simp⟩⟩, ?_⟩
    change signed false ((i : ℤ) * 1) + value y t = z
    simp [signed, i]
    omega
  · let i := (value y t - z).toNat
    refine ⟨(true,i,0) :: t, List.mem_flatMap.mpr ⟨t, ht,
      List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by unfold i; omega), by simp⟩⟩, ?_⟩
    change signed true ((i : ℤ) * 1) + value y t = z
    simp [signed, i]
    omega

lemma shift (y : Env) (z w : ℤ) (m : ℕ) (b : Bound)
    (hd : b.2.1 + 1 ∣ m) (hw : (m : ℤ) ∣ w - z)
    (h₁ : z - m ≤ w) (h₂ : w ≤ z + m)
    (far : ¬ (value y b.2.2 - m < z ∧ z < value y b.2.2 + m))
    (hb : checkBound y z b) : checkBound y w b := by
  obtain ⟨k,n,t⟩ := b
  change n + 1 ∣ m at hd
  change ¬ (value y t - m < z ∧ z < value y t + m) at far
  match k with
  | 0 => change value y t ≤ z at hb; change value y t ≤ w; omega
  | 1 => change z ≤ value y t at hb; change w ≤ value y t; omega
  | 2 => exact hb
  | k+3 =>
    change (n : ℤ) + 1 ∣ z - value y t at hb
    change (n : ℤ) + 1 ∣ w - value y t
    have hd' : (n : ℤ) + 1 ∣ (m : ℤ) := by exact_mod_cast hd
    rw [show w - value y t = (w - z) + (z - value y t) by omega]
    exact Int.dvd_add (hd'.trans hw) hb

lemma search (y : Env) (c : List Bound) (z : ℤ)
    (hz : ∀ b ∈ c, checkBound y z b) :
    ∃ t ∈ trials (period c) c, ∀ b ∈ c, checkBound y (value y t) b := by
  let m := period c
  have hm : 0 < m := (period_ok c).1
  induction z using WellFounded.induction (measure Int.natAbs).wf with
  | h z ih =>
    by_cases h : ∃ t ∈ trials m c, value y t = z
    · obtain ⟨t, ht, e⟩ := h
      exact ⟨t, ht, e.symm ▸ hz⟩
    have far (t : Term) (ht : t ∈ ([] :: c.map (fun b => b.2.2))) :
        ¬ (value y t - m < z ∧ z < value y t + m) :=
      fun p => h (near y m c z t ht p.1 p.2)
    have f := far [] (by simp)
    rw [show value y [] = 0 by rfl] at f
    have move (w : ℤ) (hw : (m : ℤ) ∣ w - z) (hl : z - m ≤ w)
        (hu : w ≤ z + m) (hs : w.natAbs < z.natAbs) :=
      ih w hs fun b hb => shift y z w m b ((period_ok c).2 b hb) hw hl hu
        (far _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,hb,rfl⟩))) (hz b hb)
    by_cases hz0 : z < 0
    · exact move (z + m) (by simp) (by omega) le_rfl (by omega)
    · exact move (z - m) (by simp) le_rfl (by omega) (by omega)

def project (c : List Bound) : ParamDNF :=
  (trials (period c) c).map fun t => c.map (substBound t)

lemma project_ok (y : Env) (c : List Bound) :
    evalParams y (project c) ↔ ∃ z, ∀ b ∈ c, checkBound y z b := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨value y t, fun b hb => (subst_ok y t b).mp (h _ (List.mem_map_of_mem hb))⟩
  · rintro ⟨z,hz⟩
    obtain ⟨t,ht,h⟩ := search y c z hz
    refine ⟨_, List.mem_map.mpr ⟨t,ht,rfl⟩, ?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (subst_ok y t b).mpr (h b hb)

def eliminateDNF (p : ℕ × DNF) : ParamDNF :=
  p.2.flatMap fun c => project ((3,p.1 - 1,[]) :: c)

lemma eliminate_ok (y : Env) (p : ℕ × DNF) (hp : 0 < p.1) :
    evalParams y (eliminateDNF p) ↔ ∃ z, normal y z p := by
  have h : evalParams y (eliminateDNF p) ↔
      ∃ c ∈ p.2, evalParams y (project ((3,p.1 - 1,[]) :: c)) := by
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨c,hc,ha⟩ := List.mem_flatMap.mp ha
      exact ⟨c,hc,a,ha,h⟩
    · rintro ⟨c,hc,a,ha,h⟩
      exact ⟨a,List.mem_flatMap.mpr ⟨c,hc,ha⟩,h⟩
  have e : ((p.1 - 1 : ℕ) : ℤ) + 1 = p.1 := by omega
  simp only [h, project_ok, List.forall_mem_cons,
    show ∀ z, checkBound y z (3,p.1 - 1,[]) ↔ (p.1 : ℤ) ∣ z by
      intro z
      change _ + (1 : ℤ) ∣ z - (0 : ℤ) ↔ _
      rw [e,sub_zero]]
  exact ⟨fun ⟨c,hc,z,hz,hb⟩ => ⟨z,hz,c,hc,hb⟩,
    fun ⟨z,hz,c,hc,hb⟩ => ⟨c,hc,z,hz,hb⟩⟩

open Primrec

lemma diff_pr : Primrec₂ diff :=
  (list_append.comp fst (mulTerm_pr.comp (pair (const 1) (pair (const true) snd)))).to₂

lemma subst_pr : Primrec₂ substBound := by
  have k : Primrec (fun p : Term × Bound => p.2.1) := fst.comp snd
  have a : Primrec (fun p : Term × Bound => p.2.2) := snd.comp snd
  have u := snd.comp a
  have d := diff_pr.comp fst u
  unfold Primrec₂ substBound
  exact Primrec.ite (Primrec.eq.comp k (const 0)) (pair (const 0) (diff_pr.comp u fst))
    (Primrec.ite (Primrec.eq.comp k (const 1)) (pair (const 0) d)
      (Primrec.ite (Primrec.eq.comp k (const 2)) a (pair (succ.comp (fst.comp a)) d)))

lemma period_pr : Primrec period := by
  unfold period
  refine list_foldr (h := fun (_ : List Bound) (p : Bound × ℕ) =>
    (p.1.2.1 + 1) * p.2) Primrec.id (const 1) ?_
  exact (nat_mul.comp (succ.comp (fst.comp (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂

lemma trials_pr : Primrec₂ trials := by
  have bases : Primrec (fun p : ℕ × List Bound =>
      ([] : Term) :: p.2.map (fun b => b.2.2)) :=
    list_cons.comp (const []) (list_map snd (snd.comp (snd.comp snd)).to₂)
  unfold Primrec₂ trials
  refine list_flatMap bases ?_
  unfold Primrec₂
  refine list_flatMap (list_range.comp (fst.comp fst)) ?_
  have offset (s : Bool) : Primrec (fun p : ((ℕ × List Bound) × Term) × ℕ =>
      (s,p.2,0) :: p.1.2) :=
    list_cons.comp (pair (const s) (pair snd (const 0))) (snd.comp fst)
  exact (list_cons.comp (offset false) (single_pr (offset true))).to₂

lemma project_pr : Primrec project := by
  unfold project
  refine list_map (trials_pr.comp period_pr Primrec.id) ?_
  unfold Primrec₂
  refine list_map fst ?_
  exact (subst_pr.comp (snd.comp fst) snd).to₂

lemma eliminate_pr : Primrec eliminateDNF := by
  unfold eliminateDNF
  refine list_flatMap snd ?_
  exact (project_pr.comp (list_cons.comp (pair (const 3)
    (pair (nat_sub.comp (fst.comp fst) (const 1)) (const []))) snd)).to₂

end Projection

theorem elimination : Elimination := by
  obtain ⟨compile,hc,hs⟩ := normalization
  refine ⟨Projection.eliminateDNF ∘ compile, Projection.eliminate_pr.comp hc, fun f y => ?_⟩
  exact (Projection.eliminate_ok y (compile f) (hs f).1).trans ((hs f).2 y).2.symm

end PC2D1.FND05.Affine
