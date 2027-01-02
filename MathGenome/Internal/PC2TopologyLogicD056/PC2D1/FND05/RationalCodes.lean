import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RationalCodes
import Mathlib.Tactic.Ring
namespace PC2D1.FND05.RationalCodes

theorem integer_code (z : ℤ) : integer (zCode z) = z := by
  simp only [integer, zCode, Nat.unpair_pair]
  omega

theorem rat_code (q : ℚ) : rat (code q) = q := by
  simp [rat, code, integer_code, Rat.mkRat_self]

theorem unit_code (q : ℚ) (h : q ∈ Set.Icc (0 : ℚ) 1) : unitRat (code q) = q := by
  rw [unitRat, rat_code, clip, min_eq_left h.2, max_eq_right h.1]

variable {A : Type} [Primcodable A]

def Z (f : A → ℤ) := Primrec (fun x => (f x).toNat) ∧ Primrec (fun x => (-f x).toNat)
def Q (f : A → ℚ) := Z (fun x => (f x).num) ∧ Primrec (fun x => (f x).den)

namespace Z
variable {f g : A → ℤ}

theorem encode (h : Z f) : Primrec (fun x => zCode (f x)) := Primrec₂.natPair.comp h.1 h.2

theorem const (z : ℤ) : Z (fun _ : A => z) := ⟨Primrec.const _, Primrec.const _⟩

theorem diff {a b : A → ℕ} (ha : Primrec a) (hb : Primrec b)
    (e : ∀ x, (a x : ℤ) - b x = f x) : Z f :=
  ⟨(Primrec.nat_sub.comp ha hb).of_eq (fun x => by rw [← e]; omega),
   (Primrec.nat_sub.comp hb ha).of_eq (fun x => by rw [← e]; omega)⟩

theorem nat {a : A → ℕ} (ha : Primrec a) : Z (fun x => a x) :=
  diff ha (Primrec.const 0) (by simp)

theorem read {a : A → ℕ} (ha : Primrec a) : Z (fun x => integer (a x)) :=
  diff (Primrec.fst.comp (Primrec.unpair.comp ha))
    (Primrec.snd.comp (Primrec.unpair.comp ha)) (fun _ => rfl)

theorem neg (h : Z f) : Z (fun x => -f x) :=
  ⟨h.2, h.1.of_eq (by simp)⟩

theorem mag (h : Z f) : Primrec (fun x => (f x).natAbs) :=
  (Primrec.nat_add.comp h.1 h.2).of_eq (fun x => by omega)

theorem sign (h : Z f) : Z (fun x => (f x).sign) := by
  apply diff (Primrec.nat_min.comp h.1 (Primrec.const 1))
    (Primrec.nat_min.comp h.2 (Primrec.const 1))
  intro x
  cases f x with
  | ofNat n => cases n <;> simp [Int.sign]
  | negSucc n => simp [Int.sign]

theorem add (h : Z f) (k : Z g) : Z (fun x => f x + g x) :=
  diff (Primrec.nat_add.comp h.1 k.1) (Primrec.nat_add.comp h.2 k.2) (fun x => by omega)

theorem sub (h : Z f) (k : Z g) : Z (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Z f) (k : Z g) : Z (fun x => f x * g x) := by
  apply diff (Primrec.nat_add.comp (Primrec.nat_mul.comp h.1 k.1) (Primrec.nat_mul.comp h.2 k.2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp h.1 k.2) (Primrec.nat_mul.comp h.2 k.1))
  intro x
  push_cast
  have e (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  exact (show _ = _ from by
    calc
      _ = ((↑(f x).toNat : ℤ) - (-f x).toNat) * ((↑(g x).toNat : ℤ) - (-g x).toNat) := by ring
      _ = _ := by rw [e, e])

theorem le (h : Z f) (k : Z g) : PrimrecPred (fun x => f x ≤ g x) :=
  (Primrec.eq.comp (h.sub k).1 (Primrec.const 0)).of_eq (fun x => by dsimp; omega)

theorem branch {p : A → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (h : Z f) (k : Z g) : Z (fun x => if p x then f x else g x) :=
  ⟨(Primrec.ite hp h.1 k.1).of_eq (fun x => by by_cases e : p x <;> simp [e]),
   (Primrec.ite hp h.2 k.2).of_eq (fun x => by by_cases e : p x <;> simp [e])⟩

end Z

theorem integerTheorem : integerSpec := by
  have h := Z.read (Primrec.id : Primrec (@id ℕ))
  have a := Z.read (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))
  have b := Z.read (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
  refine ⟨(Z.nat Primrec.id).encode, h.mag, h.sign.encode, h.neg.encode,
    (a.add b).encode, (a.sub b).encode, (a.mul b).encode, ?_, a.le b, ?_, ?_⟩
  · simpa only [Primrec₂, Function.uncurry, max_def] using (Z.branch (a.le b) b a).encode
  · exact (b.le a).not.of_eq (fun _ => not_le)
  · exact ((a.le b).and (b.le a)).of_eq (fun _ => le_antisymm_iff.symm)

theorem gcdPR : Primrec₂ Nat.gcd := by
  let P (x : ℕ × ℕ) (d : ℕ) := x.1 % d = 0 ∧ x.2 % d = 0
  have hp : PrimrecRel P :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)).and
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0))
  let : DecidableRel P := fun x d => by unfold P; infer_instance
  apply Primrec₂.mk
  apply (Primrec.nat_findGreatest (Primrec.nat_add.comp Primrec.fst Primrec.snd) hp).of_eq
  rintro ⟨a,b⟩
  simp only [Nat.findGreatest_eq_iff, P, ← Nat.dvd_iff_mod_eq_zero]
  refine ⟨?_, fun _ => ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right ..⟩, ?_⟩
  · by_cases h : a = 0
    · simp [h]
    · have := Nat.gcd_le_left b (Nat.pos_of_ne_zero h)
      omega
  · rintro n hn hb ⟨h,k⟩
    by_cases e : a.gcd b = 0
    · simp [Nat.gcd_eq_zero_iff.mp e] at hb
      omega
    exact hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero e) (Nat.dvd_gcd h k))

private theorem divPosPart (z : ℤ) (d : ℕ) : z.toNat / d = (z / (d : ℤ)).toNat := by
  rcases le_total 0 z with h | h
  · lift z to ℕ using h
    simp [← Int.natCast_ediv]
  · have he : z / (d : ℤ) ≤ 0 := by
      by_cases e : d = 0
      · simp [e]
      exact Int.ediv_nonpos_of_nonpos_of_neg h (by omega)
    simp [Int.toNat_of_nonpos h, Int.toNat_of_nonpos he]

theorem Z.exactDiv {f : A → ℤ} {d : A → ℕ} (h : Z f) (k : Primrec d)
    (hd : ∀ x, d x ∣ (f x).natAbs) : Z (fun x => f x / (d x : ℤ)) :=
  ⟨(Primrec.nat_div.comp h.1 k).of_eq (fun x => divPosPart ..),
   (Primrec.nat_div.comp h.2 k).of_eq (fun x => by
      rw [divPosPart, Int.neg_ediv_of_dvd (Int.ofNat_dvd_left.mpr (hd x))])⟩

namespace Q
variable {f g : A → ℚ}

theorem encode (h : Q f) : Primrec (fun x => code (f x)) := Primrec₂.natPair.comp h.1.encode h.2
theorem const (q : ℚ) : Q (fun _ : A => q) := ⟨Z.const _, Primrec.const _⟩

theorem make {a : A → ℤ} {d : A → ℕ} (h : Z a) (k : Primrec d) :
    Q (fun x => mkRat (a x) (d x)) := by
  have c := gcdPR.comp k h.mag
  have t := Primrec.eq.comp k (Primrec.const 0)
  constructor
  · simp only [Rat.num_mkRat]
    exact Z.branch t (Z.const 0) (h.exactDiv c (fun _ => Nat.gcd_dvd_right ..))
  · simp only [Rat.den_mkRat]
    exact Primrec.ite t (Primrec.const 1) (Primrec.nat_div.comp k c)

theorem read {a : A → ℕ} (ha : Primrec a) : Q (fun x => rat (a x)) :=
  make (Z.read (Primrec.fst.comp (Primrec.unpair.comp ha)))
    (Primrec.snd.comp (Primrec.unpair.comp ha))

theorem neg (h : Q f) : Q (fun x => -f x) := ⟨h.1.neg, h.2⟩

theorem add (h : Q f) (k : Q g) : Q (fun x => f x + g x) := by
  simp only [Rat.add_def']
  exact make ((h.1.mul (Z.nat k.2)).add (k.1.mul (Z.nat h.2))) (Primrec.nat_mul.comp h.2 k.2)

theorem sub (h : Q f) (k : Q g) : Q (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Q f) (k : Q g) : Q (fun x => f x * g x) := by
  simp only [Rat.mul_def']
  exact make (h.1.mul k.1) (Primrec.nat_mul.comp h.2 k.2)

theorem inv (h : Q f) : Q (fun x => (f x)⁻¹) := by
  unfold Q
  simp only [Rat.num_inv, Rat.den_inv]
  exact ⟨h.1.sign.mul (Z.nat h.2), Primrec.ite
    ((Primrec.eq.comp h.1.mag (Primrec.const 0)).of_eq (fun _ => Int.natAbs_eq_zero))
    (Primrec.const 1) h.1.mag⟩

theorem le (h : Q f) (k : Q g) : PrimrecPred (fun x => f x ≤ g x) :=
  ((h.1.mul (Z.nat k.2)).le (k.1.mul (Z.nat h.2))).of_eq (fun _ => (Rat.le_iff ..).symm)

theorem eq (h : Q f) (k : Q g) : PrimrecPred (fun x => f x = g x) :=
  ((h.le k).and (k.le h)).of_eq (fun _ => le_antisymm_iff.symm)

theorem branch {p : A → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (h : Q f) (k : Q g) : Q (fun x => if p x then f x else g x) := by
  unfold Q
  simp only [apply_ite Rat.num, apply_ite Rat.den]
  exact ⟨Z.branch hp h.1 k.1, Primrec.ite hp h.2 k.2⟩

theorem maximum (h : Q f) (k : Q g) : Q (fun x => max (f x) (g x)) := by
  simp only [max_def]
  exact branch (h.le k) k h

theorem minimum (h : Q f) (k : Q g) : Q (fun x => min (f x) (g x)) := by
  simp only [min_def]
  exact branch (h.le k) h k

theorem absolute (h : Q f) : Q (fun x => |f x|) := by
  simp only [abs_eq_max_neg]
  exact h.maximum h.neg

theorem clipped (h : Q f) : Q (fun x => clip (f x)) :=
  (const 0).maximum (h.minimum (const 1))

theorem nat {a : A → ℕ} (ha : Primrec a) : Q (fun x => a x) :=
  ⟨Z.nat ha, Primrec.const 1⟩

end Q

theorem codingTheorem : codingSpec := by
  have z := Z.read (Primrec.id : Primrec (@id ℕ))
  have h := Q.read (Primrec.id : Primrec (@id ℕ))
  refine ⟨integer_code, rat_code, unit_code, ?_, ?_, ?_, z.encode, h.encode,
    h.clipped.encode, h.1.encode, h.2, (Q.make (Z.read Primrec.fst) Primrec.snd).encode⟩
  · apply (Primrec.eq.comp z.encode Primrec.id).of_eq
    exact fun i => ⟨fun e => ⟨integer i, e⟩, by rintro ⟨a,rfl⟩; simp [integer_code]⟩
  · apply (Primrec.eq.comp h.encode Primrec.id).of_eq
    exact fun i => ⟨fun e => ⟨rat i, e⟩, by rintro ⟨a,rfl⟩; simp [rat_code]⟩
  · apply (Primrec.eq.comp h.clipped.encode Primrec.id).of_eq
    intro i
    constructor
    · exact fun e => ⟨unitRat i, ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩, e⟩
    · rintro ⟨a, ha, rfl⟩
      exact congrArg code (unit_code a ha)

theorem arithmeticTheorem : arithmeticSpec := by
  have h := Q.read (Primrec.id : Primrec (@id ℕ))
  have a := Q.read (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))
  have b := Q.read (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
  refine ⟨h.neg.encode, h.absolute.encode, (a.add b).encode, (a.sub b).encode,
    (a.mul b).encode, (a.maximum b).encode, (a.minimum b).encode, a.le b,
    (b.le a).not.of_eq (fun _ => not_le), a.eq b, ?_, ?_⟩
  · exact Primrec.ite (h.eq (Q.const 0)) (Primrec.const none)
      (Primrec.option_some.comp h.inv.encode)
  · simp only [div_eq_mul_inv]
    exact Primrec.ite (b.eq (Q.const 0)) (Primrec.const none)
      (Primrec.option_some.comp (a.mul b.inv).encode)

theorem dyadicTheorem : dyadicSpec := by
  have p : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have t := p.comp (Primrec.const 2) Primrec.id
  have u : Q (fun n : ℕ => 2 ^ n) := by
    simpa using Q.nat t
  refine ⟨t, u.encode, u.inv.encode, ?_, ?_⟩
  · have v : Q (fun x : ℕ × ℕ => 2 ^ x.1) := by
      simpa using Q.nat (t.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ)))
    simp only [grid, div_eq_mul_inv]
    exact ((Q.nat Primrec.snd).mul v.inv).encode
  · intro n k hk
    apply unit_code
    unfold grid
    have e : (0 : ℚ) < 2 ^ n := pow_pos (by decide) _
    exact ⟨div_nonneg (Nat.cast_nonneg _) e.le, (div_le_one e).mpr (by exact_mod_cast hk)⟩

theorem centersTheorem : centersSpec := by
  have a := Q.read (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))
  have b := Q.read (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
  have dense : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  refine ⟨?_, ?_, (a.sub b).absolute.encode, (a.clipped.sub b.clipped).absolute.encode, ?_, ?_⟩
  · apply Metric.denseRange_iff.mpr
    intro x r hr
    obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp dense x r hr
    exact ⟨code q, by simpa only [center, rat_code] using hq⟩
  · apply Metric.denseRange_iff.mpr
    intro x r hr
    obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp dense x.val r hr
    refine ⟨code q, ?_⟩
    change dist x.val (↑(unitRat (code q)) : ℝ) < r
    rw [unitRat, rat_code, clip, Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one]
    rw [Real.dist_eq, abs_sub_lt_iff] at hq ⊢
    constructor
    · rw [sub_lt_comm]
      apply lt_max_of_lt_right
      exact lt_min (sub_lt_comm.mp hq.1) ((sub_lt_self _ hr).trans_le x.property.2)
    · rw [sub_lt_iff_lt_add]
      exact max_lt (x.property.1.trans_lt (lt_add_of_pos_left _ hr))
        ((min_le_left ..).trans_lt (sub_lt_iff_lt_add.mp hq.2))
  · intro i j
    simp [Real.dist_eq, center]
  · intro i j
    change dist (↑(unitRat i) : ℝ) (↑(unitRat j)) = _
    simp [Real.dist_eq]

end PC2D1.FND05.RationalCodes
