import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompactExamples
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.MetricNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BinaryTrees

namespace PC2D1.FND05.CompactExamples
open MetricNames SequenceTrees CompactData RationalCodes Encodable
noncomputable section
attribute [local instance] PiNat.metricSpace
local notation "ε" => MetricNames.error

private theorem half (n : ℕ) : (1 / 2 : ℝ)^n = ε n := by
  simp [MetricNames.error]

private theorem decrease (n : ℕ) : ε (n+1) < ε n := by
  unfold MetricNames.error
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n))

private theorem pointPR : Primrec₂ point :=
  (Primrec.list_getD false).comp
    (Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst) (Primrec.const []))
    Primrec.snd

@[simp] theorem point_encode (w : List Bool) : point (encode w) = pad w := by
  simp [point]

private theorem pad_initial (w : List Bool) : initial (pad w) w.length = w := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [initial, pad, List.getD]

private theorem close (x : Cantor) (n : ℕ) :
    dist (point (encode (initial x (n+1)))) x < ε n := by
  rw [point_encode]
  apply lt_of_le_of_lt _ (decrease n)
  rw [← half, ← PiNat.mem_cylinder_iff_dist_le, ← cylinder_initial]
  exact pad_initial _

theorem conversionTheorem : conversionSpec := by
  refine ⟨pointPR.to_comp, Computable.encode, ?_, close⟩
  intro x p h n
  exact PiNat.apply_eq_of_dist_lt (by rw [half]; exact h n) le_rfl

private theorem levelPR : Primrec BinaryTrees.level := by
  let f := fun (_ : ℕ) (L : List (List Bool)) =>
    L.map (false :: ·) ++ L.map (true :: ·)
  have hf : Primrec₂ f := Primrec.list_append.comp
    (Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const false) Primrec.snd))
    (Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const true) Primrec.snd))
  apply (Primrec.nat_rec₁ [[]] hf).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [f, BinaryTrees.level, ih]

private theorem nets : HasNets point := by
  refine ⟨fun n => (BinaryTrees.level (n+1)).map encode,
    (Primrec.list_map (g := fun _ w => encode w) (levelPR.comp Primrec.succ) (Primrec.encode.comp Primrec.snd)).to_comp, ?_⟩
  intro n x
  refine ⟨_, List.mem_map.mpr ⟨initial x (n+1), (BinaryTrees.mem_level ..).mpr
    (length_initial ..), rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_comm]
  exact close x n

private theorem search {A : Type} [Primcodable A] (p : A → ℕ → Prop)
    [DecidableRel p] (hp : PrimrecRel p) (h : ∀ a, ∃ n, p a n) :
    Computable (fun a => Nat.find (h a)) := by
  have hc : Computable₂ (fun a n => decide (p a n)) :=
    (show PrimrecPred (fun z : A × ℕ => p z.1 z.2) from hp).decide.to_comp
  apply (Partrec.rfind (p := fun a n => Part.some (decide (p a n))) hc).of_eq_tot
  intro a
  apply Nat.mem_rfind.mpr
  exact ⟨by simp [Nat.find_spec (h a)], fun {m} hm => by simp [Nat.find_min (h a) hm]⟩

theorem intervalTheorem : intervalSpec := by
  obtain ⟨_, hd, _, hc, _, he⟩ := centersTheorem
  obtain ⟨hp, _, _, hg, hu⟩ := dyadicTheorem
  refine ⟨⟨hd, fun z => code |unitRat z.1 - unitRat z.2.1|, ?_, ?_⟩, inferInstance,
    fun n => (List.range (2^n + 1)).map (fun k => code (grid n k)), ?_, ?_⟩
  · exact (hc.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp
  · intro i j n
    rw [rat_code, he, sub_self, abs_zero]
    unfold MetricNames.error
    positivity
  · exact (Primrec.list_map (g := fun n k => code (grid n k))
      (Primrec.list_range.comp (Primrec.succ.comp hp)) hg).to_comp
  intro n x
  have h : 0 < (2 : ℝ)^n := by positivity
  let k := ⌊x.val * 2^n⌋₊
  have hl : (k : ℝ) ≤ x.val * 2^n := Nat.floor_le (mul_nonneg x.property.1 h.le)
  have hk : k ≤ 2^n := by
    have ht := hl.trans (mul_le_of_le_one_left h.le x.property.2)
    exact_mod_cast ht
  refine ⟨code (grid n k), List.mem_map.mpr ⟨k, List.mem_range.mpr
    (Nat.lt_succ_of_le hk), rfl⟩, ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  change |x.val - (unitRat (code (grid n k)) : ℝ)| < ε n
  rw [hu n k hk]
  unfold grid MetricNames.error
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h).mpr hl)), sub_lt_iff_lt_add,
    ← one_div, ← add_div, lt_div_iff₀ h, add_comm]
  exact Nat.lt_floor_add_one _

private theorem distance (x y : Cantor) (h : x ≠ y) :
    dist x y = ε (PiNat.firstDiff x y) :=
  (PiNat.dist_eq_of_ne h).trans (half _)

theorem cantorTheorem : cantorSpec := by
  refine ⟨⟨⟨?_, ?_⟩, PiNat.completeSpace, nets⟩, dist_self, distance⟩
  · rw [Metric.denseRange_iff]
    intro x r hr
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (1/2 : ℝ)^n < r :=
      exists_pow_lt_of_lt_one hr (by norm_num)
    rw [half] at hn
    exact ⟨_, (dist_comm ..).trans_lt ((close x n).trans hn)⟩
  let p := fun (z : ℕ × ℕ × ℕ) (k : ℕ) =>
    point z.1 k ≠ point z.2.1 k ∨ k = z.2.2
  have hp : PrimrecRel p :=
    (Primrec.eq.comp (pointPR.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (pointPR.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).not.or
      (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hex : ∀ z, ∃ k, p z k := fun z => ⟨_, Or.inr rfl⟩
  refine ⟨_, dyadicTheorem.2.2.1.to_comp.comp (search p hp hex), ?_⟩
  intro i j n
  let k := Nat.find (hex (i,j,n))
  change |(rat (code ((2 : ℚ)^k)⁻¹) : ℝ) - dist (point i) (point j)| ≤ ε n
  rw [rat_code]
  push_cast
  have hle : dist (point i) (point j) ≤ ε k := by
    rw [← half, ← PiNat.mem_cylinder_iff_dist_le]
    exact fun m hm => by_contra fun h => Nat.find_min (hex (i,j,n)) hm (Or.inl h)
  unfold MetricNames.error at hle
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  rcases Nat.find_spec (hex (i,j,n)) with h|h
  · have he : ε k ≤ dist (point i) (point j) := by
      rw [← half]
      exact le_of_not_gt fun hh => h (PiNat.apply_eq_of_dist_lt hh le_rfl)
    rw [show ((2:ℝ)^k)⁻¹ = dist (point i) (point j) from le_antisymm he hle, sub_self]
    unfold MetricNames.error
    positivity
  · change k = n at h
    rw [h]
    exact sub_le_self _ dist_nonneg

private theorem ball_eq (x : Cantor) (n : ℕ) (r : ℝ)
    (hr : ε n < r) (hm : ∀ i < n, r ≤ ε i) :
    Metric.ball x r = PiNat.cylinder x n := by
  ext y
  rw [Metric.mem_ball]
  constructor
  · intro hy i hi
    have h := hy.trans_le (hm i hi)
    rw [← half] at h
    exact PiNat.apply_eq_of_dist_lt h le_rfl
  · intro hy
    rw [PiNat.mem_cylinder_iff_dist_le, half] at hy
    exact hy.trans_lt hr

private def rad (n : ℕ) : ℚ := if n = 0 then 2 else (2^(n-1) : ℚ)⁻¹

def toBall (w : List Bool) := Nat.pair (encode w) (code (rad w.length))

theorem toBall_correct (w : List Bool) : basic point (toBall w) = cylinder w := by
  have hpos : 0 < rad w.length := by unfold rad; split <;> positivity
  simp only [basic, toBall, Nat.unpair_pair, point_encode, radiusTheorem.2.1 _ hpos]
  have he := cylinder_initial (pad w) w.length
  rw [pad_initial] at he
  rw [he]
  apply ball_eq
  · cases w.length with
    | zero => norm_num [rad, MetricNames.error]
    | succ n => simpa [rad, MetricNames.error] using decrease n
  · intro i hi
    rw [rad, ite_eq_right (by omega)]
    push_cast
    unfold MetricNames.error
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem toBallPR : Primrec toBall := by
  have h : Primrec (fun n => code (rad n)) := by
    apply (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const (code 2))
      (dyadicTheorem.2.2.1.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))).of_eq
    intro n
    by_cases hn : n = 0 <;> simp [rad, hn]
  exact Primrec₂.natPair.comp Primrec.encode (h.comp Primrec.list_length)

private theorem small (k : ℕ) : ∃ n : ℕ, (2^n : ℚ)⁻¹ < radius k := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1/2 : ℝ)^n < (radius k : ℝ) :=
    exists_pow_lt_of_lt_one (by exact_mod_cast radiusTheorem.1 k) (by norm_num)
  rw [half, MetricNames.error] at hn
  refine ⟨n, (Rat.cast_lt (K := ℝ)).mp ?_⟩
  push_cast
  exact hn

private def depth (k : ℕ) := Nat.find (small k)

private theorem depthC : Computable depth := by
  apply search (fun k n => (2^n : ℚ)⁻¹ < radius k) _ small
  have a := Q.read (radiusTheorem.2.2.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ)))
  have b := Q.read (dyadicTheorem.2.2.1.comp (Primrec.snd : Primrec (@Prod.snd ℕ ℕ)))
  apply (a.le b).not.of_eq
  intro z
  simp [rat_code]

def toWord (k : ℕ) := initial (point k.unpair.1) (depth k.unpair.2)

theorem toWord_correct (k : ℕ) : cylinder (toWord k) = basic point k := by
  rw [toWord, cylinder_initial, basic]
  symm
  apply ball_eq
  · unfold MetricNames.error depth
    have h := (Rat.cast_lt (K := ℝ)).mpr (Nat.find_spec (small k.unpair.2))
    push_cast at h
    exact h
  · intro i hi
    unfold MetricNames.error
    have h := (Rat.cast_le (K := ℝ)).mpr (le_of_not_gt (Nat.find_min (small k.unpair.2) hi))
    push_cast at h
    exact h

private theorem toWordC : Computable toWord := by
  have h : Primrec₂ (fun i n => initial (point i) n) := by
    apply (Primrec.list_map (g := fun (z : ℕ × ℕ) j => point z.1 j)
      (Primrec.list_range.comp Primrec.snd)
      (pointPR.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq
    intro z
    apply List.ext_getElem
    · simp
    · intros
      simp [initial]
  exact h.to_comp.comp (Primrec.fst.comp Primrec.unpair).to_comp
    (depthC.comp (Primrec.snd.comp Primrec.unpair).to_comp)

theorem openTheorem : openSpec := by
  refine ⟨toBall, toWord, toBallPR.to_comp, toWordC, toBall_correct, toWord_correct, ?_, ?_⟩
  · intro s U
    unfold OpenName
    apply forall_congr'
    intro x
    apply iff_congr Iff.rfl
    apply exists_congr
    intro t
    cases hs : s t with
    | none => simp [hs]
    | some w => simp [hs, toBall_correct]
  · intro p U
    simp only [OpenName, toWord_correct]

end
end PC2D1.FND05.CompactExamples
