import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvAdditiveGraph
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Pointwise BigOperators
open Finset

namespace LocalUniformity.InvAdditiveGraph

open InvAdditiveGraphSpec

noncomputable section

private theorem mem_signedSum {G : Type} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {k l : ℕ} {x : G} :
    x ∈ signedSum B k l ↔ ∃ u ∈ k • B, ∃ v ∈ l • B, u - v = x := by
  cases Subsingleton.elim (inferInstance : DecidableEq G) (Classical.decEq G)
  classical
  change x ∈ k • B - l • B ↔ _
  exact mem_sub

private theorem signed_mono {G : Type} [AddCommGroup G] [DecidableEq G]
    {B D : Finset G} (h : B ⊆ D) (k l : ℕ) : signedSum B k l ⊆ signedSum D k l := by
  intro x hx
  rcases mem_signedSum.mp hx with ⟨u, hu, v, hv, rfl⟩
  exact mem_signedSum.mpr ⟨u, nsmul_le_nsmul_right h k hu, v, nsmul_le_nsmul_right h l hv, rfl⟩

private theorem signed_add {G : Type} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {k l i j : ℕ} {x y : G}
    (hx : x ∈ signedSum B k l) (hy : y ∈ signedSum B i j) :
    x + y ∈ signedSum B (k+i) (l+j) := by
  rcases mem_signedSum.mp hx with ⟨a, ha, b, hb, rfl⟩
  rcases mem_signedSum.mp hy with ⟨c, hc, d, hd, rfl⟩
  refine mem_signedSum.mpr ⟨a+c, ?_, b+d, ?_, by abel⟩
  · rw [add_nsmul]
    exact mem_add.mpr ⟨a, ha, c, hc, rfl⟩
  · rw [add_nsmul]
    exact mem_add.mpr ⟨b, hb, d, hd, rfl⟩

private theorem signed_neg {G : Type} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {k l : ℕ} {x : G} (hx : x ∈ signedSum B k l) :
    -x ∈ signedSum B l k := by
  rcases mem_signedSum.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact mem_signedSum.mpr ⟨b, hb, a, ha, by abel⟩

private theorem signed_pad {G : Type} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {k l : ℕ} {x b : G} (hx : x ∈ signedSum B k l) (hb : b ∈ B) :
    x ∈ signedSum B (k+1) (l+1) := by
  have hz : 0 ∈ signedSum B 1 1 :=
    mem_signedSum.mpr ⟨b, by simpa, b, by simpa, sub_self b⟩
  simpa only [add_zero] using signed_add hx hz

private theorem image_signed {G K : Type} [AddCommGroup G] [AddCommGroup K]
    [DecidableEq G] [DecidableEq K] (φ : G →+ K) (B : Finset G) (k l : ℕ) :
    (signedSum B k l).image φ = signedSum (B.image φ) k l := by
  cases Subsingleton.elim (inferInstance : DecidableEq G) (Classical.decEq G)
  cases Subsingleton.elim (inferInstance : DecidableEq K) (Classical.decEq K)
  classical
  change (k • B - l • B).image φ = k • B.image φ - l • B.image φ
  have hsub (S T : Finset G) : (S - T).image φ = S.image φ - T.image φ :=
    Finset.image_image₂_distrib (map_sub φ)
  rw [hsub, Finset.image_nsmul, Finset.image_nsmul]

private theorem mem_graph {V : Type} {H : Finset ℕ} {g : ℕ → V} {x : ℤ × V} :
    x ∈ graph H g ↔ ∃ h ∈ H, ((h : ℤ), g h) = x := by
  classical
  exact mem_image

private theorem graph_card {V : Type} (H : Finset ℕ) (g : ℕ → V) :
    (graph H g).card = H.card := by
  classical
  unfold graph
  apply card_image_of_injective
  intro a b hab
  have hab' : (a : ℤ) = (b : ℤ) := congrArg Prod.fst hab
  exact_mod_cast hab'

private theorem graph_isGraph {V : Type} (H : Finset ℕ) (g : ℕ → V) :
    IsGraph (graph H g) := by
  intro x hx y hy he
  rcases mem_graph.mp hx with ⟨a, _, rfl⟩
  rcases mem_graph.mp hy with ⟨b, _, rfl⟩
  change (a : ℤ) = (b : ℤ) at he
  have h : a = b := by exact_mod_cast he
  subst b
  rfl

private theorem vertical_count {V : Type} [AddCommGroup V]
    (B : Finset (ℤ × V)) (hB : IsGraph B) :
    (vertical (signedSum B 8 8)).card * B.card ≤ (signedSum B 9 8).card := by
  classical
  rw [← card_product]
  apply card_le_card_of_injOn (fun z : (ℤ × V) × (ℤ × V) => z.1 + z.2)
  · intro z hz
    rcases mem_product.mp hz with ⟨hv, hb⟩
    have hv' : z.1 ∈ signedSum B 8 8 := (mem_filter.mp hv).1
    rcases mem_signedSum.mp hv' with ⟨u, hu, v, hv, huv⟩
    refine mem_signedSum.mpr ⟨u + z.2, ?_, v, hv, ?_⟩
    · change u + z.2 ∈ (8 + 1) • B
      rw [add_nsmul, one_nsmul]
      exact mem_add.mpr ⟨u, hu, z.2, hb, rfl⟩
    · change u + z.2 - v = z.1 + z.2
      rw [← huv]
      abel
  · intro z hz w hw he
    rcases mem_product.mp hz with ⟨hvz, hbz⟩
    rcases mem_product.mp hw with ⟨hvw, hbw⟩
    have hz0 : z.1.1 = 0 := (mem_filter.mp hvz).2
    have hw0 : w.1.1 = 0 := (mem_filter.mp hvw).2
    have he' : z.1.1 + z.2.1 = w.1.1 + w.2.1 := congrArg Prod.fst he
    have hh : z.2 = w.2 := hB hbz hbw (by simpa [hz0, hw0] using he')
    change z.1 + z.2 = w.1 + w.2 at he
    rw [← hh] at he
    exact Prod.ext (add_right_cancel he) hh

theorem verticalCount : verticalCountStatement := by
  intro d B hB
  exact vertical_count B hB

private theorem nsmul_fst_bounds {V : Type} [AddCommGroup V] [DecidableEq V]
    {B : Finset (ℤ × V)} {N : ℕ} (hB : ∀ z ∈ B, 0 ≤ z.1 ∧ z.1 ≤ (N : ℤ))
    (k : ℕ) {z : ℤ × V} (hz : z ∈ k • B) :
    0 ≤ z.1 ∧ z.1 ≤ (k : ℤ) * N := by
  induction k generalizing z with
  | zero =>
    simp only [zero_nsmul, mem_zero] at hz
    subst z
    simp
  | succ k ih =>
    rw [succ_nsmul] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    obtain ⟨hx₀, hx₁⟩ := ih hx
    obtain ⟨hy₀, hy₁⟩ := hB y hy
    change 0 ≤ x.1 + y.1 ∧ x.1 + y.1 ≤ (↑(k + 1) : ℤ) * N
    push_cast
    constructor <;> nlinarith

private theorem signed_fst_bounds {V : Type} [AddCommGroup V] [DecidableEq V]
    {B : Finset (ℤ × V)} {N : ℕ} (hB : ∀ z ∈ B, 0 ≤ z.1 ∧ z.1 ≤ (N : ℤ))
    {k : ℕ} {z : ℤ × V} (hz : z ∈ signedSum B k k) :
    -(k : ℤ) * N ≤ z.1 ∧ z.1 ≤ (k : ℤ) * N := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_signedSum.mp hz
  obtain ⟨hx₀, hx₁⟩ := nsmul_fst_bounds hB k hx
  obtain ⟨hy₀, hy₁⟩ := nsmul_fst_bounds hB k hy
  change _ ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ _
  constructor <;> nlinarith

set_option maxHeartbeats 700000 in
private theorem cyclic_map {V : Type} [AddCommGroup V]
    (N : ℕ) (hN : 0 < N) (H : Finset ℕ) (hH : H ⊆ initialSegment N)
    (hHne : H.Nonempty) (g : ℕ → V) (h4 : IsGraph (signedSum (graph H g) 4 4)) :
    ∃ f : ZMod (100 * N) → V,
      (∀ x ∈ signedSum (graph H g) 2 2, f (x.1 : ZMod (100 * N)) = x.2) ∧
      (∀ x y, x ∈ signedSum (cyclicBase N H) 2 2 → y ∈ signedSum (cyclicBase N H) 2 2 →
        x + y ∈ signedSum (cyclicBase N H) 2 2 → f (x+y) = f x + f y) ∧
      ∀ a ∈ H, ∀ b ∈ H,
        f ((a : ZMod (100 * N)) - (b : ZMod (100 * N))) = g a - g b := by
  classical
  let B := graph H g
  let π : ℤ × V →+ ZMod (100 * N) :=
    (Int.castAddHom _).comp (AddMonoidHom.fst _ _)
  have hπ (z : ℤ × V) : π z = (z.1 : ZMod (100 * N)) := rfl
  have hbnd : ∀ z ∈ B, 0 ≤ z.1 ∧ z.1 ≤ (N : ℤ) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_graph.mp hz
    change 0 ≤ (a : ℤ) ∧ (a : ℤ) ≤ (N : ℤ)
    exact ⟨by positivity, by exact_mod_cast (mem_Icc.mp (hH ha)).2⟩
  -- Two first coordinates of four-fold differences differ by at most 8N.
  have hinj : Set.InjOn π (signedSum B 4 4 : Set (ℤ × V)) := by
    intro x hx y hy e
    apply h4 hx hy
    have hd : ((100 * N : ℕ) : ℤ) ∣ x.1 - y.1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, ← hπ, ← hπ, e, sub_self]
    have hx' := signed_fst_bounds hbnd hx
    have hy' := signed_fst_bounds hbnd hy
    have hlt : (x.1 - y.1).natAbs < ((100 * N : ℕ) : ℤ).natAbs := by
      rw [Int.natAbs_natCast, ← Int.ofNat_lt, ← Int.abs_eq_natAbs, abs_lt]
      push_cast at *
      constructor <;> omega
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)
  obtain ⟨a, ha⟩ := hHne
  have haB : ((a : ℤ), g a) ∈ B := mem_graph.mpr ⟨a, ha, rfl⟩
  have h24 : signedSum B 2 2 ⊆ signedSum B 4 4 := fun _ hx =>
    signed_pad (signed_pad hx haB) haB
  have hbase : B.image π = cyclicBase N H := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      obtain ⟨a, ha, rfl⟩ := mem_graph.mp hw
      exact mem_image.mpr ⟨a, ha, by simp [hπ]⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨(↑a, g a), mem_graph.mpr ⟨a, ha, rfl⟩, by simp [hπ]⟩
  have himage : (signedSum B 2 2).image π = signedSum (cyclicBase N H) 2 2 := by
    rw [image_signed, hbase]
  let f : ZMod (100 * N) → V := fun z =>
    if h : ∃ x ∈ signedSum B 2 2, π x = z then h.choose.2 else 0
  have hf (x : ℤ × V) (hx : x ∈ signedSum B 2 2) : f (π x) = x.2 := by
    have he : ∃ y ∈ signedSum B 2 2, π y = π x := ⟨x, hx, rfl⟩
    dsimp [f]
    rw [dite_eq_left he]
    exact congrArg Prod.snd (hinj (h24 he.choose_spec.1) (h24 hx) he.choose_spec.2)
  refine ⟨f, hf, ?_, ?_⟩
  · intro x y hx hy hxy
    rw [← himage] at hx hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc, he⟩ := mem_image.mp hxy
    rw [← he, hf c hc, hf a ha, hf b hb]
    have hab : a + b ∈ signedSum B 4 4 :=
      signed_add (B := B) (k := 2) (l := 2) (i := 2) (j := 2) ha hb
    have h : c = a + b := hinj (h24 hc) hab (he.trans (map_add π a b).symm)
    exact congrArg Prod.snd h
  · intro a ha b hb
    have ha' : ((a : ℤ), g a) ∈ B := mem_graph.mpr ⟨a, ha, rfl⟩
    have hb' : ((b : ℤ), g b) ∈ B := mem_graph.mpr ⟨b, hb, rfl⟩
    have hd : ((a : ℤ), g a) - ((b : ℤ), g b) ∈ signedSum B 1 1 :=
      mem_signedSum.mpr ⟨_, by simpa, _, by simpa, rfl⟩
    simpa [map_sub, hπ] using hf _ (signed_pad hd haB)

private def dot {d p : ℕ} (r : Fin d → ZMod p) : (ℤ × (Fin d → ℤ)) →+ ZMod p where
  toFun x := ∑ i, r i * (x.2 i : ZMod p)
  map_zero' := by simp
  map_add' x y := by
    simp [Prod.snd_add, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

private def evalAt {d p : ℕ} (x : ℤ × (Fin d → ℤ)) : (Fin d → ZMod p) →+ ZMod p where
  toFun r := dot r x
  map_zero' := by simp [dot]
  map_add' r s := by simp [dot, add_mul, Finset.sum_add_distrib]

private theorem eval_surjective {d p : ℕ} [Fact p.Prime] {x : ℤ × (Fin d → ℤ)}
    {i : Fin d} (hi : (x.2 i : ZMod p) ≠ 0) : Function.Surjective (evalAt (p := p) x) := by
  intro a
  refine ⟨Function.update (fun _ : Fin d => (0 : ZMod p)) i (a / (x.2 i : ZMod p)), ?_⟩
  change (∑ j, Function.update (fun _ : Fin d => (0 : ZMod p)) i (a / (x.2 i : ZMod p)) j * (x.2 j : ZMod p)) = a
  rw [Finset.sum_eq_single i]
  · simp [div_mul_cancel₀ _ hi]
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

private theorem preimage_count {E F : Type} [AddGroup E] [AddGroup F]
    [Fintype E] [Fintype F] [DecidableEq F] (φ : E →+ F) (hφ : Function.Surjective φ) (S : Finset F) :
    (univ.filter fun r => φ r ∈ S).card * Fintype.card F ≤ Fintype.card E * S.card := by
  classical
  let lift : F → E := fun z => (hφ z).choose
  have hlift (z : F) : φ (lift z) = z := (hφ z).choose_spec
  rw [← card_univ, ← card_univ, ← card_product, ← card_product]
  let f : E × F → E × F := fun q => (q.1 + lift (-φ q.1 + q.2), φ q.1)
  -- Translating a fiber supplies a bijection with the fiber over the prescribed output.
  have hf (q : E × F) : φ (f q).1 = q.2 := by
    change φ (q.1 + lift (-φ q.1 + q.2)) = q.2
    rw [map_add, hlift, ← add_assoc, add_neg_cancel, zero_add]
  refine card_le_card_of_injOn f ?_ ?_
  · intro q hq
    have hq' := (mem_filter.mp (mem_product.mp hq).1).2
    exact mem_product.mpr ⟨mem_univ _, hq'⟩
  · intro x _ y _ h
    have h₁ := congrArg Prod.fst h
    have h₂ : φ x.1 = φ y.1 := congrArg Prod.snd h
    have he : x.2 = y.2 := by rw [← hf x, ← hf y, h₁]
    exact Prod.ext (add_right_cancel (by
      change x.1 + lift (-φ x.1 + x.2) = y.1 + lift (-φ y.1 + y.2) at h₁
      rwa [← h₂, ← he] at h₁)) he

private def shortResidues (p : ℕ) : Finset (ZMod p) :=
  let k : ℤ := 8 * (p / 128 : ℕ)
  (Icc (-k) k).image fun z : ℤ => (z : ZMod p)

private theorem short_card {p : ℕ} (hp : 128 ≤ p) :
    2 * (shortResidues p).card ≤ p := by
  have hc : (shortResidues p).card ≤ (Icc (-(8 * (p / 128 : ℕ) : ℤ))
      (8 * (p / 128 : ℕ) : ℤ)).card := card_image_le
  rw [Int.card_Icc] at hc
  omega

private theorem choose_form {d p : ℕ} [Fact p.Prime] (hp : 128 ≤ p)
    (D : Finset (ℤ × (Fin d → ℤ)))
    (hD : ∀ x ∈ D, ∃ i, (x.2 i : ZMod p) ≠ 0) :
    ∃ r : Fin d → ZMod p, 2 * (D.filter fun x => dot r x ∈ shortResidues p).card ≤ D.card := by
  classical
  let T : Finset (Fin d → ZMod p) := univ
  let S := shortResidues p
  let b (r : Fin d → ZMod p) (x : ℤ × (Fin d → ℤ)) : ℕ := if dot r x ∈ S then 1 else 0
  have hrow (r : Fin d → ZMod p) :
      ∑ x ∈ D, b r x = (D.filter fun x => dot r x ∈ S).card := by
    rw [card_eq_sum_ones, sum_filter]
  have hcol (x : ℤ × (Fin d → ℤ)) :
      ∑ r ∈ T, b r x = (T.filter fun r => evalAt x r ∈ S).card := by
    rw [card_eq_sum_ones, sum_filter]
    rfl
  have hT : 0 < T.card := card_pos.mpr ⟨0, mem_univ _⟩
  have hbound : ∀ x ∈ D, 2 * (∑ r ∈ T, b r x) ≤ T.card := by
    intro x hx
    obtain ⟨i, hi⟩ := hD x hx
    have h := preimage_count (evalAt x) (eval_surjective hi) S
    rw [ZMod.card, ← card_univ] at h
    change (T.filter fun r => evalAt x r ∈ S).card * p ≤ T.card * S.card at h
    rw [hcol]
    apply Nat.le_of_mul_le_mul_right (c := p) _ (by omega)
    calc
      (2 * (T.filter fun r => evalAt x r ∈ S).card) * p ≤ 2 * (T.card * S.card) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 h
      _ ≤ T.card * p := by
        rw [← Nat.mul_left_comm T.card 2]
        exact Nat.mul_le_mul_left T.card (short_card hp)
  have havg : ∑ r ∈ T, (2 * ∑ x ∈ D, b r x) ≤ T.card * D.card := by
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    calc
      _ ≤ ∑ _x ∈ D, T.card := sum_le_sum hbound
      _ = T.card * D.card := by simp [Nat.mul_comm]
  by_contra! hn
  have hlt : ∑ _r ∈ T, D.card < ∑ r ∈ T, (2 * ∑ x ∈ D, b r x) :=
    Finset.sum_lt_sum_of_nonempty (card_pos.mp hT) (fun r _ => by rw [hrow]; exact hn r)
  exact (not_lt_of_ge havg) (by simpa [Nat.mul_comm] using hlt)

/-- The bins have at most 128 labels. In one bin the representatives differ from
a common integer by at most p/128, so an eight-fold difference lands in the
short residue interval. -/
private theorem choose_box {G : Type} [AddCommGroup G] {p : ℕ} [NeZero p]
    (φ : G →+ ZMod p) (B : Finset G) :
    ∃ B' ⊆ B, B.card ≤ 128 * B'.card ∧
      ∀ x ∈ signedSum B' 8 8, φ x ∈ shortResidues p := by
  classical
  let w := p / 128 + 1
  let bin (x : G) := (φ x).val / w
  have hw : 0 < w := by dsimp [w]; omega
  have hbin (x : G) : bin x ∈ range 128 := by
    rw [mem_range, show bin x = (φ x).val / w from rfl, Nat.div_lt_iff_lt_mul hw]
    have := (φ x).val_lt
    dsimp [w]
    omega
  by_cases hB : B.Nonempty
  · obtain ⟨c, _, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := B) (t := range 128) (f := bin) (fun x _ => hbin x)
      (n := (B.card - 1) / 128) (by rw [card_range]; have := hB.card_pos; omega)
    let B' := B.filter fun x => bin x = c
    refine ⟨B', filter_subset _ _, by change (B.card - 1) / 128 < B'.card at hc; omega, ?_⟩
    have hcenter (k : ℕ) {x : G} (hx : x ∈ k • B') :
        ∃ u : ℕ, u ≤ k * (p / 128) ∧ φ x = (k * (c * w) + u : ℕ) := by
      induction k generalizing x with
      | zero =>
        simp only [zero_nsmul, mem_zero] at hx
        subst x
        exact ⟨0, by simp, by simp⟩
      | succ k ih =>
        rw [succ_nsmul] at hx
        obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
        obtain ⟨u, hum, hu⟩ := ih hy
        have hzbin : (φ z).val / w = c := (mem_filter.mp hz).2
        have hzval : (φ z).val = c * w + (φ z).val % w := by
          have he := Nat.mod_add_div (φ z).val w
          rw [hzbin, Nat.mul_comm w c, Nat.add_comm] at he
          exact he.symm
        have hzm := Nat.mod_lt (φ z).val hw
        refine ⟨u + (φ z).val % w, ?_, ?_⟩
        · change (φ z).val % w < p / 128 + 1 at hzm
          rw [Nat.succ_mul]
          omega
        · have hzc : φ z = ((c * w + (φ z).val % w : ℕ) : ZMod p) := by
            rw [← hzval, ZMod.natCast_zmod_val]
          rw [map_add]
          calc
            φ y + φ z = _ := congrArg₂ (· + ·) hu hzc
            _ = _ := by push_cast; ring
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_signedSum.mp hx
    obtain ⟨u, hub, hu⟩ := hcenter 8 hy
    obtain ⟨v, hvb, hv⟩ := hcenter 8 hz
    apply mem_image.mpr
    refine ⟨(u : ℤ) - v, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, map_sub, hu, hv]
      push_cast
      abel
  · rw [not_nonempty_iff_eq_empty] at hB
    subst B
    refine ⟨∅, subset_rfl, by simp, ?_⟩
    intro x hx
    obtain ⟨y, hy, _, _, _⟩ := mem_signedSum.mp hx
    norm_num [show (8 : ℕ) = 7 + 1 by decide, add_nsmul] at hy

/-- Select one form and one bin at each step. The candidate differences that
survive a step number at most half of those from the preceding step. -/
private theorem avoid_vertical {d p : ℕ} [Fact p.Prime] (hp : 128 ≤ p) (m : ℕ)
    (B D : Finset (ℤ × (Fin d → ℤ)))
    (hD : ∀ x ∈ D, ∃ i, (x.2 i : ZMod p) ≠ 0) (hm : D.card < 2 ^ m) :
    ∃ B' ⊆ B, B.card ≤ 128 ^ m * B'.card ∧ Disjoint D (signedSum B' 8 8) := by
  classical
  induction m generalizing B D with
  | zero =>
    have h : D = ∅ := card_eq_zero.mp (by simpa using hm)
    subst D
    exact ⟨B, subset_rfl, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := choose_form hp D hD
    obtain ⟨B₁, hB₁, hcard, hbox⟩ := choose_box (dot r) B
    let D₁ := D.filter fun x => dot r x ∈ shortResidues p
    have hD₁ : D₁.card < 2 ^ m := by
      change 2 * D₁.card ≤ D.card at hr
      rw [pow_succ] at hm
      omega
    obtain ⟨B', hB', hc, hdisj⟩ := ih B₁ D₁ (fun x hx => hD x (mem_filter.mp hx).1) hD₁
    refine ⟨B', hB'.trans hB₁, ?_, ?_⟩
    · calc
        B.card ≤ 128 * B₁.card := hcard
        _ ≤ 128 * (128 ^ m * B'.card) := Nat.mul_le_mul_left _ hc
        _ = 128 ^ (m + 1) * B'.card := by rw [pow_succ]; ac_rfl
    · apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact Finset.disjoint_left.mp hdisj
        (mem_filter.mpr ⟨hx, hbox x (signed_mono hB' 8 8 hx')⟩) hx'

private def scale {d : ℕ} (ε : Fin d → ℝ) : (ℤ × (Fin d → ℤ)) →+ ℤ × (Fin d → ℝ) where
  toFun x := (x.1, fun i => ε i * (x.2 i : ℝ))
  map_zero' := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp [Pi.add_apply, Int.cast_add, mul_add]

private theorem scale_injective {d : ℕ} {ε : Fin d → ℝ} (hε : ∀ i, 0 < ε i) :
    Function.Injective (scale ε) := by
  intro x y h
  have hfst : x.1 = y.1 := congrArg (Prod.fst : ℤ × (Fin d → ℝ) → ℤ) h
  refine Prod.ext hfst (funext fun i => ?_)
  have hh : ε i * (x.2 i : ℝ) = ε i * (y.2 i : ℝ) :=
    congrArg (fun z : ℤ × (Fin d → ℝ) => z.2 i) h
  exact_mod_cast mul_left_cancel₀ (hε i).ne' hh

private theorem image_graph_scale {d : ℕ} (ε : Fin d → ℝ) (H : Finset ℕ)
    (g : ℕ → Fin d → ℤ) :
    (graph H g).image (scale ε) = graph H (roundedValue ε g) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨h, hh, rfl⟩ := mem_graph.mp hw
    exact mem_graph.mpr ⟨h, hh, rfl⟩
  · intro hz
    obtain ⟨h, hh, rfl⟩ := mem_graph.mp hz
    exact mem_image.mpr ⟨_, mem_graph.mpr ⟨h, hh, rfl⟩, rfl⟩

private theorem exists_dyadic (n : ℕ) : ∃ m : ℕ, n < 2 ^ m ∧ 2 ^ m ≤ 2 * max 1 n := by
  have he : ∃ m : ℕ, n < 2 ^ m := ⟨n, n.lt_two_pow_self⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  generalize hm : Nat.find he = m
  cases m with
  | zero => have := le_max_left 1 n; simp only [pow_zero]; omega
  | succ m =>
    have h : m < Nat.find he := by omega
    have hh : 2 ^ m ≤ n := le_of_not_gt (Nat.find_min he h)
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (hh.trans (le_max_right _ _))

private theorem fewer_vertical {d : ℕ} (B : Finset (ℤ × (Fin d → ℤ))) (m : ℕ)
    (hm : ((vertical (signedSum B 8 8)).erase 0).card < 2 ^ m) :
    ∃ B' ⊆ B, B.card ≤ 128 ^ m * B'.card ∧ IsGraph (signedSum B' 4 4) := by
  classical
  let D := (vertical (signedSum B 8 8)).erase 0
  let L := D.sup fun x => (univ : Finset (Fin d)).sup fun i => (x.2 i).natAbs
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (128 + L)
  have : Fact p.Prime := ⟨hprime⟩
  have hD : ∀ x ∈ D, ∃ i, (x.2 i : ZMod p) ≠ 0 := by
    intro x hx
    have hx₀ : x.1 = 0 := (mem_filter.mp (mem_erase.mp hx).2).2
    have hxne : x ≠ 0 := (mem_erase.mp hx).1
    have hyne : x.2 ≠ 0 := fun hy => hxne (Prod.ext hx₀ hy)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hyne
    have hle : (x.2 i).natAbs ≤ L :=
      (Finset.le_sup (f := fun i => (x.2 i).natAbs) (mem_univ i)).trans
        (Finset.le_sup (f := fun x => (univ : Finset (Fin d)).sup fun i => (x.2 i).natAbs) hx)
    refine ⟨i, fun h => ?_⟩
    have hd : p ∣ (x.2 i).natAbs := Int.natCast_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have hpos : 0 < (x.2 i).natAbs := Int.natAbs_pos.mpr hi
    have := Nat.le_of_dvd hpos hd
    omega
  obtain ⟨B', hsub, hsize, hd⟩ := avoid_vertical (by omega : 128 ≤ p) m B D hD hm
  refine ⟨B', hsub, hsize, ?_⟩
  intro x hx y hy hxy
  have hd' : x - y ∈ signedSum B' 8 8 := by
    rw [sub_eq_add_neg]
    exact signed_add (B := B') (k := 4) (l := 4) (i := 4) (j := 4) hx (signed_neg hy)
  by_contra hn
  have hd₀ : x - y ∈ D :=
    mem_erase.mpr ⟨sub_ne_zero.mpr hn,
      mem_filter.mpr ⟨signed_mono hsub 8 8 hd', sub_eq_zero.mpr hxy⟩⟩
  exact Finset.disjoint_left.mp hd hd₀ hd'

set_option maxHeartbeats 500000 in
theorem extract : extractionStatement := by
  classical
  intro C A hA N d hN H ε g hH hε hlarge hfew
  let B := graph H g
  let D := (vertical (signedSum B 8 8)).erase 0
  let Q := InvSizeSpec.Q A C
  let φ := scale ε
  have hQpos : 0 < Q := Real.exp_pos _
  have hQ : 2 ≤ Q := by
    calc
      (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Q := Real.exp_le_exp.mpr (one_le_pow₀ (by linarith) (n := C))
  have hcount : (B.card : ℝ) = H.card := by rw [graph_card]
  have hg : (N : ℝ) ≤ Q * B.card := by
    rw [hcount, mul_comm]
    exact (div_le_iff₀ hQpos).mp hlarge
  have hBc : (0 : ℝ) < B.card :=
    pos_of_mul_pos_right ((by exact_mod_cast hN : (0 : ℝ) < N).trans_le hg) hQpos.le
  have hφcard : (signedSum (graph H (roundedValue ε g)) 9 8).card =
      (signedSum B 9 8).card := by
    rw [← image_graph_scale, ← image_signed, card_image_of_injective _ (scale_injective hε)]
  rw [hφcard] at hfew
  have hdc : (D.card : ℝ) ≤ Q ^ 2 := by
    have hDle : D.card ≤ (vertical (signedSum B 8 8)).card := card_le_card (erase_subset _ _)
    have hc := (Nat.mul_le_mul_right B.card hDle).trans (vertical_count B (graph_isGraph H g))
    have hc' : (D.card : ℝ) * B.card ≤ (signedSum B 9 8).card := by exact_mod_cast hc
    apply le_of_mul_le_mul_right _ hBc
    calc
      (D.card : ℝ) * B.card ≤ Q * N := hc'.trans hfew
      _ ≤ Q * (Q * B.card) := mul_le_mul_of_nonneg_left hg hQpos.le
      _ = Q ^ 2 * B.card := by ring
  -- Choose the least m with 2^m > |D|, so the total loss from the bins is 128^m.
  obtain ⟨m, hm, hm'⟩ := exists_dyadic D.card
  have hpow : (128 : ℝ) ^ m ≤ Q ^ 21 := by
    have h2m : (2 : ℝ) ^ m ≤ 2 * max 1 (D.card : ℝ) := by exact_mod_cast hm'
    have hh : (2 : ℝ) ^ m ≤ Q ^ 3 := calc
      _ ≤ 2 * max 1 (D.card : ℝ) := h2m
      _ ≤ 2 * Q ^ 2 := by gcongr; exact max_le (by nlinarith) hdc
      _ ≤ Q ^ 3 := by
        rw [show Q ^ 3 = Q * Q ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hQ (by positivity)
    calc
      (128 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 7 := by
        rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (Q ^ 3) ^ 7 := pow_le_pow_left₀ (by positivity) hh _
      _ = Q ^ 21 := by rw [← pow_mul]
  obtain ⟨B', hbsub, hbcard, hbgraph⟩ := fewer_vertical B m hm
  let H' := H.filter fun (h : ℕ) => ((h : ℤ), g h) ∈ B'
  have hH'sub : H' ⊆ H := filter_subset _ _
  have heq : graph H' g = B' := by
    ext z
    constructor
    · intro hz
      obtain ⟨h, hh, rfl⟩ := mem_graph.mp hz
      exact (mem_filter.mp hh).2
    · intro hz
      obtain ⟨h, hh, rfl⟩ := mem_graph.mp (hbsub hz)
      exact mem_graph.mpr ⟨h, mem_filter.mpr ⟨hh, hz⟩, rfl⟩
  have hb' : B'.card = H'.card := heq ▸ (graph_card H' g)
  have hbcard' : (H.card : ℝ) ≤ (128 : ℝ) ^ m * H'.card := by
    rw [← hb', ← hcount]
    exact_mod_cast hbcard
  have hupper : Q ^ 22 ≤ InvSizeSpec.Q A (C + 5) := by
    change Real.exp (A ^ C) ^ 22 ≤ Real.exp (A ^ (C + 5))
    rw [← Real.exp_nat_mul, Real.exp_le_exp, pow_add]
    have hApow : (22 : ℝ) ≤ A ^ 5 :=
      (by norm_num : (22 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_left₀ (by norm_num) hA _)
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm (22 : ℝ)]
    gcongr
  have hlarge' : (N : ℝ) / InvSizeSpec.Q A (C + 5) ≤ (H'.card : ℝ) := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    calc
      (N : ℝ) ≤ Q * B.card := hg
      _ ≤ Q * ((128 : ℝ) ^ m * H'.card) := by rw [hcount]; gcongr
      _ ≤ Q * (Q ^ 21 * H'.card) := by gcongr
      _ = (H'.card : ℝ) * Q ^ 22 := by rw [pow_succ]; ring
      _ ≤ (H'.card : ℝ) * InvSizeSpec.Q A (C + 5) := by gcongr
  have hH'ne : H'.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((div_pos (by exact_mod_cast hN : (0 : ℝ) < N)
      (Real.exp_pos _)).trans_le hlarge'))
  have hgraph : IsGraph (signedSum (graph H' (roundedValue ε g)) 4 4) := by
    rw [← image_graph_scale, ← image_signed, heq]
    intro x hx y hy he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact congrArg φ (hbgraph ha hb he)
  exact ⟨H', hH'sub, hlarge', hgraph,
    cyclic_map N hN H' (hH'sub.trans hH) hH'ne (roundedValue ε g) hgraph⟩

end

end LocalUniformity.InvAdditiveGraph
