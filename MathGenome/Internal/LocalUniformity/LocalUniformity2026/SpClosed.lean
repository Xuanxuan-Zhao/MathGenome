import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpClosed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Coef
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Permutation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LocalUniformity.SpClosed

open SpClosedSpec SpRecordsSpec Filter
open scoped BigOperators Topology

universe u v w z

noncomputable section

variable {V : Type w} {E : Type z} (I : Incidence V E)

private theorem joins_append {a b c : V} {l r : List E}
    (hl : Joins I a l b) (hr : Joins I b r c) :
    Joins I a (l ++ r) c := by
  induction l generalizing a with
  | nil => exact (show a = b from hl).symm ▸ hr
  | cons e l ih => exact ⟨hl.1, ih hl.2⟩

private theorem joins_reverse {a b : V} {l : List E} (h : Joins I a l b) :
    Joins I b (l.reverse.map I.reverse) a := by
  induction l generalizing a with
  | nil => exact (show a = b from h).symm
  | cons e l ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    exact joins_append I (ih h.2) ⟨I.reverse_src e, (I.reverse_dst e).trans h.1⟩

private theorem joins_unique {a b c : V} {l : List E}
    (h : Joins I a l b) (h' : Joins I a l c) : b = c := by
  induction l generalizing a with
  | nil => exact (show a = b from h).symm.trans h'
  | cons e l ih => exact ih h.2 h'.2

private def Step (a : V) := {e : E // I.src e = a}

private instance [Finite E] (a : V) : Finite (Step I a) := Subtype.finite

private theorem card_step [Fintype V] [Fintype E] (a : V) :
    Nat.card (Step I a) = outDegree I a := by
  classical
  rw [outDegree, edgeCount]
  have hh : ∀ e, e ∈ recordsBetween I {a} Finset.univ ↔ I.src e = a := by
    intro e
    simp [recordsBetween]
  let equiv : Step I a ≃ ↥(recordsBetween I {a} Finset.univ) :=
    Equiv.subtypeEquivRight (fun e => (hh e).symm)
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]

private def Started (m : ℕ) (a : V) := Σ b : V, Walk I m a b

private instance [Finite V] [Finite E] (m : ℕ) (a : V) : Finite (Started I m a) := by
  unfold Started
  infer_instance

private def consWalk {m : ℕ} {a b : V} (e : Step I a)
    (l : Walk I m (I.dst e.val) b) : Walk I (m + 1) a b :=
  ⟨⟨e.val :: l.val.val, by simp [l.val.property]⟩, ⟨e.property, l.property⟩⟩

private def startedSucc (m : ℕ) (a : V) :
    Started I (m + 1) a ≃ Σ e : Step I a, Started I m (I.dst e.val) where
  toFun x := by
    rcases x with ⟨b, ⟨⟨l, hl⟩, hj⟩⟩
    cases l with
    | nil => simp at hl
    | cons e l => exact ⟨⟨e, hj.1⟩, b, ⟨⟨l, by simpa using hl⟩, hj.2⟩⟩
  invFun x := ⟨x.2.1, consWalk I x.1 x.2.2⟩
  left_inv := by
    rintro ⟨b, ⟨⟨l, hl⟩, hj⟩⟩
    cases l with
    | nil => simp at hl
    | cons e l => rfl
  right_inv := by rintro ⟨⟨e, he⟩, b, l⟩; rfl

private theorem card_sigma_fin {A : Type*} {B : A → Type*}
    [Finite A] [∀ a, Finite (B a)] [Fintype A] :
    Nat.card (Sigma B) = ∑ a, Nat.card (B a) := by
  classical
  let (a : A) : Fintype (B a) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

private theorem card_started_ge [Fintype V] [Fintype E] {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ b, D ≤ (outDegree I b : ℝ)) (m : ℕ) (a : V) :
    D ^ m ≤ (Nat.card (Started I m a) : ℝ) := by
  classical
  induction m generalizing a with
  | zero =>
    have : Nonempty (Started I 0 a) := ⟨⟨a, ⟨⟨[], rfl⟩, rfl⟩⟩⟩
    simpa using (show 1 ≤ (Nat.card (Started I 0 a) : ℝ) by
      exact_mod_cast Nat.card_pos (α := Started I 0 a))
  | succ m ih =>
    let : Fintype (Step I a) := Fintype.ofFinite _
    rw [Nat.card_congr (startedSucc I m a), card_sigma_fin, Nat.cast_sum, pow_succ]
    calc
      D ^ m * D ≤ D ^ m * (Fintype.card (Step I a) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD _)
        simpa only [← Nat.card_eq_fintype_card, card_step] using hd a
      _ = ∑ _ : Step I a, D ^ m := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun e _ => ih (I.dst e.val)

private def concatenateReturn {m : ℕ} {a : V}
    (x : Σ b : V, Walk I m a b × Walk I m a b) : Walk I (m + m) a a :=
  ⟨⟨x.2.1.val.val ++ x.2.2.val.val.reverse.map I.reverse,
    by simp [x.2.1.val.property, x.2.2.val.property]⟩,
    joins_append I x.2.1.property (joins_reverse I x.2.2.property)⟩

private theorem concatenateReturn_injective {m : ℕ} {a : V} :
    Function.Injective (@concatenateReturn _ _ I m a) := by
  rintro ⟨b, l, r⟩ ⟨b', l', r'⟩ h
  have hh := congrArg (fun x : Walk I (m + m) a a => x.val.val) h
  change l.val.val ++ r.val.val.reverse.map I.reverse =
    l'.val.val ++ r'.val.val.reverse.map I.reverse at hh
  have ht : l.val.val = l'.val.val := by
    simpa [List.take_append, l.val.property, l'.val.property] using
      congrArg (List.take m) hh
  have hb := joins_unique I l.property (ht.symm ▸ l'.property)
  subst b'
  have hl : l = l' := Subtype.ext (Subtype.ext ht)
  subst l'
  have hr := List.append_cancel_left hh
  have hr' : r.val.val = r'.val.val := by
    simpa [List.map_map, Function.comp_def, I.reverse_involutive, ← List.map_reverse] using
      congrArg (fun xs => (xs.map I.reverse).reverse) hr
  rw [show r = r' from Subtype.ext (Subtype.ext hr')]

theorem lowerCount : lowerCountStatement.{w,z} := by
  classical
  intro V E _ _ I D j a hD he hd
  obtain ⟨m, rfl⟩ := he
  have hn : 0 < (Fintype.card V : ℝ) := by
    let : Nonempty V := ⟨a⟩
    exact_mod_cast Fintype.card_pos (α := V)
  have hcard := Nat.card_le_card_of_injective _ (concatenateReturn_injective I (m := m) (a := a))
  rw [card_sigma_fin] at hcard
  simp only [Nat.card_prod] at hcard
  have hcard' : (∑ b : V, (Nat.card (Walk I m a b) : ℝ) ^ 2) ≤
      (Nat.card (Walk I (m + m) a a) : ℝ) := by
    exact_mod_cast (show (∑ b : V, Nat.card (Walk I m a b) ^ 2) ≤ _ by
      simpa only [pow_two] using hcard)
  have hs := card_started_ge I hD hd m a
  change D ^ m ≤ (Nat.card (Σ b : V, Walk I m a b) : ℝ) at hs
  rw [card_sigma_fin, Nat.cast_sum] at hs
  apply (div_le_iff₀ hn).2
  rw [pow_add, ← pow_two, mul_comm _ (Fintype.card V : ℝ)]
  calc
    (D ^ m) ^ 2 ≤ (∑ b : V, (Nat.card (Walk I m a b) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hD _) hs _
    _ ≤ (Fintype.card V : ℝ) * ∑ b : V, (Nat.card (Walk I m a b) : ℝ) ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun b : V => (Nat.card (Walk I m a b) : ℝ)))
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard' hn.le


private def Follows (a : V) : List ℕ → List ℕ → List E → Prop
  | [], [], [] => True
  | p :: ps, q :: qs, e :: es =>
    (I.src e = a ∧ I.p e = p ∧ I.q e = q) ∧ Follows (I.dst e) ps qs es
  | _, _, _ => False

private def Labelled (a : V) (ps qs : List ℕ) := {es : List E // Follows I a ps qs es}

private theorem follows_length {a : V} {ps qs : List ℕ} {es : List E}
    (h : Follows I a ps qs es) : es.length = ps.length := by
  induction ps generalizing a qs es with
  | nil => cases qs <;> cases es <;> simp_all [Follows]
  | cons p ps ih =>
    cases qs with
    | nil => cases es <;> exact False.elim h
    | cons q qs =>
      cases es with
      | nil => exact False.elim h
      | cons e es => simp only [List.length_cons, ih h.2]

private instance [Finite E] (a : V) (ps qs : List ℕ) :
    Finite (Labelled I a ps qs) :=
  @Finite.of_injective _ (List.Vector E ps.length) _
    (fun x => ⟨x.val, follows_length I x.property⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun v : List.Vector E ps.length => v.val) h))

private def Record (a : V) (p q : ℕ) :=
  {e : E // I.src e = a ∧ I.p e = p ∧ I.q e = q}

private instance [Finite E] (a : V) (p q : ℕ) : Finite (Record I a p q) :=
  Subtype.finite

private theorem card_record [Fintype E] (a : V) (p q : ℕ) :
    Nat.card (Record I a p q) = multiplicity I a p q := by
  classical
  let s : Finset E := Finset.univ.filter (fun e => I.src e = a ∧ I.p e = p ∧ I.q e = q)
  change Nat.card (Record I a p q) = s.card
  have h : Record I a p q ≃ ↥s :=
    Equiv.subtypeEquivRight (by intro e; simp [s])
  rw [Nat.card_congr h, Nat.card_eq_fintype_card, Fintype.card_coe]

private def labelledCons (a : V) (p q : ℕ) (ps qs : List ℕ) :
    Labelled I a (p :: ps) (q :: qs) ≃
      Σ e : Record I a p q, Labelled I (I.dst e.val) ps qs where
  toFun x := by
    rcases x with ⟨es, he⟩
    cases es with
    | nil => exact False.elim he
    | cons e es => exact ⟨⟨e, he.1⟩, ⟨es, he.2⟩⟩
  invFun x := ⟨x.1.val :: x.2.val, ⟨x.1.property, x.2.property⟩⟩
  left_inv := by
    rintro ⟨es, he⟩
    cases es with
    | nil => exact False.elim he
    | cons e es => rfl
  right_inv := by rintro ⟨⟨e, he⟩, ⟨es, hes⟩⟩; rfl

private theorem card_labelled [Fintype E] (J : ℕ)
    (hJ : ∀ a p q, multiplicity I a p q ≤ J)
    (a : V) (ps qs : List ℕ) :
    Nat.card (Labelled I a ps qs) ≤ J ^ ps.length := by
  classical
  induction ps generalizing a qs with
  | nil =>
    have hi : Function.Injective (fun _ : Labelled I a [] qs => ()) := by
      intro x y _
      apply Subtype.ext
      exact (List.length_eq_zero_iff.mp (follows_length I x.property)).trans
        (List.length_eq_zero_iff.mp (follows_length I y.property)).symm
    simpa using Nat.card_le_card_of_injective _ hi
  | cons p ps ih =>
    cases qs with
    | nil =>
      have : IsEmpty (Labelled I a (p :: ps) []) := ⟨by
        rintro ⟨es, he⟩
        cases es <;> exact he⟩
      simp
    | cons q qs =>
      let : Fintype (Record I a p q) := Fintype.ofFinite _
      rw [Nat.card_congr (labelledCons I a p q ps qs), card_sigma_fin]
      calc
        _ ≤ ∑ _ : Record I a p q, J ^ ps.length := Finset.sum_le_sum fun e _ => ih _ _
        _ = multiplicity I a p q * J ^ ps.length := by
          simp [← Nat.card_eq_fintype_card, card_record]
        _ ≤ J ^ (p :: ps : List ℕ).length := by
          rw [List.length_cons, pow_succ']
          exact Nat.mul_le_mul_right _ (hJ a p q)

private theorem follows_of_joins {a b : V} {es : List E} (h : Joins I a es b) :
    Follows I a (es.map I.p) (es.map I.q) es := by
  induction es generalizing a with
  | nil => trivial
  | cons e es ih => exact ⟨⟨h.1, rfl, rfl⟩, ih h.2⟩

private def PermWords (ps : List ℕ) : Finset (List ℕ) := ps.permutations.toFinset

private theorem card_permWords (ps : List ℕ) :
    (PermWords ps).card ≤ ps.length.factorial := by
  rw [← List.length_permutations]
  exact List.toFinset_card_le _

theorem equalCount : equalCountStatement.{w,z} := by
  classical
  intro V E _ I P J j a hP hlabels hJ
  let pWord (p : List.Vector (↥P) j) := p.val.map Subtype.val
  let Target := Σ p : List.Vector (↥P) j, Σ q : ↥(PermWords (pWord p)), Labelled I a (pWord p) q.val
  let : Finite Target := by unfold Target; infer_instance
  let encode : EqualProductWalk I j a → Target := fun x => by
    let es := x.val.val.val
    let ps : List.Vector (↥P) j :=
      ⟨es.map (fun e => ⟨I.p e, (hlabels e).1⟩), by simp [es, x.val.val.property]⟩
    have hps : pWord ps = es.map I.p := by
      change (es.map _).map _ = _
      rw [List.map_map]
      rfl
    have hPerm : List.Perm (es.map I.q) (es.map I.p) := by
      have hp : ∀ p ∈ es.map I.p, Nat.Prime p := by
        intro p hp
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
        exact hP _ (hlabels e).1
      have hq : ∀ q ∈ es.map I.q, Nat.Prime q := by
        intro q hq
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq
        exact hP _ (hlabels e).2
      exact (Nat.primeFactorsList_unique x.property hq).trans
        (Nat.primeFactorsList_unique rfl hp).symm
    exact ⟨ps, ⟨es.map I.q, by rw [hps]; exact List.mem_toFinset.mpr (List.mem_permutations.mpr hPerm)⟩,
      ⟨es, hps.symm ▸ follows_of_joins I x.val.property⟩⟩
  have hinj : Function.Injective encode := by
    intro x y h
    exact Subtype.ext (Subtype.ext (Subtype.ext
      (congrArg (fun v : Target => v.2.2.val) h)))
  have hc := Nat.card_le_card_of_injective encode hinj
  unfold Target at hc
  rw [card_sigma_fin] at hc
  apply hc.trans
  calc
    _ ≤ ∑ _ : List.Vector (↥P) j, j.factorial * J ^ j := by
      apply Finset.sum_le_sum
      intro ps _
      have hlen : (pWord ps).length = j := by simp [pWord, ps.property]
      rw [card_sigma_fin]
      calc
        _ ≤ ∑ _ : ↥(PermWords (pWord ps)), J ^ j :=
          Finset.sum_le_sum fun q _ => hlen ▸ card_labelled I J hJ a (pWord ps) q.val
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          apply Nat.mul_le_mul_right
          exact hlen ▸ card_permWords (pWord ps)
    _ = _ := by
      have hcv : Fintype.card (List.Vector (↥P) j) = P.card ^ j := by
        rw [Fintype.card_congr (Equiv.vectorEquivFin _ _), Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe]
      simp [hcv, mul_assoc]


private theorem eventually_band_logs (K : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ T : ℝ,
      Real.log n ^ 4 ≤ T → T ≤ (Real.log n) ^ K →
      1 ≤ Real.log T ∧ 2 * Real.log T ≤ Real.log n := by
  have hS := Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)
  have hExp : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have hK : 0 < |K| + 1 := by positivity
  have ho := Real.tendsto_log_atTop.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < 1 / (2 * (|K| + 1)) by positivity))
  filter_upwards [hS, ho] with n hn ho T hlow hhigh
  have hlog : 1 ≤ Real.log n := hExp.trans hn
  have hpos : 0 < Real.log n := zero_lt_one.trans_le hlog
  have hT : Real.exp 1 ≤ T := hn.trans ((le_self_pow₀ hlog (by decide : (4 : ℕ) ≠ 0)).trans hlow)
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le hT
  have hlogT := Real.log_le_log (Real.exp_pos 1) hT
  rw [Real.log_exp] at hlogT
  have hu := Real.log_le_log hTpos hhigh
  rw [Real.log_rpow hpos] at hu
  change ‖Real.log (Real.log n)‖ ≤ _ * ‖Real.log n‖ at ho
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hlog),
    abs_of_pos hpos, one_div, ← div_eq_inv_mul] at ho
  have ho' := (le_div_iff₀ (show 0 < 2 * (|K| + 1) by positivity)).mp ho
  refine ⟨hlogT, ?_⟩
  calc
    2 * Real.log T ≤ 2 * (K * Real.log (Real.log n)) := by linarith
    _ ≤ 2 * (|K| + 1) * Real.log (Real.log n) := by
      have := mul_le_mul_of_nonneg_right (show K ≤ |K| + 1 by linarith [le_abs_self K])
        (Real.log_nonneg hlog)
      linarith
    _ ≤ _ := by simpa only [mul_comm (Real.log (Real.log n))] using ho'

private theorem walkLength_mul_log {C' n T : ℝ} {j : ℕ} (hT : 0 < Real.log T)
    (h : WalkLength C' n T j) :
    C' * Real.log n - 2 * Real.log T ≤ (j : ℝ) * Real.log T ∧
    (j : ℝ) * Real.log T ≤ C' * Real.log n + 2 * Real.log T := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h.2
  have hl := mul_le_mul_of_nonneg_right hlo hT.le
  have hh := mul_le_mul_of_nonneg_right hhi hT.le
  rw [sub_mul, div_mul_cancel₀ _ hT.ne'] at hl hh
  constructor <;> linarith

theorem negligible : negligibleStatement := by
  intro K c C C' C_V B hc hC' hV hB ε hε
  have hsmall : ∀ᶠ n : ℝ in atTop, C_V * n ^ (-(1 / 2 : ℝ)) < ε := by
    have ht := (tendsto_rpow_neg_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).const_mul C_V
    exact (show Tendsto _ atTop (𝓝 (C_V * 0)) from ht).eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [eventually_band_logs K, hB (1 / 4) (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop (((C' + 1) / c) ^ 2), hsmall]
    with n hlogs hb hconstant hsmall T δ ϖ J j hR hj
  obtain ⟨hn, hT, hlow, hhigh, hδ, hδB, hJB, hϖ, _⟩ := hR
  let S := Real.log n
  have hS : 0 < S := Real.log_pos hn
  obtain ⟨hlogT, hlogTS⟩ := hlogs T hlow hhigh
  have hlt : 0 < Real.log T := zero_lt_one.trans_le hlogT
  have hϖpos : 0 < ϖ := (mul_pos hc (div_pos (by linarith) hlt)).trans_le hϖ
  obtain ⟨hjl, hjh⟩ := walkLength_mul_log hlt hj
  have hBpos : 0 < B n := (inv_pos.mpr hδ).trans_le hδB
  have hsq : (B n) ^ 2 ≤ S ^ (1 / 2 : ℝ) := by
    calc
      (B n) ^ 2 ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hBpos.le hb _
      _ = _ := by rw [← Real.rpow_mul_natCast hS.le]; norm_num
  have hcoef : (C' + 1) / c ≤ S ^ (1 / 2 : ℝ) := by
    have hh : (S ^ (1 / 2 : ℝ)) ^ 2 = S := by
      rw [← Real.rpow_mul_natCast hS.le]
      norm_num
    nlinarith [Real.rpow_nonneg hS.le (1 / 2 : ℝ), show 0 ≤ (C' + 1) / c by positivity]
  have hbase : (J : ℝ) * j / (δ * ϖ) ≤ (T ^ (1 / 2 : ℝ))⁻¹ := by
    have hj' : (j : ℝ) ≤ (C' + 1) * S / Real.log T :=
      (le_div_iff₀ hlt).2 (by linarith)
    have h₁ : (J : ℝ) * j / (δ * ϖ) ≤ (B n)^2 * ((C' + 1) * S / Real.log T) /
        (c * (T / Real.log T)) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv ((J : ℝ) * j) δ]
      apply div_le_div₀ (by positivity) _ (by positivity) hϖ
      calc
        (J : ℝ) * j * δ⁻¹ ≤ (B n * ((C' + 1) * S / Real.log T)) * B n :=
          mul_le_mul (mul_le_mul hJB hj' (by positivity) hBpos.le)
            hδB (by positivity) (by positivity)
        _ = _ := by ring
    refine h₁.trans ?_
    have hTp : 0 < T := by linarith
    have hTs : S ^ 2 ≤ T ^ (1 / 2 : ℝ) := by
      calc
        S ^ 2 = (S ^ 4) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast S 4, ← Real.rpow_mul hS.le]
          norm_num [Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hlow (by norm_num)
    have hprod : (B n)^2 * ((C' + 1) / c) * S ≤ T ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ (S ^ (1 / 2 : ℝ)) * (S ^ (1 / 2 : ℝ)) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul hsq hcoef (by positivity) (by positivity)) hS.le
        _ = S ^ 2 := by rw [← Real.rpow_add hS]; norm_num [pow_two]
        _ ≤ _ := hTs
    have hcancel : (B n)^2 * ((C' + 1) * S / Real.log T) / (c * (T / Real.log T)) =
        ((B n)^2 * ((C' + 1) / c) * S) / T := by
      field_simp
    rw [hcancel]
    refine (div_le_div_of_nonneg_right hprod hTp.le).trans_eq ?_
    nth_rw 2 [← Real.rpow_one T]
    rw [← Real.rpow_sub hTp, ← Real.rpow_neg hTp.le]
    norm_num
  have hexp : ((T ^ (1 / 2 : ℝ))⁻¹) ^ j ≤ n ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg (by linarith : 0 ≤ T), ← Real.rpow_mul_natCast (by linarith : 0 ≤ T),
      Real.rpow_def_of_pos (by linarith : 0 < T), Real.rpow_def_of_pos (by linarith : 0 < n)]
    apply Real.exp_le_exp.mpr
    have hC'S : 4 * S ≤ C' * S := mul_le_mul_of_nonneg_right (by linarith) hS.le
    change C' * S - 2 * Real.log T ≤ (j : ℝ) * Real.log T at hjl
    linarith [show Real.log T * (-(1 / 2 : ℝ) * j) = -((j : ℝ) * Real.log T) / 2 by ring]
  let D := δ * ϖ ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast j.factorial_le_pow
  have hle : (ϖ ^ j * (j.factorial : ℝ) * (J : ℝ) ^ j) / D ^ j ≤
      ((J : ℝ) * j / (δ * ϖ)) ^ j := by
    apply (div_le_iff₀ (pow_pos hD _)).2
    calc
      _ ≤ ϖ ^ j * (j : ℝ) ^ j * (J : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity)) (by positivity)
      _ = _ := by rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; dsimp [D]; field_simp
  have hrat := hle.trans ((pow_le_pow_left₀ (by positivity) hbase j).trans hexp)
  have hn' : 0 < n := by linarith
  have hden : 0 < C_V * n := mul_pos hV hn'
  have hnum : n ^ (-(3 / 2 : ℝ)) * (C_V * n) < ε := by
    calc
      _ = C_V * (n ^ (-(3 / 2 : ℝ)) * n ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = C_V * n ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hn']; norm_num
      _ < _ := hsmall
  have hfinal := (lt_div_iff₀ hden).2 hnum
  have hh := (div_lt_iff₀ (pow_pos hD _)).1 (hrat.trans_lt hfinal)
  rw [← mul_div_assoc]
  simpa only [div_mul_eq_mul_div, mul_comm ε (D ^ j), D] using hh


private theorem labelProduct_bounds (f : E → ℕ) (T : ℝ)
    (hf : ∀ e, 0 < f e ∧ (f e : ℝ) ≤ 2 * T) (xs : List E) :
    0 < (xs.map f).prod ∧ ((xs.map f).prod : ℝ) ≤ (2 * T) ^ xs.length := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', Nat.cast_mul]
    exact ⟨Nat.mul_pos (hf e).1 ih.1,
      mul_le_mul (hf e).2 ih.2 (by positivity) ((Nat.cast_nonneg (f e)).trans (hf e).2)⟩

/-- The multiplier for one edge is the product of the preceding p-labels
and the following q-labels. -/
private def scaledEdges : List E → List (ℕ × E)
  | [] => []
  | e :: xs => (qProduct I xs, e) ::
      (scaledEdges xs).map (fun x => (I.p e * x.1, x.2))

private theorem scaledEdges_length (xs : List E) : (scaledEdges I xs).length = xs.length := by
  induction xs <;> simp [scaledEdges, *]

private theorem scaledEdges_bounds {T : ℝ} (hT : 1 ≤ 2 * T)
    (hp : ∀ e, 0 < I.p e ∧ (I.p e : ℝ) ≤ 2 * T)
    (hq : ∀ e, 0 < I.q e ∧ (I.q e : ℝ) ≤ 2 * T)
    (xs : List E) (x : ℕ × E) (hx : x ∈ scaledEdges I xs) :
    (x.1 : ℝ) ≤ (2 * T) ^ xs.length := by
  induction xs generalizing x with
  | nil => simp [scaledEdges] at hx
  | cons e xs ih =>
    simp only [scaledEdges, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · rw [List.length_cons, pow_succ]
      exact (labelProduct_bounds _ _ hq _).2.trans (le_mul_of_one_le_right (by positivity) hT)
    · simp only [Nat.cast_mul, List.length_cons, pow_succ']
      exact mul_le_mul (hp e).2 (ih y hy) (Nat.cast_nonneg _) (by linarith)

section Lift

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} [Fintype V] [Fintype E]
  {P : PositionBounds} {X : FilteredNilmanifold N k}
  {G : ComparisonGraph X d V E P} (A : Lift G)

private theorem adapted_dilate (f : ℝ → N.G) (s : ℝ) (hf : X.IsAdapted f) :
    X.IsAdapted (fun t => f (s * t)) := by
  simpa only [add_zero] using Word.affine N k X.toFilteredLieGroup s 0 f hf

private theorem sampled_dilate (f : ℝ → N.G) (s : ℕ) (hf : X.OnGrid 1 G.lattice f) :
    X.OnGrid 1 G.lattice (fun t => f ((s : ℝ) * t)) := by
  refine ⟨adapted_dilate f s hf.1, ?_⟩
  intro n
  simpa using hf.2 ((s : ℤ) * n)

private def errors (xs : List E) (t : ℝ) : N.G :=
  ((scaledEdges G.incidence xs).map (fun x => liftError A x.2 ((x.1 : ℝ) * t))).prod

private theorem composeWalk {a b : V} {xs : List E} (h : Joins G.incidence a xs b) :
    ∃ R : ℝ → N.G, X.OnGrid 1 G.lattice R ∧ ∀ t : ℝ,
      A.trajectory a ((qProduct G.incidence xs : ℝ) * t) =
        errors A xs t * A.trajectory b ((pProduct G.incidence xs : ℝ) * t) * R t := by
  have hgrp := Word.adaptedGroup N k X.toFilteredLieGroup
  induction xs generalizing a with
  | nil =>
    have hab : a = b := h
    subst b
    refine ⟨fun _ => 1, ⟨hgrp.1, fun _ => G.lattice.one_mem⟩, ?_⟩
    simp [qProduct, pProduct, errors, scaledEdges]
  | cons e xs ih =>
    obtain ⟨R, hR, heq⟩ := ih h.2
    let s₁ := G.incidence.p e
    let s₂ := qProduct G.incidence xs
    have h₁ := sampled_dilate (G := G) R s₁ hR
    have h₂ := sampled_dilate (G := G) (A.rightFactor e) s₂ (A.sampled e)
    refine ⟨fun t => R ((s₁ : ℝ) * t) * A.rightFactor e ((s₂ : ℝ) * t),
      ⟨hgrp.2.1 _ _ h₁.1 h₂.1, fun n => G.lattice.mul_mem (h₁.2 n) (h₂.2 n)⟩, ?_⟩
    intro t
    have he := A.comparison e ((s₂ : ℝ) * t)
    change A.trajectory (G.incidence.src e) ((G.incidence.q e : ℝ) * ((s₂ : ℝ) * t)) =
      liftError A e ((s₂ : ℝ) * t) *
      A.trajectory (G.incidence.dst e) ((s₁ : ℝ) * ((s₂ : ℝ) * t)) *
        A.rightFactor e ((s₂ : ℝ) * t) at he
    have hhead : G.incidence.src e = a := h.1
    rw [hhead, show (s₁ : ℝ) * ((s₂ : ℝ) * t) = (s₂ : ℝ) * ((s₁ : ℝ) * t) by ring,
      heq ((s₁ : ℝ) * t)] at he
    simpa only [errors, scaledEdges, qProduct, pProduct, List.map_cons, List.map_map,
      List.prod_cons, Nat.cast_mul, Function.comp_def, s₁, s₂, mul_assoc,
      mul_comm (G.incidence.p e : ℝ)] using he

private theorem errorProduct_bound (Cprod : ℕ) (A₀ : ℝ)
    (hProd : ∀ j : ℕ, ∀ hj : 0 < j, ∀ f : Fin j → ℝ → N.G,
      (∀ i, X.IsAdapted (f i)) →
      CoefSpec.height k G.basis (liftLength A) (fun t => (List.ofFn fun i => f i t).prod) ≤
        (2 * A₀ * j * (Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hj⟩⟩)
          (fun i => CoefSpec.height k G.basis (liftLength A) (f i)))) ^ Cprod)
    (hA₀ : 0 ≤ A₀) (xs : List E) (hxs : 0 < xs.length) (M : ℝ)
    (h : ∀ x ∈ scaledEdges G.incidence xs,
      X.IsAdapted (fun t => liftError A x.2 ((x.1 : ℝ) * t)) ∧
      CoefSpec.height k G.basis (liftLength A) (fun t => liftError A x.2 ((x.1 : ℝ) * t)) ≤ M) :
    X.IsAdapted (errors A xs) ∧
      CoefSpec.height k G.basis (liftLength A) (errors A xs) ≤
      (2 * A₀ * xs.length * M) ^ Cprod := by
  let l := scaledEdges G.incidence xs
  have hlen : l.length = xs.length := scaledEdges_length _ _
  have hl : 0 < l.length := hlen ▸ hxs
  let f (i : Fin l.length) (t : ℝ) := liftError A (l.get i).2 (((l.get i).1 : ℝ) * t)
  have he : errors A xs = fun t => (List.ofFn fun i => f i t).prod := by
    funext t
    simp only [errors, f, ← List.ofFn_getElem_eq_map, l]
    rfl
  have ha : ∀ i, X.IsAdapted (f i) :=
    fun i => (h _ (List.get_mem l i)).1
  have hgrp := Word.adaptedGroup N k X.toFilteredLieGroup
  have hlist (fs : List (ℝ → N.G)) (hh : ∀ g ∈ fs, X.IsAdapted g) :
      X.IsAdapted fs.prod := by
    induction fs with
    | nil => exact hgrp.1
    | cons g fs ih =>
      exact hgrp.2.1 _ _ (hh _ List.mem_cons_self)
        (ih (fun q hq => hh q (List.mem_cons_of_mem _ hq)))
  constructor
  · rw [he]
    have hp : (fun t => (List.ofFn fun i => f i t).prod) = (List.ofFn f).prod := by
      funext t
      rw [Pi.list_prod_apply, List.map_ofFn]
      rfl
    rw [hp]
    exact hlist _ (by simpa only [List.forall_mem_ofFn_iff] using ha)
  · rw [he, ← hlen]
    refine (hProd _ hl f ha).trans (pow_le_pow_left₀ ?_ ?_ _)
    · have hs : 0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hl⟩⟩)
          (fun i => CoefSpec.height k G.basis (liftLength A) (f i)) :=
        (show 0 ≤ CoefSpec.height k G.basis (liftLength A) (f ⟨0, hl⟩) by
          exact zero_le_one.trans (le_max_left _ _)).trans (Finset.le_sup' (fun i => CoefSpec.height k G.basis (liftLength A) (f i))
            (Finset.mem_univ (⟨0, hl⟩ : Fin l.length)))
      positivity
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sup'_le _ _ (fun i _ => (h _ (List.get_mem l i)).2)

end Lift


private theorem bandPrimes_iff {T : ℝ} {p : ℕ} :
    p ∈ bandPrimes T ↔ GridDSpec.PrimeInBand T p := by
  classical
  simp only [bandPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, and_iff_right_iff_imp]
  exact fun h => h.2.2

private theorem unequalWalk [Fintype E] (I : Incidence V E) {j : ℕ} {a : V}
    (h : Nat.card (EqualProductWalk I j a) < Nat.card (Walk I j a a)) :
    ∃ x : Walk I j a a, qProduct I x.val.val ≠ pProduct I x.val.val := by
  by_contra! hall
  let f : Walk I j a a → EqualProductWalk I j a := fun x => ⟨x, hall x⟩
  have hle := Nat.card_le_card_of_injective f (fun x y hxy =>
    congrArg (fun x : EqualProductWalk I j a => x.val) hxy)
  exact (not_le_of_gt h) hle

private theorem labelPower_le {M j : ℕ} {C' n T : ℝ} (hM : 2 * (C' + 1) ≤ (M : ℝ))
    (hn : 1 < n) (hT : 1 < T) (hlogT : 1 ≤ Real.log T)
    (hlogTS : 2 * Real.log T ≤ Real.log n) (hj : WalkLength C' n T j) :
    (2 * T) ^ j ≤ n ^ M := by
  have hl : 0 < Real.log T := by linarith
  have hh := (walkLength_mul_log hl hj).2
  have h₂ : Real.log 2 ≤ Real.log T :=
    (show Real.log 2 ≤ 1 by
      have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
      linarith).trans hlogT
  apply (Real.log_le_log_iff (by positivity : 0 < (2 * T) ^ j) (by positivity : 0 < n ^ M)).mp
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity : T ≠ 0)]
  calc
    _ ≤ 2 * ((j : ℝ) * Real.log T) := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right h₂ (Real.log T)) (Nat.cast_nonneg j)
      linarith
    _ ≤ 2 * (C' + 1) * Real.log n := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (Real.log_nonneg hn.le)

theorem selfComparison : selfComparisonStatement.{u,v,w,z} := by
  classical
  intro k d C' hC'
  obtain ⟨Cprod, hprod⟩ := Coef.product.{u,v} k d
  obtain ⟨Cerr, hCerr, herr⟩ := Coef.liftedError.{u,v} k
  let M : ℕ := ⌈2 * (C' + 1)⌉₊
  have hM : 2 * (C' + 1) ≤ (M : ℝ) := Nat.le_ceil _
  let heightPower : ℕ := M * k + (2 + 2 * k)
  let outputPower : ℕ := (1 + 1 + M + heightPower) * Cprod
  refine ⟨max M outputPower, ?_⟩
  intro K c C C_V P B hc hV hB
  have hnegl := negligible K c C C' C_V B hc hC' hV hB 1 zero_lt_one
  have hb := hB 1 zero_lt_one
  filter_upwards [hnegl, eventually_band_logs K, hb, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (P.upper + 3), eventually_ge_atTop Cerr]
    with n hnegl hlogs hb hn₂ hnP hnC
  intro N X V E _ _ G A δ modelHeight j hN hcard hR hj hmin hmodel hmodelB hsmooth a
  let T := G.T
  let I := G.incidence
  let ϖ : ℝ := primeCount T
  let D := δ * ϖ ^ 2
  have hn : 1 < n := hR.1
  have hT : 1 < T := hR.2.1
  obtain ⟨hlogT, hlogTS⟩ := hlogs T hR.2.2.1 hR.2.2.2.1
  have hTn : T ≤ n := (Real.log_le_log_iff (by linarith) (by linarith)).mp (by linarith)
  have hT₂ : 2 ≤ 2 * T := by linarith
  have hB₁ : 1 ≤ B n := by linarith [hmodel.1]
  have hBn : B n ≤ n := by
    rw [Real.rpow_one] at hb
    exact hb.trans (by linarith [Real.log_le_sub_one_of_pos (show 0 < n by linarith)])
  have hD : 0 ≤ D := by
    have hδ := hR.2.2.2.2.1
    dsimp [D]
    positivity
  have hVpos : 0 < (Fintype.card V : ℝ) := by
    let _ : Nonempty V := ⟨a⟩
    exact_mod_cast Fintype.card_pos (α := V)
  have hband : ∀ e, GridDSpec.PrimeInBand T (I.p e) ∧ GridDSpec.PrimeInBand T (I.q e) :=
    fun e => ⟨(G.comparison e).1, (G.comparison e).2.1⟩
  have hp : ∀ e, 0 < I.p e ∧ (I.p e : ℝ) ≤ 2 * T :=
    fun e => ⟨(hband e).1.1.pos, (hband e).1.2.2.le⟩
  have hq : ∀ e, 0 < I.q e ∧ (I.q e : ℝ) ≤ 2 * T :=
    fun e => ⟨(hband e).2.1.pos, (hband e).2.2.2.le⟩
  have hlower : D ^ j / (C_V * n) ≤ (Nat.card (Walk I j a a) : ℝ) :=
    (div_le_div_of_nonneg_left (pow_nonneg hD _) hVpos hcard).trans
      (lowerCount I D j a hD hj.1 hmin)
  have hupper := equalCount I (bandPrimes T) G.J₀ j a
    (fun p hp => (bandPrimes_iff.mp hp).1)
    (fun e => ⟨bandPrimes_iff.mpr (hband e).1, bandPrimes_iff.mpr (hband e).2⟩)
    G.multiplicity_le
  have hupper' : (Nat.card (EqualProductWalk I j a) : ℝ) ≤
      ϖ ^ j * (j.factorial : ℝ) * (G.J₀ : ℝ) ^ j := by
    dsimp [ϖ, primeCount]
    exact_mod_cast hupper
  have hsmall : ϖ ^ j * (j.factorial : ℝ) * (G.J₀ : ℝ) ^ j < D ^ j / (C_V * n) := by
    simpa only [one_mul] using hnegl T δ ϖ G.J₀ j hR hj
  have hcardlt := hupper'.trans_lt (hsmall.trans_le hlower)
  obtain ⟨W, hneq⟩ := unequalWalk I (by exact_mod_cast hcardlt)
  let xs := W.val.val
  have hlen : xs.length = j := W.val.property
  have hjpos : 0 < j := by
    by_contra! hjz
    have hz : j = 0 := by omega
    have hl := (walkLength_mul_log (by linarith : 0 < Real.log T) hj).1
    have hh : 0 < (C' - 1) * Real.log n := mul_pos (by linarith) (Real.log_pos hn)
    rw [hz, Nat.cast_zero, zero_mul] at hl
    linarith
  have hpow : (2 * T) ^ j ≤ n ^ M := labelPower_le hM hn hT hlogT hlogTS hj
  have hjs : (j : ℝ) ≤ n ^ M := calc
    _ ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    _ ≤ (2 * T) ^ j := pow_le_pow_left₀ (by norm_num) hT₂ _
    _ ≤ _ := hpow
  have ha₁ := labelProduct_bounds I.q T hq xs
  have ha₂ := labelProduct_bounds I.p T hp xs
  obtain ⟨R, hRgrid, hEq⟩ := composeWalk A W.property
  have hH : 0 < liftLength A := mul_pos (by exact_mod_cast A.factor_pos) G.windows.length_pos
  have hE (e : E) : CoefSpec.height k G.basis (liftLength A) (liftError A e) ≤
      n ^ (2 + 2 * k) := by
    let y := SpRelationSpec.position G.windows (I.src e)
    have hy := G.positions (I.src e)
    rw [← hN] at hy
    have hypos : 0 ≤ y := (mul_nonneg P.lower_pos.le (by linarith)).trans hy.1
    have hy' : |y| ≤ P.upper * n := (abs_of_nonneg hypos).trans_le hy.2
    have hPpos : 0 < P.upper := P.lower_pos.trans_le P.lower_le_upper
    have hL : 1 + P.upper * n + 2 * T ≤ n ^ 2 := by nlinarith
    calc
      _ ≤ Cerr * B n * (1 + P.upper * n + 2 * T) ^ k :=
        herr X.toFilteredLieGroup G.basis (liftLength A) (B n) y (P.upper * n) T
          (I.q e : ℝ) (liftError A e) hH hB₁ (by positivity) hy'
          (by exact_mod_cast (hq e).1) (hq e).2 (hsmooth e).1 (hsmooth e).2
      _ ≤ (n * n) * (n ^ 2) ^ k :=
        mul_le_mul (mul_le_mul hnC hBn (by linarith) (by linarith))
          (pow_le_pow_left₀ (by positivity) hL _) (by positivity) (by positivity)
      _ = _ := by rw [pow_add, pow_mul, pow_two n]
  have hx x (hmem : x ∈ scaledEdges I xs) :
      X.IsAdapted (fun t => liftError A x.2 ((x.1 : ℝ) * t)) ∧
      CoefSpec.height k G.basis (liftLength A) (fun t => liftError A x.2 ((x.1 : ℝ) * t)) ≤
        n ^ heightPower := by
    refine ⟨adapted_dilate _ _ (hsmooth x.2).1, ?_⟩
    have hs := scaledEdges_bounds I (by linarith : 1 ≤ 2 * T) hp hq xs x hmem
    rw [hlen] at hs
    have hs' : max 1 |(x.1 : ℝ)| ≤ n ^ M := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact max_le (one_le_pow₀ hn.le) (hs.trans hpow)
    calc
      _ ≤ max 1 |(x.1 : ℝ)| ^ k * CoefSpec.height k G.basis (liftLength A) (liftError A x.2) :=
        Coef.dilation X.toFilteredLieGroup G.basis (liftLength A) x.1 _ hH (hsmooth x.2).1
      _ ≤ (n ^ M) ^ k * n ^ (2 + 2 * k) :=
        mul_le_mul (pow_le_pow_left₀ (le_max_left _ _ |>.trans' zero_le_one) hs' _)
          (hE x.2) (zero_le_one.trans (le_max_left _ _)) (by positivity)
      _ = _ := by
        change _ = n ^ (M * k + (2 + 2 * k))
        simp only [pow_add, pow_mul]
  obtain ⟨hAdapted, hErr⟩ := errorProduct_bound A Cprod modelHeight
    (hprod X G.lattice G.basis modelHeight (liftLength A) hmodel hH)
    (by linarith [hmodel.1]) xs (hlen.symm ▸ hjpos) (n ^ heightPower) hx
  rw [hlen] at hErr
  have hFinal : CoefSpec.height k G.basis (liftLength A) (errors A xs) ≤ n ^ outputPower := by
    refine hErr.trans ?_
    change _ ≤ n ^ ((1 + 1 + M + heightPower) * Cprod)
    rw [pow_mul]
    apply pow_le_pow_left₀ (by have := hmodel.1; positivity)
    calc
      _ ≤ n * n * n ^ M * n ^ heightPower :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hn₂ (hmodelB.trans hBn) (by linarith [hmodel.1]) (by linarith))
            hjs (by positivity) (by positivity)) (by positivity)
      _ = _ := by simp only [pow_add, pow_one]
  have hm' : n ^ M ≤ n ^ max M outputPower := pow_le_pow_right₀ hn.le (le_max_left _ _)
  have hout : n ^ outputPower ≤ n ^ max M outputPower := pow_le_pow_right₀ hn.le (le_max_right _ _)
  rw [hlen] at ha₁ ha₂
  exact ⟨qProduct I xs, pProduct I xs, errors A xs, R, ha₁.1, ha₂.1, hneq,
    ha₁.2.trans (hpow.trans hm'), ha₂.2.trans (hpow.trans hm'), hAdapted,
    hFinal.trans hout, hRgrid, hEq⟩

end

end LocalUniformity.SpClosed
