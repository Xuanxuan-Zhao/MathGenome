import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaLogical
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaBasic

namespace PC2D1.FND04.OmegaLogical
open OmegaCalc Arithmetic HilbertSyntax OmegaStructural
open scoped Classical
universe u

private abbrev D (r h : Nat) (Γ : Sequent) := Deriv.{u} none r (h : Ordinal) Γ

private theorem grow {r h k : Nat} {Γ Δ : Sequent} (d : D.{u} r h Γ)
    (sub : Γ ⊆ Δ) (le : h ≤ k) : D.{u} r k Δ :=
  weaken d sub (Nat.cast_le.mpr le) le_rfl (fun _ e => e)

private theorem pair {r h : Nat} {Γ : Sequent} (A : Closed)
    (ha : A ∈ Γ) (hb : dual A ∈ Γ) (le : 2 * rank A ≤ h) : D.{u} r h Γ :=
  weaken (OmegaBasic.identity ∅ A) (by simp [Finset.insert_subset_iff,ha,hb]) (Nat.cast_le.mpr le)
    (Nat.zero_le _) (fun _ e => e)

private theorem joinOr {r h : Nat} {Γ : Sequent} {A B : Closed}
    (d : D.{u} r h (insert A Γ) ∨ D.{u} r h (insert B Γ)) :
    D.{u} r (h+1) (insert (.bin false A B) Γ) := by
  have lt : (h : Ordinal.{u}) < ↑(h+1 : Nat) := Nat.cast_lt.mpr (Nat.lt_succ_self _)
  rcases d with d|d
  · exact .disj (Finset.mem_insert_self ..) (.bin false A B) 0 lt
      (grow d (Finset.insert_subset_insert _ (Finset.subset_insert ..)) le_rfl)
  · exact .disj (Finset.mem_insert_self ..) (.bin false A B) 1 lt
      (grow d (Finset.insert_subset_insert _ (Finset.subset_insert ..)) le_rfl)

private theorem joinAnd {r h : Nat} {Γ : Sequent} {A B : Closed}
    (a : D.{u} r h (insert A Γ)) (b : D.{u} r h (insert B Γ)) :
    D.{u} r (h+1) (insert (.bin true A B) Γ) := by
  refine .conj (Finset.mem_insert_self ..) (.bin true A B) (fun _ => h)
    (fun _ => Nat.cast_lt.mpr (Nat.lt_succ_self _)) ?_
  intro i
  split
  · exact grow a (Finset.insert_subset_insert _ (Finset.subset_insert ..)) le_rfl
  · exact grow b (Finset.insert_subset_insert _ (Finset.subset_insert ..)) le_rfl

private theorem pack {r h : Nat} {Γ : Sequent} {A B : Closed}
    (d : D.{u} r h (insert A (insert B Γ))) :
    D.{u} r (h+2) (insert (.bin false A B) Γ) := by
  unfold D
  rw [Nat.cast_add, Nat.cast_ofNat]
  exact OmegaBasic.pack d

private def size (a : Fm [1]) := rank (normalize (fun _ => 0) a)

private theorem fixed (ρ : Nat → Nat) (a : Fm [1]) : rank (normalize ρ a) = size a :=
  rank_nnf _ _ _

variable {k : Nat}

private theorem signed (p : Pattern k) (f : Fin k → Fm [1]) :
    ∃ h : Nat, ∀ (ρ : Nat → Nat) (v : Fin k → Bool) (Γ : Sequent) (r : Nat),
      (∀ i, (if v i then dual (normalize ρ (f i)) else normalize ρ (f i)) ∈ Γ) →
      D.{u} r h (insert (if p.eval v then normalize ρ (p.fill f)
        else dual (normalize ρ (p.fill f))) Γ) := by
  induction p with
  | letter i =>
    refine ⟨2 * size (f i), fun ρ v Γ r hv => ?_⟩
    have hi := hv i
    simp only [Pattern.eval, Pattern.fill]
    by_cases e : v i = true <;> simp [e] at hi ⊢ <;>
      exact pair (normalize ρ (f i)) (by simp [hi]) (by simp [hi]) (by rw [fixed])
  | neg a ih =>
    obtain ⟨h,ih⟩ := ih
    refine ⟨h, fun ρ v Γ r hv => ?_⟩
    have d := ih ρ v Γ r hv
    cases e : a.eval v <;> simpa [Pattern.eval, Pattern.fill, e, normalize, nnf] using d
  | imp a b ih ij =>
    obtain ⟨h,ih⟩ := ih
    obtain ⟨l,ij⟩ := ij
    refine ⟨max h l + 1, fun ρ v Γ r hv => ?_⟩
    have da := grow (ih ρ v Γ r hv) (Finset.Subset.refl _) (le_max_left h l)
    have db := grow (ij ρ v Γ r hv) (Finset.Subset.refl _) (le_max_right h l)
    cases ea : a.eval v <;> cases eb : b.eval v <;>
      simp [Pattern.eval, Pattern.fill, ea, eb, normalize, nnf, dual] at da db ⊢
    · exact joinOr (.inl da)
    · exact joinOr (.inl da)
    · exact joinAnd da db
    · exact joinOr (.inr db)

theorem taut (p : Pattern k) (f : Fin k → Fm [1]) (hp : ∀ v, p.eval v = true) :
    ∃ h r : Nat, ∀ ρ : Nat → Nat, Deriv.{u} none r (h : Ordinal) {normalize ρ (p.fill f)} := by
  obtain ⟨h,hs⟩ := signed.{u} p f
  let r := Finset.univ.sup (fun i => size (f i)) + 1
  refine ⟨h + (Finset.univ : Finset (Fin k)).card, r, fun ρ => ?_⟩
  let A := fun i => normalize ρ (f i)
  have aux (s : Finset (Fin k)) (Γ : Sequent)
      (ctx : ∀ i, i ∉ s → A i ∈ Γ ∨ dual (A i) ∈ Γ) :
      D.{u} r (h+s.card) (insert (normalize ρ (p.fill f)) Γ) := by
    induction s using Finset.induction_on generalizing Γ with
    | empty =>
      let v := fun i => decide (dual (A i) ∈ Γ)
      have hv (i) : (if v i then dual (A i) else A i) ∈ Γ := by
        by_cases e : dual (A i) ∈ Γ
        · simp [v,e]
        · simp [v,e,(ctx i (by simp)).resolve_right e]
      simpa [hp] using hs ρ v Γ r hv
    | @insert i s hi ih =>
      have low : rank (A i) < r := by
        unfold A r
        rw [fixed]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => size (f j)) (Finset.mem_univ i))
      have lt : ((h+s.card : Nat) : Ordinal.{u}) < ↑(h+(insert i s).card : Nat) :=
        Nat.cast_lt.mpr (by rw [Finset.card_insert_of_notMem hi]; omega)
      refine .cut (A i) low lt lt ?_ ?_
      · rw [Finset.insert_comm]
        apply ih
        intro j hj
        by_cases e : j = i
        · simp [e]
        · exact (ctx j (by simp [e,hj])).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
      · rw [Finset.insert_comm]
        apply ih
        intro j hj
        by_cases e : j = i
        · simp [e]
        · exact (ctx j (by simp [e,hj])).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  exact aux Finset.univ ∅ (by simp)

private theorem witness {r h : Nat} {Γ : Sequent} {A : Form 1} (n : Nat)
    (d : D.{u} r h (insert (inst A n) Γ)) :
    D.{u} r (h+1) (insert (.quant false A) Γ) :=
  .disj (Finset.mem_insert_self ..) (.quant false A) n (Nat.cast_lt.mpr (Nat.lt_succ_self h))
    (grow d (Finset.insert_subset_insert _ (Finset.subset_insert ..)) le_rfl)

private theorem every {r h : Nat} {Γ : Sequent} {A : Form 1}
    (d : ∀ n, D.{u} r h (insert (inst A n) Γ)) :
    D.{u} r (h+1) (insert (.quant true A) Γ) :=
  .conj (Finset.mem_insert_self ..) (.quant true A) (fun _ => h)
    (fun _ => Nat.cast_lt.mpr (Nat.lt_succ_self h))
    (fun n => grow (d n) (Finset.insert_subset_insert _ (Finset.subset_insert ..)) le_rfl)

private abbrev body (ρ : Nat → Nat) (x : Nat) (a : Fm [1]) : Form 1 :=
  nnf (bindName (d := 0) (fun i => .inl (ρ i)) x) a

theorem instantiate (x : Nat) (a : Fm [1]) (t : Tm [1]) (b : Fm [1])
    (hb : (a.inst x t).Alpha b) : ∃ h r : Nat, ∀ ρ : Nat → Nat,
      Deriv.{u} none r (h : Ordinal) {normalize ρ ((a.all x).imp b)} := by
  letI := standardExpansion [1] (fun _ _ => False)
  refine ⟨2 * size b + 1 + 2, 0, fun ρ => ?_⟩
  change D _ _ (insert (.bin false (.quant false (dual (body ρ x a))) (normalize ρ b)) ∅)
  apply pack
  apply witness (t.realize ρ)
  have e : normalize ρ b = inst (body ρ x a) (t.realize ρ) :=
    (alpha_nnf _ _ _ hb).symm.trans (normalize_inst ρ a x t).2
  have de : inst (dual (body ρ x a)) (t.realize ρ) = dual (normalize ρ b) := by
    rw [e, inst, inst, sub_dual]
  rw [de]
  exact pair (normalize ρ b) (by simp) (by simp) (by rw [fixed])

theorem refl (t : Tm [1]) : ∃ h r : Nat, ∀ ρ : Nat → Nat,
    Deriv.{u} none r (h : Ordinal) {normalize ρ (.equal t t)} := by
  letI := standardExpansion [1] (fun _ _ => False)
  refine ⟨0,0,fun ρ => ?_⟩
  rw [normalize, nnf, norm_value]
  exact .initial (.inl ⟨true,t.realize ρ,t.realize ρ,by simp,by simp⟩)

theorem replace (x : Nat) (a : Fm [1]) (s t : Tm [1]) (b c : Fm [1])
    (hs : (a.inst x s).Alpha b) (ht : (a.inst x t).Alpha c) :
    ∃ h r : Nat, ∀ ρ : Nat → Nat,
      Deriv.{u} none r (h : Ordinal) {normalize ρ (.imp (.equal s t) (.imp b c))} := by
  letI := standardExpansion [1] (fun _ _ => False)
  refine ⟨2 * size b + 2 + 2,0,fun ρ => ?_⟩
  change D _ _ (insert (.bin false (dual (normalize ρ (.equal s t)))
    (.bin false (dual (normalize ρ b)) (normalize ρ c))) ∅)
  apply pack
  rw [Finset.insert_comm]
  apply pack
  by_cases e : s.realize ρ = t.realize ρ
  · have eq : normalize ρ b = normalize ρ c := by
      unfold normalize
      rw [← alpha_nnf _ _ _ hs, ← alpha_nnf _ _ _ ht, nnf_inst, nnf_inst,
        norm_value, norm_value, e]
    rw [← eq]
    exact pair (normalize ρ b) (by simp) (by simp) (by rw [fixed])
  · simp only [normalize, nnf, norm_value, dual]
    exact .initial (.inl ⟨false,s.realize ρ,t.realize ρ,by simp,by simp [e]⟩)

theorem dist (x : Nat) (a b : Fm [1]) (hx : x ∉ a.fv) :
    ∃ h r : Nat, ∀ ρ : Nat → Nat,
      Deriv.{u} none r (h : Ordinal) {normalize ρ (((a.imp b).all x).imp (a.imp (b.all x)))} := by
  let m := 2 * max (size a) (size b)
  refine ⟨m + 1 + 1 + 1 + 2 + 2, 0, fun ρ => ?_⟩
  let A := normalize ρ a
  let B := body ρ x b
  let C := dual (body ρ x (a.imp b))
  change D _ _ (insert (.bin false (.quant false C)
    (.bin false (dual A) (.quant true B))) ∅)
  apply pack
  rw [Finset.insert_comm]
  apply pack
  rw [Finset.insert_comm]
  apply every
  intro n
  have eq : inst C n = .bin true A (dual (inst B n)) := by
    have fresh : normalize (Function.update ρ x n) a = A := by
      apply OmegaNamedSub.nnf_congr
      intro i hi
      rw [Function.update_of_ne (show i ≠ x from fun e => hx (e ▸ hi))]
    have step : inst C n = dual (normalize (Function.update ρ x n) (a.imp b)) := by
      unfold C body
      rw [inst, sub_dual, ← inst_bindName ρ (a.imp b) x n]
      rfl
    rw [step, show inst B n = normalize (Function.update ρ x n) b from inst_bindName ρ b x n]
    change dual (.bin false (dual (normalize (Function.update ρ x n) a)) _) = _
    rw [dual, dual_dual, fresh]
    rfl
  have d : D.{u} 0 (m+1+1)
      (insert (.quant false C) (insert (inst B n) (insert (dual A) ∅))) := by
    apply witness n
    rw [eq]
    apply joinAnd
    · apply pair A (by simp) (by simp)
      unfold A m
      rw [fixed]
      omega
    · apply pair (inst B n) (by simp) (by simp)
      rw [show inst B n = normalize (Function.update ρ x n) b from inst_bindName ρ b x n, fixed]
      unfold m
      omega
  exact grow d (by simp [Finset.insert_subset_iff]) le_rfl

end PC2D1.FND04.OmegaLogical
