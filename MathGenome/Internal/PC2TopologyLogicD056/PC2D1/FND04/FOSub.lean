import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.FOSub

namespace PC2D1.FND04.FOL.SubProof
open FirstOrder Function Formula
universe u v w
variable {L : Language.{u,v}} {e : Bool}
local notation "V" => Language.Term.var

theorem fresh (a : Formula L e) (x : Nat) (σ : Nat → Term L) :
    ∀ z ∈ a.fv.erase x, a.binderName x σ ∉ (σ z).varFinset := by
  intro z hz h
  let U := (a.fv.erase x).biUnion fun i => (σ i).varFinset
  have hm : a.binderName x σ ∈ U := Finset.mem_biUnion.mpr ⟨z,hz,h⟩
  change (if x ∈ U then U.sup id + 1 else x) ∈ U at hm
  split at hm
  · exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) hm)
  · contradiction

private theorem tfree (r : Term L) (σ : Nat → Term L) (y : Nat) :
    y ∈ (r.subst σ).varFinset ↔ ∃ x ∈ r.varFinset, y ∈ (σ x).varFinset := by
  induction r with
  | var => simp
  | func f ts ih =>
    simp [ih]
    grind

private theorem eraseFree (a : Formula L e) (x : Nat) (σ : Nat → Term L) (y : Nat) :
    (y ≠ a.binderName x σ ∧ ∃ z ∈ a.fv, y ∈ (update σ x (V (a.binderName x σ)) z).varFinset) ↔
    ∃ z ∈ a.fv.erase x, y ∈ (σ z).varFinset := by
  constructor
  · rintro ⟨hn,z,hz,h⟩
    by_cases hzx : z = x
    · simp [hzx, hn] at h
    rw [update_of_ne hzx] at h
    exact ⟨z,Finset.mem_erase.mpr ⟨hzx,hz⟩,h⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hz
    exact ⟨fun he => fresh a x σ z hz (he ▸ h),z,hm,by rwa [update_of_ne hne]⟩

theorem free (a : Formula L e) (σ : Nat → Term L) (y : Nat) :
    y ∈ (a.subst σ).fv ↔ ∃ x ∈ a.fv, y ∈ (σ x).varFinset := by
  induction a generalizing σ with
  | all x a ih | ex x a ih =>
    simp only [subst, fv, Finset.mem_erase, ih]
    simpa only [Finset.mem_erase] using eraseFree a x σ y
  | bot => simp [subst,fv]
  | _ => simp_all [subst, fv, tfree]; grind

private theorem tid (r : Term L) : r.subst V = r := by
  induction r <;> simp_all

private theorem same (a : Formula L e) (x : Nat) : a.binderName x V = x := by
  simp [binderName]

theorem identity (a : Formula L e) : a.subst V = a := by
  induction a <;> simp_all [subst, tid, same]

theorem rank (a : Formula L e) (σ : Nat → Term L) :
    (a.subst σ).rank = a.rank := by
  induction a generalizing σ <;> simp_all [subst, Formula.rank]

private theorem tcomp (r : Term L) (σ τ : Nat → Term L) :
    (r.subst σ).subst τ = r.subst (fun x => (σ x).subst τ) := by
  induction r <;> simp_all

private theorem tcong (r : Term L) {σ τ : Nat → Term L}
    (h : ∀ x ∈ r.varFinset, σ x = τ x) : r.subst σ = r.subst τ := by
  induction r with
  | var => exact h _ (by simp)
  | func f ts ih =>
    simp only [Language.Term.subst]
    congr 1
    funext i
    exact ih i (fun x hx => h x (by simp; exact ⟨i,hx⟩))

private def liftSub (σ : Nat → Term L) (n : Nat) : Term L :=
  if n % 2 = 0 then (σ (n / 2)).relabel (leafCode []) else V n

private def shift (n : Nat) := if n % 2 = 0 then n else n + 2

private theorem consCode (Γ : List Nat) {x z : Nat} (h : z ≠ x) :
    leafCode (x :: Γ) z = shift (leafCode Γ z) := by
  by_cases hz : z ∈ Γ <;>
    simp [leafCode, shift, h, Ne.symm h, hz]; omega

private theorem shiftLift (σ : Nat → Term L) (n : Nat) :
    liftSub σ (shift n) = (liftSub σ n).relabel shift := by
  have hh : shift ∘ leafCode [] = leafCode [] := by
    funext x
    simp [shift, leafCode]
  by_cases h : n % 2 = 0
  · simp [liftSub, shift, h, hh]
  ·
    simp [liftSub, shift, h]

private theorem trel (r : Term L) (f : Nat → Nat) :
    r.relabel f = r.subst (fun x => V (f x)) := by
  induction r <;> simp_all

private theorem relCons (r : Term L) (Γ : List Nat) (x : Nat) (h : x ∉ r.varFinset) :
    r.relabel (leafCode (x :: Γ)) = (r.relabel (leafCode Γ)).relabel shift := by
  rw [Language.Term.relabel_relabel, trel, trel]
  exact tcong r fun z hz => congrArg V (consCode Γ (fun he => h (he ▸ hz)))

private def graft (f : Nat → Term L) : Formula L e → Formula L e
  | .atom r ts => .atom r (fun i => (ts i).subst f)
  | .equal h t s => .equal h (t.subst f) (s.subst f)
  | .bot => .bot
  | .conj a b => .conj (graft f a) (graft f b)
  | .disj a b => .disj (graft f a) (graft f b)
  | .imp a b => .imp (graft f a) (graft f b)
  | .all x a => .all x (graft f a)
  | .ex x a => .ex x (graft f a)

private theorem termCode (r : Term L) (σ τ : Nat → Term L) (Γ Δ : List Nat)
    (h : ∀ z ∈ r.varFinset, (σ z).relabel (leafCode Δ) = liftSub τ (leafCode Γ z)) :
    (r.subst σ).relabel (leafCode Δ) = (r.relabel (leafCode Γ)).subst (liftSub τ) := by
  rw [trel, tcomp, trel, tcomp]
  apply tcong
  intro z hz
  rw [← trel]
  exact h z hz

private theorem code (a : Formula L e) (σ τ : Nat → Term L) (Γ Δ : List Nat)
    (h : ∀ z ∈ a.fv, (σ z).relabel (leafCode Δ) = liftSub τ (leafCode Γ z)) :
    (a.subst σ).alphaCode Δ = graft (liftSub τ) (a.alphaCode Γ) := by
  induction a generalizing Γ Δ σ with
  | bot => rfl
  | atom r ts =>
    simp only [subst, alphaCode, graft]
    congr 1
    funext i
    exact termCode _ _ _ _ _ fun z hz => h z (by simp [fv]; exact ⟨i,hz⟩)
  | equal he t s =>
    simp only [subst, alphaCode, graft]
    rw [termCode t σ τ Γ Δ (fun z hz => h z (Finset.mem_union_left _ hz)),
        termCode s σ τ Γ Δ (fun z hz => h z (Finset.mem_union_right _ hz))]
  | conj a b ia ib | disj a b ia ib | imp a b ia ib =>
    simp only [subst, alphaCode, graft]
    rw [ia σ Γ Δ (fun z hz => h z (Finset.mem_union_left _ hz)),
        ib σ Γ Δ (fun z hz => h z (Finset.mem_union_right _ hz))]
  | all x a ih | ex x a ih =>
    simp only [subst, alphaCode, graft]
    congr 1
    apply ih
    intro z hz
    by_cases ne : z = x
    · simp [ne, leafCode, liftSub]
    have hm := Finset.mem_erase.mpr ⟨ne,hz⟩
    rw [update_of_ne ne, relCons _ _ _ (fresh a x σ z hm), h z hm, consCode Γ ne, shiftLift]

private theorem evenLift (σ : Nat → Term L) (x : Nat) :
    liftSub σ (leafCode [] x) = (σ x).relabel (leafCode []) := by
  simp [liftSub,leafCode]

private theorem standard (a : Formula L e) (σ : Nat → Term L) :
    (a.subst σ).alphaCode [] = graft (liftSub σ) (a.alphaCode []) :=
  code a σ σ [] [] fun z _ => (evenLift σ z).symm

theorem congruence (a b : Formula L e) (σ τ : Nat → Term L)
    (h : a.Alpha b) (k : ∀ x ∈ a.fv, σ x = τ x) : (a.subst σ).Alpha (b.subst τ) := by
  unfold Alpha at *
  rw [standard b, ← h]
  apply code
  intro z hz
  rw [k z hz, evenLift]

private theorem graftComp (a : Formula L e) (σ τ : Nat → Term L) :
    graft τ (graft σ a) = graft (fun x => (σ x).subst τ) a := by
  induction a <;> simp_all [graft,tcomp]

theorem composition (a : Formula L e) (σ τ : Nat → Term L) :
    ((a.subst σ).subst τ).Alpha (a.subst fun x => (σ x).subst τ) := by
  unfold Alpha
  rw [standard, standard, standard, graftComp]
  congr 1
  funext n
  by_cases h : n % 2 = 0
  · have hn : n = leafCode [] (n/2) := by simp [leafCode]; omega
    rw [hn, evenLift, evenLift]
    exact (termCode (σ (n/2)) τ τ [] [] fun z _ => (evenLift τ z).symm).symm
  · simp [liftSub,h]

theorem rename (a : Formula L e) (x y : Nat) (h : y ∉ a.fv.erase x) :
    (a.all x).Alpha ((a.inst x (.var y)).all y) ∧
    (a.ex x).Alpha ((a.inst x (.var y)).ex y) := by
  have H : (a.inst x (V y)).alphaCode [y] = a.alphaCode [x] := by
    have he : liftSub (L := L) V = V := by
      funext n
      by_cases hn : n % 2 = 0
      · simp [liftSub, hn, leafCode]; omega
      · simp [liftSub, hn]
    have hg (b : Formula L e) : graft V b = b := by induction b <;> simp_all [graft,tid]
    unfold inst
    refine (code a _ V [x] [y] ?_).trans (by rw [he,hg])
    intro z hz
    rw [he]
    by_cases hn : z = x
    · simp [single,hn,leafCode]
    have hy : z ≠ y := fun eq => h (eq ▸ Finset.mem_erase.mpr ⟨hn,hz⟩)
    simp [single,hn,hy,leafCode]
  simp [Alpha,alphaCode,H]

theorem commute (a : Formula L e) (x y : Nat) (r : Term L) (σ : Nat → Term L)
    (h : ∀ z ∈ a.fv.erase x, y ∉ (σ z).varFinset) :
    ((a.inst x r).subst σ).Alpha ((a.subst (update σ x (.var y))).inst y (r.subst σ)) := by
  unfold inst Alpha
  rw [show _ = _ from composition a (single x r) σ,
      show _ = _ from composition a (update σ x (V y)) (single y (r.subst σ))]
  apply congruence a a _ _ rfl
  intro z hz
  by_cases hn : z = x
  · simp [single,hn]
  simp only [single,update_of_ne hn,Language.Term.subst]
  symm
  refine (tcong _ ?_).trans (tid _)
  intro w hw
  exact update_of_ne (fun (he : w = y) => h z (Finset.mem_erase.mpr ⟨hn,hz⟩) (he ▸ hw)) _ _

theorem signed {s t : Sign} {a b : Formula L e} (h : SignedInstance s a t b)
    (σ : Nat → Term L) : SignedInstance s (a.subst σ) t (b.subst σ) := by
  induction h with
  | root => exact .root
  | alpha _ he ih => exact .alpha ih (congruence _ _ σ σ he (fun _ _ => rfl))
  | conjL _ ih => simp only [subst] at ih; exact .conjL ih
  | conjR _ ih => simp only [subst] at ih; exact .conjR ih
  | disjL _ ih => simp only [subst] at ih; exact .disjL ih
  | disjR _ ih => simp only [subst] at ih; exact .disjR ih
  | impL _ ih => simp only [subst] at ih; exact .impL ih
  | impR _ ih => simp only [subst] at ih; exact .impR ih
  | @all _ x b r _ ih =>
    simp only [subst] at ih
    exact .alpha (.all (r.subst σ) ih) (Eq.symm (commute b x _ r σ (fresh b x σ)))
  | @ex _ x b r _ ih =>
    simp only [subst] at ih
    exact .alpha (.ex (r.subst σ) ih) (Eq.symm (commute b x _ r σ (fresh b x σ)))

theorem trans {s t p : Sign} {a b c : Formula L e} (h : SignedInstance s a t b)
    (k : SignedInstance t b p c) : SignedInstance s a p c := by
  induction k with
  | root => exact h
  | alpha _ he ih => exact .alpha ih he
  | conjL _ ih => exact .conjL ih
  | conjR _ ih => exact .conjR ih
  | disjL _ ih => exact .disjL ih
  | disjR _ ih => exact .disjR ih
  | impL _ ih => exact .impL ih
  | impR _ ih => exact .impR ih
  | all r _ ih => exact .all r ih
  | ex r _ ih => exact .ex r ih

variable {M : Type w} [L.Structure M] [Nonempty M]

theorem termDep (r : Term L) (ρ η : Nat → M) (h : ∀ x ∈ r.varFinset, ρ x = η x) :
    r.realize ρ = r.realize η := by
  induction r with
  | var => exact h _ (by simp)
  | func f ts ih =>
    simp only [Language.Term.realize]
    congr 1
    funext i
    exact ih i (fun z hz => h z (by simp; exact ⟨i,hz⟩))

theorem dep (a : Formula L e) (ρ η : Nat → M) (h : ∀ x ∈ a.fv, ρ x = η x) :
    a.Realize ρ ↔ a.Realize η := by
  induction a generalizing ρ η with
  | bot => rfl
  | atom r ts =>
    simp only [Realize]
    apply iff_of_eq
    congr 1
    funext i
    exact termDep _ _ _ fun z hz => h z (by simp [fv]; exact ⟨i,hz⟩)
  | equal he t s =>
    simp only [Realize]
    rw [termDep t ρ η (fun z hz => h z (Finset.mem_union_left _ hz)),
        termDep s ρ η (fun z hz => h z (Finset.mem_union_right _ hz))]
  | conj a b ia ib | disj a b ia ib | imp a b ia ib =>
    simp only [Realize]
    rw [ia ρ η (fun z hz => h z (Finset.mem_union_left _ hz)),
        ib ρ η (fun z hz => h z (Finset.mem_union_right _ hz))]
  | all x a ih | ex x a ih =>
    simp only [Realize]
    first | apply forall_congr' | apply exists_congr
    intro m
    apply ih
    intro z hz
    by_cases hn : z = x
    · simp [hn]
    rw [update_of_ne hn,update_of_ne hn]
    exact h z (Finset.mem_erase.mpr ⟨hn,hz⟩)

theorem eval (r : Term L) (σ : Nat → Term L) (ρ : Nat → M) :
    (r.subst σ).realize ρ = r.realize (fun x => (σ x).realize ρ) :=
  Language.Term.realize_subst

theorem sat (a : Formula L e) (σ : Nat → Term L) (ρ : Nat → M) :
    (a.subst σ).Realize ρ ↔ a.Realize (fun x => (σ x).realize ρ) := by
  induction a generalizing σ ρ with
  | all x a ih | ex x a ih =>
    simp only [subst,Realize,ih]
    first | apply forall_congr' | apply exists_congr
    intro m
    apply dep
    intro z hz
    by_cases hn : z = x
    · simp [hn]
    rw [update_of_ne hn,update_of_ne hn]
    apply termDep
    intro w hw
    exact update_of_ne (fun (he : w = a.binderName x σ) => fresh a x σ z (Finset.mem_erase.mpr ⟨hn,hz⟩) (he ▸ hw)) _ _
  | _ => simp_all [subst,Realize]

theorem satInst (a : Formula L e) (x : Nat) (r : Term L) (ρ : Nat → M) :
    (a.inst x r).Realize ρ ↔ a.Realize (update ρ x (r.realize ρ)) := by
  unfold inst
  rw [sat]
  apply dep
  intro z _
  by_cases hn : z = x <;> simp [single,hn]

theorem evalSingle (t r : Term L) (x : Nat) (ρ : Nat → M) :
    (t.subst (single x r)).realize ρ = t.realize (update ρ x (r.realize ρ)) := by
  rw [eval]
  apply termDep
  intro z _
  by_cases hn : z = x <;> simp [single,hn]

theorem renameBack (a : Formula L e) (x y : Nat) (h : y ∉ a.fv.erase x) :
    ((a.inst x (V y)).inst y (V x)).Alpha a := by
  unfold inst Alpha
  rw [show _ = _ from composition a (single x (V y)) (single y (V x))]
  refine Eq.trans (congruence a a _ V rfl ?_) (by rw [identity])
  intro z hz
  by_cases hn : z = x
  · simp [single,hn]
  have hy : z ≠ y := fun eq => h (eq ▸ Finset.mem_erase.mpr ⟨hn,hz⟩)
  simp [single,hn,hy]

theorem rankAlpha (a b : Formula L e) (h : a.Alpha b) : a.rank = b.rank := by
  have H (c : Formula L e) (Γ : List Nat) : (c.alphaCode Γ).rank = c.rank := by
    induction c generalizing Γ <;> simp_all only [alphaCode,Formula.rank]
  exact (H a []).symm.trans ((congrArg Formula.rank h).trans (H b []))

end PC2D1.FND04.FOL.SubProof
