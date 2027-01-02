import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D02_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaSingleton
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaPosition
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D02_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.D02_05
open Arithmetic HilbertSyntax InductionOrders Ordinal OmegaCalc ProgressLift Function
open private nextHeight from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D02_03

theorem bounded : Expected.bounded := by
  intro p h pr
  let : IsWellOrder p.domain p.rel := h
  obtain ⟨α,ha,d⟩ := OmegaSingleton.singletonBound p pr
  apply lt_of_le_of_lt _ (nextHeight ha)
  change type p.rel ≤ α + 1
  by_contra! lt
  obtain ⟨n,hn⟩ := typein_surj p.rel lt
  obtain ⟨m,hm,b⟩ := OmegaPosition.memberBound p h α _ (d n n.property)
    (fun A e => ⟨n,Finset.mem_singleton.mp e⟩)
  have eq : m = n := Subtype.ext (Sum.inl.inj (Form.pred.inj (Finset.mem_singleton.mp hm)).2)
  subst m
  change typein p.rel n ≤ α at b
  rw [hn] at b
  exact (lt_add_one α).not_ge b

/-- A valuation onto an ordinal identifies the external order type. -/
theorem valued (p : Presentation) (v : Nat → Ordinal.{0}) (β : Ordinal.{0})
    (bij : Set.BijOn v p.domain (Set.Iio β))
    (cmp : ∀ i j, i ∈ p.domain → j ∈ p.domain → (p.precedes i j ↔ v i < v j)) :
    ∃ h : p.Ordered, p.otp h = β := by
  let e : RelEmbedding p.rel ((· < ·) : Ordinal.{0} → _ → Prop) :=
    ⟨⟨fun x => v x.val, fun x y eq => Subtype.ext (bij.2.1 x.property y.property eq)⟩,
      fun {x y} => (cmp _ _ x.property y.property).symm⟩
  let : IsWellOrder p.domain p.rel := e.isWellOrder
  let f : PrincipalSeg p.rel ((· < ·) : Ordinal.{0} → _ → Prop) :=
    ⟨e,β,fun b => by
      constructor
      · rintro ⟨x,rfl⟩
        exact bij.1 x.property
      · intro hb
        obtain ⟨i,hi,eq⟩ := bij.2.2 hb
        exact ⟨⟨i,hi⟩,eq⟩⟩
  exact ⟨inferInstanceAs (IsWellOrder p.domain p.rel),
    congrArg PrincipalSeg.top (Subsingleton.elim (typein p.rel) f)⟩

theorem fullOrder : Expected.fullOrder := by
  intro p hd hr pr
  obtain ⟨v,_,bij,cmp⟩ := Cantor.orderType
  have eq : p.domain = {i | Cantor.Term i} := Set.ext hd
  obtain ⟨h,e⟩ := valued p v ε₀ (eq.symm ▸ bij) (fun i j hi hj =>
    (hr i j ((hd i).mp hi) ((hd j).mp hj)).trans (cmp i j ((hd i).mp hi) ((hd j).mp hj)))
  exact (bounded p h pr).ne e

private theorem pureSub (a : XF) (σ : Nat → XT) (h : IsArithmetic a) :
    IsArithmetic (a.subst σ) := by
  induction a generalizing σ with
  | imp a b ia ib => exact ⟨ia _ h.1,ib _ h.2⟩
  | all _ _ ih | neg _ ih => exact ih _ h
  | equal => trivial
  | atom => contradiction

open FirstOrder.Language
private theorem numFree (i : Nat) : (numeral (P := [1]) i).varFinset = ∅ := by
  induction i with
  | zero => simp [numeral,Arithmetic.zero,Term.varFinset]
  | succ i ih => simp [numeral,succ,Term.varFinset,ih]

def restrictOrder (p : Presentation) (same : p.arg = p.left) (i : Nat) : Presentation where
  D := p.D.conj (p.R.inst p.right (numeral i))
  R := p.R
  arg := p.arg
  left := p.left
  right := p.right
  distinct := p.distinct
  pureD := ⟨p.pureD,pureSub _ _ p.pureR⟩
  pureR := p.pureR
  freeR := p.freeR
  freeD := by
    intro x hx
    simp only [HilbertSyntax.Formula.conj,HilbertSyntax.Formula.fv,
      HilbertSyntax.Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv,
      Finset.union_empty,Finset.mem_union] at hx
    rcases hx with h | h
    · exact p.freeD h
    rw [HilbertSyntax.Formula.inst,Hilbert.toSub,FOL.SubProof.free] at h
    obtain ⟨j,hj,hx⟩ := h
    rcases Finset.mem_insert.mp (p.freeR hj) with rfl | hj
    · simpa [FOL.single,p.distinct,Term.varFinset,same] using hx
    · rw [Finset.mem_singleton.mp hj] at hx
      simp [FOL.single,numFree] at hx

section
variable {M : Type} [I : (lang [1]).Structure M] [Nonempty M]
private theorem andSat (ρ : Nat → M) (a b : XF) :
    holds ρ (a.conj b) ↔ holds ρ a ∧ holds ρ b := by
  change (¬ (holds ρ a → ¬ holds ρ b)) ↔ _
  simp

private theorem numConst (ρ η : Nat → M) (i : Nat) :
    (numeral (P := [1]) i).realize ρ = (numeral (P := [1]) i).realize η := by
  induction i with
  | zero =>
    simp only [numeral,Arithmetic.zero,Term.realize_func]
    congr 1
    funext j
    exact Fin.elim0 j
  | succ i ih => simp [numeral,succ,Term.realize_func,ih]

private theorem restrictSat (p : Presentation) (same : p.arg = p.left)
    (i : Nat) (ρ : Nat → M) (t : XT) :
    holds ρ ((restrictOrder p same i).member t) ↔ holds ρ (p.segment (numeral i) t) := by
  change holds ρ ((p.D.conj (p.R.inst p.right (numeral i))).inst p.arg t) ↔ _
  rw [instX,andSat,instX,Presentation.segment,andSat,Presentation.member,instX,
    Presentation.before,subX,numConst _ ρ i,same]
  apply and_congr_right
  intro _
  apply iff_of_eq
  apply congrArg (fun η => holds η p.R)
  funext k
  by_cases h : k = p.right
  · simp [h]
  by_cases l : k = p.left
  · simp [l,FOL.single,p.distinct]
  simp [FOL.single,h,l]
end

theorem restrictProof (p : Presentation) (same : p.arg = p.left) (i : Nat)
    (pr : Proves PAX (p.TIbelow i 0 (X (.var 0)))) :
    Proves PAX (restrictOrder p same i).test := by
  let q := restrictOrder p same i
  let Y := X (.var 0)
  let d := p.segment (numeral i)
  apply (Hilbert.complete _ _).mpr
  intro M I ne hm
  apply (closeX (M := M) ((progOn q q.member 0 Y).imp (allOn q.member 0 Y))).mpr
  intro ρ
  have h := (closeX (M := M) ((progOn p d 0 Y).imp (allOn d 0 Y))).mp
    (Hilbert.sound pr M hm) ρ
  simp only [progOn,allOn,impX,allX,q,restrictSat]
  exact h

theorem restrictDomain (p : Presentation) (same : p.arg = p.left) (i x : Nat) :
    x ∈ (restrictOrder p same i).domain ↔ x ∈ p.domain ∧ p.precedes x i := by
  let := standardExpansion [1] (fun _ _ => False)
  let ρ := update (fun _ : Nat => 0) p.arg x
  have num : (numeral (P := [1]) i).realize ρ = i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg Nat.succ ih
  change holds ρ (p.D.conj (p.R.inst p.right (numeral i))) ↔ _
  rw [andSat,instX,num]
  unfold ρ
  rw [same]
  unfold Presentation.domain Presentation.precedes
  rw [same]
  rfl

/-- Each smaller ordinal is realized by a fixed proper Cantor segment. -/
theorem attained (β : Ordinal.{0}) (hβ : β < ε₀) :
    ∃ q : {p : Presentation // p.measured}, q.val.otp q.property.1 = β := by
  obtain ⟨p,_,_,_,_,_,_,arg,left,_,_,_,_,_,_,_,_,hd,hr,ti⟩ := D02_02.fixedSegments
  obtain ⟨v,_,bij,cmp⟩ := Cantor.orderType
  obtain ⟨i,hi,ei⟩ := bij.2.2 hβ
  have same := arg.trans left.symm
  let q := restrictOrder p same i
  have dom (x : Nat) : x ∈ q.domain ↔ Cantor.Term x ∧ v x < β := by
    rw [restrictDomain p same i x,hd,hr,← ei]
    exact and_congr_right fun hx => cmp x i hx hi
  have b : Set.BijOn v q.domain (Set.Iio β) := by
    refine ⟨fun {x} hx => ((dom x).mp hx).2, ?_, ?_⟩
    · exact fun x hx y hy => bij.2.1 ((dom x).mp hx).1 ((dom y).mp hy).1
    · intro γ hγ
      obtain ⟨x,hx,ex⟩ := bij.2.2 (lt_trans (show γ < β from hγ) hβ)
      exact ⟨x,(dom x).mpr ⟨hx,ex.symm ▸ (show γ < β from hγ)⟩,ex⟩
  obtain ⟨h,e⟩ := valued q v β b (fun x y hx hy =>
    (hr x y).trans (cmp x y ((dom x).mp hx).1 ((dom y).mp hy).1))
  exact ⟨⟨q,h,restrictProof p same i (ti i hi _ _)⟩,e⟩

theorem exactOrdinal : Expected.exactOrdinal := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun q => (bounded q.val q.property.1 q.property.2).le
  · by_contra! lt
    obtain ⟨n,hn⟩ := (Cantor.towers inductionOrdinal).mp lt
    have ht : (fun a : Ordinal.{0} => ω ^ a)^[n] 1 < ε₀ := by
      simpa only [iterate_succ_apply,opow_zero] using
        (iterate_omega0_opow_lt_epsilon_zero (n+1) : _ < (ε₀ : Ordinal.{0}))
    obtain ⟨q,eq⟩ := attained _ ht
    rw [← eq] at hn
    exact hn.not_ge (Ordinal.le_iSup
      (fun r : {p : Presentation // p.measured} => r.val.otp r.property.1) q)

end PC2D1.FND04.D02_05
