import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RankRefinement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelLevels

namespace PC2D1.FND06.RankRefinement
open Ordinal TopologicalSpace Set BorelLevels
universe u
variable {X : Type u} [t : TopologicalSpace X] [p : PolishSpace X]
  {ξ η : Ordinal.{0}}

private theorem oldOpen (h : 1 ≤ ξ) {s : Set X} (hs : IsOpen s) : @Additive X t ξ s := by
  rcases h.eq_or_lt with rfl | e
  · exact additive_one.mpr hs
  · exact additive_raise le_rfl e (additive_one.mpr hs)

private theorem basisRank (h : 1 ≤ ξ) (r : TopologicalSpace X) (pr : @PolishSpace X r)
    {B : Set (Set X)} (hb : @IsTopologicalBasis X r B)
    (ha : ∀ b ∈ B, @Additive X t ξ b) (s : Set X) (hs : @IsOpen X r s) : @Additive X t ξ s := by
  obtain ⟨D, hd, hc, eq⟩ := by
    letI := r
    exact hb.exists_countable_biUnion_of_isOpen hs
  rw [eq]
  rcases D.eq_empty_or_nonempty with rfl | hn
  · simpa using @oldOpen X t p ξ h _ (@isOpen_empty X t)
  obtain ⟨f,rfl⟩ := hc.exists_eq_range hn
  rw [biUnion_range]
  exact @additive_iUnion X t ξ h f fun i => ha _ (hd (mem_range_self i))

private theorem joinRank {ι : Type*} [Countable ι] (h : 1 ≤ ξ)
    (T : ι → TopologicalSpace X) (hl : ∀ i, T i ≤ t)
    (hp : ∀ i, @PolishSpace X (T i))
    (ha : ∀ i s, @IsOpen X (T i) s → @Additive X t ξ s) :
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ (∀ i, r ≤ T i) ∧
      ∀ s, @IsOpen X r s → @Additive X t ξ s := by
  classical
  let R := fun i : Option ι => i.elim t T
  have pol : ∀ i, @PolishSpace X (R i) := Option.forall.2 ⟨p,hp⟩
  have rank : ∀ i s, @IsOpen X (R i) s → @Additive X t ξ s :=
    Option.forall.2 ⟨fun _ => oldOpen h,ha⟩
  have pj : @PolishSpace X (⨅ i, R i) :=
    .iInf ⟨none, Option.forall.2 ⟨le_rfl,hl⟩⟩ pol
  refine ⟨_,iInf_le R none,pj,fun i => iInf_le R (some i),?_⟩
  choose B _ _ hb using fun i : Option ι =>
    letI := R i
    haveI := pol i
    exists_countable_basis X
  apply basisRank h _ pj (IsTopologicalBasis.iInf (t := R) (T := B) hb)
  rintro _ ⟨U,F,hU,rfl⟩
  induction F using Finset.induction_on with
  | empty => simpa using oldOpen (X := X) h isOpen_univ
  | @insert i F _ ih =>
    rw [Finset.set_biInter_insert]
    exact additive_inter h (rank i _ (@IsTopologicalBasis.isOpen X (R i) _ _ (hb i) (hU i (by simp))))
      (ih fun j hj => hU j (Finset.mem_insert_of_mem hj))


private theorem splitClosed {s : Set X} (hs : IsClosed s) :
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ @IsOpen X r s ∧
      ∀ u, @IsOpen X r u → ∃ a b : Set X, @IsOpen X t a ∧ @IsOpen X t b ∧
        u = (a ∩ s) ∪ (b ∩ sᶜ) := by
  classical
  have : PolishSpace s := hs.polishSpace
  let d : Set X := sᶜ
  have : PolishSpace d := hs.isOpen_compl.polishSpace
  let f : s ⊕ d ≃ X := Equiv.Set.sumCompl s
  refine ⟨.coinduced f instTopologicalSpaceSum, ?_, ?_, ?_, ?_⟩
  · simp only [instTopologicalSpaceSum, coinduced_sup, coinduced_compose, sup_le_iff,
      ← continuous_iff_coinduced_le]
    exact ⟨continuous_subtype_val, continuous_subtype_val⟩
  · rw [← f.induced_symm]
    exact f.symm.polishSpace_induced
  · rw [isOpen_coinduced, isOpen_sum_iff]
    simp [preimage_preimage, f, d]
  intro u hu
  rw [isOpen_coinduced, isOpen_sum_iff] at hu
  have hl : IsOpen ((Subtype.val : s → X) ⁻¹' u) := hu.1
  have hr : IsOpen ((Subtype.val : d → X) ⁻¹' u) := hu.2
  obtain ⟨a,ha,ea⟩ := isOpen_induced_iff.mp hl
  obtain ⟨b,hb,eb⟩ := isOpen_induced_iff.mp hr
  refine ⟨a,b,ha,hb,?_⟩
  ext x
  by_cases hx : x ∈ s
  · simpa [hx] using (Set.ext_iff.mp ea ⟨x,hx⟩).symm
  · simpa [hx] using (Set.ext_iff.mp eb ⟨x,hx⟩).symm

private theorem splitRank (hη : 1 ≤ η) (e : η < ξ) {s : Set X}
    (hs : Multiplicative η s) {q : TopologicalSpace X}
    (lq : q ≤ t) (pq : @PolishSpace X q) (oq : @IsOpen X q sᶜ)
    (aq : ∀ u, @IsOpen X q u → @Additive X t η u) :
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ @IsOpen X r s ∧
      ∀ u, @IsOpen X r u → @Additive X t ξ u := by
  obtain ⟨r,lr,pr,os,cut⟩ := @splitClosed X q pq s (@isOpen_compl_iff X s q |>.mp oq)
  refine ⟨r,lr.trans lq,pr,os,?_⟩
  intro u hu
  obtain ⟨a,b,ha,hb,rfl⟩ := cut u hu
  letI : TopologicalSpace X := t
  have h := hη.trans e.le
  exact additive_union h
    (additive_inter h (additive_raise hη e (aq a ha)) (of_lower_mult hη e hs))
    (additive_inter h (additive_raise hη e (aq b hb)) (additive_raise hη e (aq _ oq)))

private theorem single (h : 1 ≤ ξ) {s : Set X} (hs : Additive ξ s) :
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ @IsOpen X r s ∧
      ∀ u, @IsOpen X r u → @Additive X t ξ u := by
  induction ξ using WellFoundedLT.induction generalizing s with
  | ind i ih =>
    rcases h.eq_or_lt with rfl | hi
    · exact ⟨t,le_rfl,p,additive_one.mp hs,fun _ => additive_one.mpr⟩
    obtain ⟨a,ha,rfl⟩ := (additive_iff hi).mp hs
    have pieces (n : ℕ) : ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧
        @IsOpen X r (a n) ∧ ∀ u, @IsOpen X r u → @Additive X t i u := by
      obtain ⟨j,hj,e,m⟩ := ha n
      obtain ⟨q,lq,pq,oq,aq⟩ := ih j e hj (s := (a n)ᶜ) m
      exact splitRank (t := t) hj e m lq pq oq aq
    choose T hl hp ho hr using pieces
    obtain ⟨r,l,p',lt',rank⟩ := joinRank hi.le T hl hp hr
    exact ⟨r,l,p',@isOpen_iUnion X ℕ r a (fun n => (ho n).mono (lt' n)),rank⟩

theorem refine : Expected.refine.{u} := by
  intro Y tY pY i hi _ S hc ha
  have : Countable S := hc.to_subtype
  choose T hl hp ho hr using fun s : S => single hi (ha s s.property)
  obtain ⟨r,l,pr,lt',rank⟩ := joinRank hi T hl hp hr
  exact ⟨r,l,pr,fun s hs => (ho ⟨s,hs⟩).mono (lt' ⟨s,hs⟩),rank⟩

end PC2D1.FND06.RankRefinement
