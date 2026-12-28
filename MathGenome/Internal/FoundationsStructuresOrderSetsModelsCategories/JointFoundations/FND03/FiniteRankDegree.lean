import Mathlib.Order.Fin.Tuple
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FiniteRankDegree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankOneDegree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Composition
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
universe u v
open private hensModel from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
open private refineLift from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Coarsening
open private degree_one from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart
namespace FiniteRankDegree
variable {K : Type u} [Field K] {A : ValuationSubring K}

private lemma chainBound {m : ℕ} (c : Fin (m+1) → AddSubgroup (Gamma A))
    (hc : StrictMono c) (co : ∀ i, Set.OrdConnected (c i : Set (Gamma A))) :
    (m : ℕ∞) ≤ valuationRank A :=
  le_iSup_of_le m (le_iSup_of_le ⟨c,hc,co⟩ le_rfl)

private lemma zeroGroup (r : valuationRank A = 0) (g : Gamma A) : g = 0 := by
  by_contra h
  have lt : (⊥ : AddSubgroup (Gamma A)) < ⊤ :=
    lt_of_le_not_ge le_top fun e => h (e (show g ∈ (⊤ : AddSubgroup (Gamma A)) from trivial))
  have b := chainBound (A := A) (m := 1) (Fin.cons ⊥ (fun _ => ⊤))
    (Fin.strictMono_cons.mpr ⟨fun _ => lt, fun i j l => False.elim (by omega)⟩)
    (by
      intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact Set.ordConnected_singleton
      | succ => rw [Fin.cons_succ]; exact Set.ordConnected_univ)
  simp [r] at b

private def reduction (r : valuationRank A = 0) : K ≃+* Residue A := by
  have mem (x : K) : x ∈ A := by
    by_cases e : x = 0
    · exact e.symm ▸ A.zero_mem
    let a := Units.mk0 x e
    change (a : K) ∈ A
    rw [mem_iff_value_nonneg,value_unit,zeroGroup r (finiteValue A a)]
    exact le_rfl
  let f : K →+* Residue A := {
    toFun := residue A
    map_zero' := (residue_arithmetic A).1
    map_one' := (residue_arithmetic A).2.1
    map_mul' := fun x y => ((residue_arithmetic A).2.2 ⟨x,mem x⟩ ⟨y,mem y⟩).2.1
    map_add' := fun x y => ((residue_arithmetic A).2.2 ⟨x,mem x⟩ ⟨y,mem y⟩).1 }
  exact RingEquiv.ofBijective f ⟨f.injective,residue_surj A⟩

private lemma trivialDegree (r : valuationRank A = 0) : Defectless A := by
  intro L _ _ B i fin
  have s := (algebraicRank i).trans r
  have e : ramificationIndex i = 1 := by
    apply AddSubgroup.index_eq_one.mpr
    apply eq_top_iff.mpr
    intro g _
    rw [zeroGroup s g]
    exact AddSubgroup.zero_mem _
  let := (residueMap i).toAlgebra
  rw [DegreeEquality,e,one_mul]
  apply Algebra.finrank_eq_of_equiv_equiv (reduction r) (reduction s)
  exact RingHom.ext (fun x => residueMap_residue i x)

private lemma middle (r : 1 < valuationRank A) :
    ∃ D : AddSubgroup (Gamma A), ⊥ < D ∧ D < ⊤ ∧ Set.OrdConnected (D : Set (Gamma A)) := by
  by_contra h
  apply r.not_ge
  refine iSup_le fun m => iSup_le fun ⟨c,hc,co⟩ => ?_
  by_cases l : m ≤ 1
  · exact_mod_cast l
  let j : Fin (m+1) := ⟨1,by omega⟩
  exact False.elim (h ⟨c j,lt_of_le_of_lt bot_le (hc (show 0 < j by change (0 : ℕ) < 1; decide)),
    lt_of_lt_of_le (hc (show j < Fin.last m by change 1 < m; omega)) le_top,co j⟩)

/-- Pull chains back along the quotient and prepend the bottom subgroup.
For the induced valuation, map chains into the convex kernel and append the top. -/
private lemma splitRank {n : ℕ} (r : 1 < valuationRank A)
    (b : valuationRank A ≤ ↑(n+1 : ℕ)) :
    ∃ (W : ValuationSubring K) (U : ValuationSubring (Residue W)),
      Composite A W U ∧ valuationRank W ≤ n ∧ valuationRank U ≤ n := by
  obtain ⟨D,lo,hi,co⟩ := middle r
  obtain ⟨W,l,e,_,eq⟩ := coarsen A D (fun _ _ _ a d x y => co.out a d ⟨x,y⟩)
  obtain ⟨U,h,_⟩ := induce A W l
  obtain ⟨p,i,ps,pm,im,ir,cv,pe,_⟩ := compositionValues h
  have ker : p.ker = D := by
    ext g
    obtain ⟨x,rfl⟩ := finiteValue_surjective A g
    rw [AddMonoidHom.mem_ker,pe,← eq,← map_zero e,e.injective.eq_iff]
    exact QuotientAddGroup.eq_zero_iff _
  have dec {m : ℕ} (c : Fin (m+2) → AddSubgroup (Gamma A)) (hc : StrictMono c)
      (oc : ∀ j, Set.OrdConnected (c j : Set (Gamma A))) : (m : ℕ∞) ≤ n := by
    have t : m+1 ≤ n+1 := Nat.cast_le.mp ((chainBound c hc oc).trans b)
    exact Nat.cast_le.mpr (by omega)
  refine ⟨W,U,h,?_,?_⟩
  · refine iSup_le fun m => iSup_le fun ⟨c,hc,oc⟩ => ?_
    let f := fun j => (c j).comap p
    apply dec (Fin.cons ⊥ f)
    · refine Fin.strictMono_cons.mpr ⟨fun j => lo.trans_le ?_,?_⟩
      · rw [← ker]
        intro x hx
        exact show p x ∈ c j from (show p x = 0 from hx).symm ▸ (c j).zero_mem
      · intro a d ad
        exact lt_of_le_not_ge ((AddSubgroup.comap_le_comap_of_surjective ps).mpr (hc ad).le)
          (fun le => (hc ad).not_ge ((AddSubgroup.comap_le_comap_of_surjective ps).mp le))
    · intro j
      cases j using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact Set.ordConnected_singleton
      | succ j =>
        rw [Fin.cons_succ]
        constructor
        intro x hx y hy z hz
        exact (oc j).out (show p x ∈ c j from hx) (show p y ∈ c j from hy)
          ⟨pm hz.1,pm hz.2⟩
  · refine iSup_le fun m => iSup_le fun ⟨c,hc,oc⟩ => ?_
    let f := fun j => (c j).map i
    have fm : StrictMono f := by
      intro a d ad
      exact lt_of_le_not_ge ((AddSubgroup.map_le_map_iff_of_injective im.injective).mpr (hc ad).le)
        (fun le => (hc ad).not_ge ((AddSubgroup.map_le_map_iff_of_injective im.injective).mp le))
    have small (j) : f j < ⊤ := by
      refine lt_of_le_of_lt ?_ hi
      rw [← ker,← ir]
      rintro _ ⟨x,_,rfl⟩
      exact ⟨x,rfl⟩
    apply dec (Fin.snoc f ⊤)
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]; exact small _
      | cast j =>
        rw [← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.snoc_castSucc]
        exact fm Fin.castSucc_lt_succ
    · intro j
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact Set.ordConnected_univ
      | cast j =>
        rw [Fin.snoc_castSucc]
        constructor
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z hz
        have mem (a) : i a ∈ p.ker := ir ▸ (show i a ∈ i.range from ⟨a,rfl⟩)
        have hz' := cv _ z _ (mem x) (mem y) hz.1 hz.2
        rw [← ir] at hz'
        obtain ⟨a,rfl⟩ := hz'
        exact ⟨a,(oc j).out hx hy ⟨im.le_iff_le.mp hz.1,im.le_iff_le.mp hz.2⟩,rfl⟩

variable {F H : Type v} [Field F] [Field H] [Algebra K F] [Algebra F H]
  {B : ValuationSubring F} {C : ValuationSubring H}

private lemma algebraicDegree [IsAlgClosed K] (td : Algebra.trdeg K F = 0)
    (h : IsHenselization.{v,v,v} B C) : Defectless C := by
  have := trdeg_eq_zero_iff.mp td
  have := h.1
  let := ((algebraMap F H).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F H := IsScalarTower.of_algebraMap_eq' rfl
  have := Algebra.IsAlgebraic.trans K F H
  intro L _ _ D j fin
  let := ((algebraMap H L).comp (algebraMap K H)).toAlgebra
  have : IsScalarTower K H L := IsScalarTower.of_algebraMap_eq' rfl
  have := Algebra.IsAlgebraic.trans K H L
  apply degree_one j
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  refine ⟨(algebraMap H L).injective, fun x => ?_⟩
  obtain ⟨y,hy⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := L)).2 x
  exact ⟨algebraMap K H y,hy⟩

private lemma restrictStages (i : IsValuedEmbedding A B (algebraMap K F))
    {T : ValuationSubring F} {V : ValuationSubring (Residue T)} (c : Composite B T V) :
    ∃ (W : ValuationSubring K) (U : ValuationSubring (Residue W))
      (a : IsValuedEmbedding W T (algebraMap K F)),
      Composite A W U ∧ IsValuedEmbedding U V (residueMap a) := by
  let W := T.comap (algebraMap K F)
  have a : IsValuedEmbedding W T (algebraMap K F) := extends_iff_comap.mpr rfl
  have l : A ≤ W := fun x hx => c.le ((i.mem_iff x).mp hx)
  obtain ⟨U,d,_⟩ := induce A W l
  exact ⟨W,U,a,d,(refineLift d c a).mp i⟩

private lemma smallRank [IsAlgClosed K] (i : IsValuedEmbedding A B (algebraMap K F))
    (fg : ValuedFunctionField i) (td : Algebra.trdeg K F = 1)
    (nd : NoTranscendenceDefect i) (h : IsHenselization.{v,v,v} B C)
    (r : valuationRank B ≤ 1) : Defectless C := by
  by_cases z : valuationRank B = 0
  · have := h.1
    exact trivialDegree ((algebraicRank h.2.1).trans z)
  have eq := le_antisymm r (Order.one_le_iff_ne_zero.mpr z)
  obtain ⟨p,hp⟩ := CharP.exists (Residue B)
  rcases CharP.char_is_prime_or_zero (Residue B) p with pr | rfl
  · exact (rankOneDegree i p pr hp eq fg td nd h).2.2
  · have := CharP.charP_to_charZero (Residue B)
    have cz := charZero_of_injective_ringHom (residueMap h.2.1).injective
    exact fun _ _ _ _ j => charZero_degree j h.2.2.1 cz

/-- The residue extension can have transcendence degree zero, so the induction
includes both algebraic extensions and function fields of degree one. -/
private lemma bounded (n : ℕ) :
    ∀ {K : Type u} [Field K] [IsAlgClosed K]
      {F H : Type v} [Field F] [Field H] [Algebra K F] [Algebra F H]
      {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring H}
      (i : IsValuedEmbedding A B (algebraMap K F)),
      valuationRank B ≤ n → ValuedFunctionField i → Algebra.trdeg K F ≤ 1 →
      NoTranscendenceDefect i → IsHenselization.{v,v,v} B C → Defectless C := by
  induction n with
  | zero =>
    intro K _ _ F H _ _ _ _ A B C i r fg td nd h
    have := h.1
    exact trivialDegree ((algebraicRank h.2.1).trans (le_antisymm (by simpa using r) bot_le))
  | succ n ih =>
    intro K _ _ F H _ _ _ _ A B C i r fg td nd h
    by_cases z : Algebra.trdeg K F = 0
    · exact algebraicDegree z h
    have eq := le_antisymm td (Cardinal.one_le_iff_pos.mpr (pos_of_ne_zero z))
    rcases le_or_gt (valuationRank B) 1 with l|l
    · exact smallRank i fg eq nd h l
    obtain ⟨T,V,c,rt,rv⟩ := splitRank l r
    obtain ⟨W,U,a,d,b⟩ := restrictStages i c
    let s : Stages W U (algebraMap K F) := ⟨T,a,V,b⟩
    obtain ⟨na,fb,nb⟩ := stagesEquality i s d c fg nd
    let := (residueMap a).toAlgebra
    have := residue_isAlgClosed W
    have t : Algebra.trdeg (Residue W) (Residue T) ≤ 1 := by
      change Algebra.trdeg K F = rationalRank a + Algebra.trdeg (Residue W) (Residue T) at na
      exact (le_add_self).trans (na.ge.trans td)
    obtain ⟨G,_,_,P,hp,_⟩ := hensModel T
    obtain ⟨M,_,_,Q,hq,_⟩ := hensModel V
    exact defectless_composite_henselization c h hp hq
      (ih a rt fg td na hp) (ih b rv fb t nb hq)

end FiniteRankDegree

theorem finiteRankDegree : Laws.finiteRankDegree.{u,v} := by
  intro K _ _ F H _ _ _ _ A B C i r fg td nd h
  have rr : rationalRank i ≤ (↑(1 : ℕ) : Cardinal) := by
    let := (residueMap i).toAlgebra
    change Algebra.trdeg K F = rationalRank i + Algebra.trdeg (Residue A) (Residue B) at nd
    rw [Nat.cast_one,← td,nd]
    exact le_self_add
  have b := rankBound i 1 rr
  rw [← ENat.natCast_toNat r.ne,← Nat.cast_add] at b
  exact FiniteRankDegree.bounded _ i b fg td.le nd h

end JointFoundations.FND03.Valued
