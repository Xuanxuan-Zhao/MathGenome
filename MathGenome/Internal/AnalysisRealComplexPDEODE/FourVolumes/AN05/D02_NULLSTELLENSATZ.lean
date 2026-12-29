import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Radical
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.Order.Preorder.Finite
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_NULLSTELLENSATZ

open Filter Topology
namespace FourVolumes.AN05

namespace GermGeometry
variable {n : ℕ} {S T U : OriginGerm n}
local notation "I" => germVanishingIdeal

lemma equations (S : OriginGerm n) :
    ∃ k : ℕ, ∃ g : Fin k → Cn n → ℂ, RepresentsGerm S (Sheets.locus g) ∧
      ∀ i, ∃ f ∈ I S, (g i : Germ (𝓝 (0 : Cn n)) ℂ) = f.val := by
  obtain ⟨W,Z,hW,hZ,e⟩ := S.property
  obtain ⟨V,o,h,_,k,g,hg,E⟩ := hZ.2.2 _ hW
  have he : RepresentsGerm S (Sheets.locus g) := by
    unfold RepresentsGerm
    rw [← e, Germ.coe_eq]
    exact (o.eventually_mem h).mono fun z hz => propext (E z hz).symm
  refine ⟨k,g,he,fun i => ⟨⟨_,g i,⟨V,o,h,hg i⟩,rfl⟩,?_,rfl⟩⟩
  change Germ.LiftRel (fun p c => p → c = 0) S.val (g i : Germ (𝓝 (0 : Cn n)) ℂ)
  rw [← show _ = S.val from he]
  exact Eventually.of_forall fun _ hx => hx i

lemma anti (h : S ≤ T) : I T ≤ I S := by
  intro f hf
  obtain ⟨_,A,_,_,e⟩ := S.property
  obtain ⟨_,B,_,_,d⟩ := T.property
  obtain ⟨g,_,r⟩ := f.property
  change S.val ≤ T.val at h
  change Germ.LiftRel (fun p c => p → c = 0) T.val f.val at hf
  change Germ.LiftRel (fun p c => p → c = 0) S.val f.val
  rw [← e, ← d, Germ.coe_le] at h
  rw [← d, ← r, Germ.liftRel_coe] at hf
  rw [← e, ← r, Germ.liftRel_coe]
  exact (h.and hf).mono fun _ hx ha => hx.2 (hx.1 ha)

lemma union_le (h : I T * I U ≤ I S) : S.val ≤ T.val ⊔ U.val := by
  obtain ⟨_,A,_,_,e⟩ := S.property
  obtain ⟨k,g,hg,G⟩ := equations T
  obtain ⟨l,f,hf,F⟩ := equations U
  have H : ∀ᶠ x in 𝓝 (0 : Cn n), ∀ i j, x ∈ A → g i x * f j x = 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    obtain ⟨a,ha,ea⟩ := G i
    obtain ⟨b,hb,eb⟩ := F j
    have t := h (Ideal.mul_mem_mul ha hb)
    change Germ.LiftRel (fun p c => p → c = 0) S.val (a.val * b.val) at t
    rw [← e, ← ea, ← eb] at t
    exact t
  unfold RepresentsGerm at hg hf
  rw [← e, ← hg, ← hf]
  apply H.mono
  intro x hx hA
  change (∀ i, g i x = 0) ∨ (∀ j, f j x = 0)
  by_cases p : ∀ i, g i x = 0
  · exact .inl p
  push Not at p
  obtain ⟨i,hi⟩ := p
  exact .inr fun j => (mul_eq_zero.mp (hx i j hA)).resolve_left hi

lemma rev (h : I T ≤ I S) : S ≤ T := by
  exact (union_le (T := T) (U := T) (Ideal.mul_le_right.trans h)).trans (sup_le le_rfl le_rfl)

lemma zeroSelf (S : OriginGerm n) : IsZeroGermOf (I S) S :=
  ⟨show I S ≤ I S from le_rfl,fun _ h => rev h⟩

end GermGeometry
open GermGeometry

theorem germDCC : Expected.germDCC := by
  intro n
  let := (isNoetherianRing_iff_ideal_fg (Rn n)).2 (germNoetherian n)
  exact Subrelation.wf (fun {S T} (h : S < T) =>
    show germVanishingIdeal T < germVanishingIdeal S from
      lt_of_le_not_ge (anti h.le) (fun k => h.not_ge (rev k)))
    (InvImage.wf germVanishingIdeal wellFounded_gt)

namespace GermGeometry
variable {n : ℕ} {S T U : OriginGerm n}
local notation "I" => germVanishingIdeal

/-- An equation that does not vanish on a germ cuts out a proper subgerm. -/
lemma properCut {A : Set (Cn n)} (e : RepresentsGerm S A) (a : Rn n) (ha : a ∉ I S) :
    ∃ (f : Cn n → ℂ) (T : OriginGerm n), (f : Germ (𝓝 (0 : Cn n)) ℂ) = a.val ∧
      T < S ∧ RepresentsGerm T {x | x ∈ A ∧ f x = 0} := by
  obtain ⟨f,⟨W,oW,w,hf⟩,ef⟩ := a.property
  obtain ⟨V,Z,v,hZ,ez⟩ := S.property
  obtain ⟨D,oD,d,_,k,g,hg,E⟩ := hZ.2.2 _ v
  let U := D ∩ W
  have o : IsOpen U := oD.inter oW
  let B := {x | x ∈ A ∧ f x = 0}
  let R := {x | x ∈ U ∧ x ∈ Z ∧ f x = 0}
  have r : IsAnalyticSubset U R := by
    let F : Fin (k+1) → Cn n → ℂ := Fin.cons f g
    refine ⟨o,fun _ h => h.1,fun x hx => ⟨U,o,hx,Set.Subset.rfl,k+1,F,?_,?_⟩⟩
    · intro i
      apply (holomorphicIff o).mpr
      cases i using Fin.cases with
      | zero => exact ((holomorphicIff oW).mp hf).mono Set.inter_subset_right
      | succ j => exact ((holomorphicIff oD).mp (hg j)).mono Set.inter_subset_left
    · intro y hy
      change (y ∈ U ∧ y ∈ Z ∧ f y = 0) ↔ ∀ i, F i y = 0
      simp only [hy,true_and,E y hy.1,Fin.forall_fin_succ,F,Fin.cons_zero,Fin.cons_succ]
      exact and_comm
  unfold RepresentsGerm at e
  have eq : ((fun x => x ∈ R) : Germ (𝓝 (0 : Cn n)) Prop) = (fun x => x ∈ B) := by
    apply Germ.coe_eq.mpr
    filter_upwards [o.mem_nhds (show (0 : Cn n) ∈ U from ⟨d,w⟩),
      Germ.coe_eq.mp (ez.trans e.symm)] with x hx eqx
    change (x ∈ U ∧ x ∈ Z ∧ f x = 0) = (x ∈ A ∧ f x = 0)
    change (x ∈ Z) = (x ∈ A) at eqx
    simp only [hx,true_and,eqx]
  let T : OriginGerm n := ⟨_,U,R,⟨d,w⟩,r,eq⟩
  refine ⟨f,T,ef,lt_of_le_not_ge ?_ ?_,rfl⟩
  · change T.val ≤ S.val
    rw [← e]
    exact Eventually.of_forall fun _ h => h.1
  · intro l
    apply ha
    apply anti l
    change Germ.LiftRel (fun p c => p → c = 0) T.val a.val
    rw [← ef]
    exact Eventually.of_forall fun _ h => h.2

/-- Descend by one equation at a time. Every common zero germ remains
inside the current germ, so termination yields a greatest one. -/
lemma existsZero (J : Ideal (Rn n)) : ∃! S : OriginGerm n, IsZeroGermOf J S := by
  let C := {T : OriginGerm n | J ≤ I T}
  have step (S : OriginGerm n) (h : S ∈ upperBounds C) : ∃ W, IsGreatest C W := by
    induction S using (germDCC n).induction with
    | h S ih =>
      by_cases k : J ≤ I S
      · exact ⟨S,k,h⟩
      obtain ⟨a,ha,hn⟩ := Set.not_subset.mp (show ¬ (J : Set (Rn n)) ⊆ I S from k)
      obtain ⟨_,A,_,_,e⟩ := S.property
      obtain ⟨f,T,ef,t,et⟩ := properCut (A := A) (S := S) e a hn
      apply ih T t
      intro U hu
      have l : U.val ≤ S.val := h hu
      have v : Germ.LiftRel (fun p c => p → c = 0) U.val a.val := hu ha
      obtain ⟨_,B,_,_,b⟩ := U.property
      rw [← b,← e,Germ.coe_le] at l
      rw [← b,← ef,Germ.liftRel_coe] at v
      change U.val ≤ T.val
      unfold RepresentsGerm at et
      rw [← b,← et]
      exact (l.and v).mono fun _ q hx => ⟨q.1 hx,q.2 hx⟩
  have full : IsAnalyticSubset (Set.univ : Set (Cn n)) Set.univ := by
    refine ⟨isOpen_univ,Set.Subset.rfl,fun x hx =>
      ⟨_,isOpen_univ,hx,Set.Subset.rfl,0,Fin.elim0,fun i => Fin.elim0 i,?_⟩⟩
    exact fun _ _ => ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  let V : OriginGerm n := ⟨_,Set.univ,Set.univ,trivial,full,rfl⟩
  have upper : V ∈ upperBounds C := by
    intro T _
    obtain ⟨_,B,_,_,b⟩ := T.property
    change T.val ≤ V.val
    rw [← b]
    exact Eventually.of_forall fun _ _ => trivial
  obtain ⟨W,w⟩ := step V upper
  exact ⟨W,w,fun _ h => IsGreatest.unique h w⟩

lemma emptyOfTop (S : OriginGerm n) (h : IsZeroGermOf ⊤ S) : RepresentsGerm S ∅ := by
  have one : (1 : Rn n) ∈ I S := h.1 (show (1 : Rn n) ∈ (⊤ : Ideal (Rn n)) from trivial)
  obtain ⟨_,A,_,_,e⟩ := S.property
  change Germ.LiftRel (fun p c => p → c = 0) S.val
    ((fun _ : Cn n => (1 : ℂ)) : Germ (𝓝 (0 : Cn n)) ℂ) at one
  rw [← e,Germ.liftRel_coe] at one
  unfold RepresentsGerm
  rw [← e,Germ.coe_eq]
  exact one.mono fun _ hx => propext ⟨False.elim,fun ha => one_ne_zero (hx ha)⟩

/-- The order-theoretic finite join really is the germ of the union,
including for the empty family. No compatibility of representatives is needed. -/
lemma finiteUnion {B : Set (OriginGerm n)}
    (fin : B.Finite) (Z : OriginGerm n → Set (Cn n))
    (repZ : ∀ T ∈ B, RepresentsGerm T (Z T)) :
    ∃ W : OriginGerm n, RepresentsGerm W (⋃ T ∈ B, Z T) := by
  induction B, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨W,w,_⟩ := existsZero (⊤ : Ideal (Rn n))
    exact ⟨W,by simpa using emptyOfTop W w⟩
  | @insert T B _ _ ih =>
    obtain ⟨U,u⟩ := ih (fun R h => repZ R (Set.mem_insert_of_mem _ h))
    obtain ⟨W,w,_⟩ := existsZero (I T * I U)
    have t : T ≤ W := w.2 (show I T * I U ≤ I T from Ideal.mul_le_left)
    have l : U ≤ W := w.2 (show I T * I U ≤ I U from Ideal.mul_le_right)
    have e : W.val = T.val ⊔ U.val := le_antisymm
      (union_le (T := T) (U := U) (S := W) w.1) (sup_le t l)
    have r := repZ T (Set.mem_insert _ _)
    refine ⟨W,?_⟩
    unfold RepresentsGerm at u r ⊢
    rw [Set.biUnion_insert,e,← r,← u]
    rfl

lemma lub_iff_union {B : Set (OriginGerm n)}
    (fin : B.Finite) (Z : OriginGerm n → Set (Cn n))
    (repZ : ∀ T ∈ B, RepresentsGerm T (Z T)) :
    IsLUB B S ↔ RepresentsGerm S (⋃ T ∈ B, Z T) := by
  obtain ⟨W,w⟩ := finiteUnion fin Z repZ
  unfold RepresentsGerm at w repZ ⊢
  have lub : IsLUB B W := by
    constructor
    · intro T h
      change T.val ≤ W.val
      rw [← repZ T h,← w]
      exact Eventually.of_forall fun x hx => Set.mem_biUnion h hx
    · intro U hu
      obtain ⟨_,A,_,_,e⟩ := U.property
      have H : ∀ᶠ x in 𝓝 (0 : Cn n), ∀ T ∈ B, x ∈ Z T → x ∈ A := by
        apply (eventually_all_finite fin).mpr
        intro T ht
        have q : T.val ≤ U.val := hu ht
        rw [← repZ T ht,← e] at q
        exact q
      change W.val ≤ U.val
      rw [← w,← e]
      apply H.mono
      intro x hx h
      obtain ⟨T,k⟩ := Set.mem_iUnion.mp h
      obtain ⟨t,k⟩ := Set.mem_iUnion.mp k
      exact hx T t k
  rw [w]
  exact ⟨fun h => congrArg Subtype.val (lub.unique h),fun e => (Subtype.ext e : W = S) ▸ lub⟩

lemma primeIff (S : OriginGerm n) : IrreducibleGerm S ↔ (I S).IsPrime := by
  obtain ⟨_,A,_,_,e⟩ := S.property
  constructor
  · intro h
    constructor
    · intro q
      have one : (1 : Rn n) ∈ I S := q.symm ▸ (show (1 : Rn n) ∈ (⊤ : Ideal (Rn n)) from trivial)
      change Germ.LiftRel (fun p c => p → c = 0) S.val
        ((fun _ : Cn n => (1 : ℂ)) : Germ (𝓝 (0 : Cn n)) ℂ) at one
      rw [← e,Germ.liftRel_coe] at one
      apply h.1
      rw [← e]
      apply Germ.coe_eq.mpr
      exact one.mono fun _ hx => propext ⟨fun ha => one_ne_zero (hx ha),False.elim⟩
    intro a b hab
    by_contra! bad
    obtain ⟨f,T,ef,t,et⟩ := properCut (S := S) (A := A) e a bad.1
    obtain ⟨g,U,eg,u,eu⟩ := properCut (S := S) (A := A) e b bad.2
    apply h.2 T U t u
    change Germ.LiftRel (fun p c => p → c = 0) S.val (a.val * b.val) at hab
    rw [← e,← ef,← eg] at hab
    change ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ A → f x * g x = 0 at hab
    unfold RepresentsGerm at et eu
    rw [← et,← eu,← e,Germ.map₂_coe,Germ.coe_eq]
    apply hab.mono
    intro x hx
    apply propext
    change (x ∈ A ∧ f x = 0) ∨ (x ∈ A ∧ g x = 0) ↔ x ∈ A
    rw [← and_or_left]
    exact ⟨And.left,fun p => ⟨p,mul_eq_zero.mp (hx p)⟩⟩
  · intro p
    constructor
    · intro q
      apply p.ne_top
      apply top_unique
      intro a _
      change Germ.LiftRel (fun p c => p → c = 0) S.val a.val
      obtain ⟨f,_,ef⟩ := a.property
      rw [q, ← ef]
      exact Eventually.of_forall fun _ h => False.elim h
    intro T U t u q
    have l : I T ⊓ I U ≤ I S := by
      intro a ha
      obtain ⟨_,B,_,_,b⟩ := T.property
      obtain ⟨_,C,_,_,c⟩ := U.property
      obtain ⟨f,_,ef⟩ := a.property
      have hT := ha.1
      have hU := ha.2
      change Germ.LiftRel (fun p c => p → c = 0) T.val a.val at hT
      change Germ.LiftRel (fun p c => p → c = 0) U.val a.val at hU
      change Germ.LiftRel (fun p c => p → c = 0) S.val a.val
      rw [← b,← ef,Germ.liftRel_coe] at hT
      rw [← c,← ef,Germ.liftRel_coe] at hU
      rw [← q,← b,← c,← ef]
      exact (hT.and hU).mono fun _ h hx => Or.elim hx h.1 h.2
    exact (p.inf_le.mp l).elim (fun k => t.not_ge (rev k)) (fun k => u.not_ge (rev k))

end GermGeometry

theorem localNullstellensatz
    : Expected.localNullstellensatz := by
  intro n J
  obtain ⟨S,hS,_⟩ := existsZero J
  exact ⟨S,hS,analyticRadical J S hS⟩

theorem germPrimeCorrespondence
    : Expected.germPrimeCorrespondence := by
  refine ⟨fun S => primeIff S, ?_⟩
  intro n P p
  obtain ⟨S,s,uniq⟩ := existsZero P
  have e := (analyticRadical _ _ s).trans p.radical
  exact ⟨S,⟨(primeIff S).mpr (e.symm ▸ p),s,e⟩,fun T t => uniq T t.2.1⟩

namespace GermGeometry
variable {n : ℕ} {S T U : OriginGerm n}
local notation "I" => germVanishingIdeal

lemma branchMinimal :
    GermBranch S T ↔ I T ∈ (I S).minimalPrimes := by
  constructor
  · rintro ⟨t,l,m⟩
    refine ⟨⟨(primeIff T).mp t,anti l⟩,?_⟩
    intro P hp k
    obtain ⟨W,⟨w,_,e⟩,_⟩ := germPrimeCorrespondence.2 P hp.1
    rw [← e] at k
    have j : W ≤ S := rev (e.symm ▸ hp.2 : I S ≤ I W)
    rw [← e,m W w (rev k) j]
  · intro h
    refine ⟨(primeIff T).mpr h.1.1,rev h.1.2,?_⟩
    intro U u l k
    exact le_antisymm (rev (h.2 ⟨(primeIff U).mp u,anti k⟩ (anti l))) l

lemma containsMember {B : Set (OriginGerm n)}
    (fin : B.Finite) (lub : IsLUB B S) (p : (I T).IsPrime) (l : T ≤ S) :
    ∃ U ∈ B, T ≤ U := by
  classical
  obtain ⟨W,w,_⟩ := existsZero (fin.toFinset.inf (fun U => I U))
  have k : S ≤ W := lub.2 fun U h => w.2 (show fin.toFinset.inf (fun V => I V) ≤ I U from
    Finset.inf_le (f := fun V => I V) (fin.mem_toFinset.mpr h))
  obtain ⟨U,hU,q⟩ := p.inf_le'.mp (w.1.trans (anti (l.trans k)))
  exact ⟨U,fin.mem_toFinset.mp hU,rev q⟩

lemma finiteDecomposition (S : OriginGerm n) :
    ∃ B : Set (OriginGerm n), B.Finite ∧ IsLUB B S ∧ ∀ T ∈ B, IrreducibleGerm T := by
  induction S using (germDCC n).induction with
  | h S ih =>
    by_cases e : S.val = Germ.const False
    · refine ⟨∅,Set.finite_empty,⟨fun _ h => h.elim,?_⟩,fun _ h => h.elim⟩
      intro T _
      change S.val ≤ T.val
      rw [e]
      exact bot_le
    by_cases h : IrreducibleGerm S
    · exact ⟨{S},Set.finite_singleton _,isLUB_singleton,by simpa using h⟩
    have split := mt (fun k => (show IrreducibleGerm S from ⟨e,k⟩)) h
    push Not at split
    obtain ⟨T,U,t,u,q⟩ := split
    obtain ⟨B,fin,b,i⟩ := ih T t
    obtain ⟨C,f,c,j⟩ := ih U u
    refine ⟨B ∪ C,fin.union f,⟨?_,?_⟩,fun V v => v.elim (i V) (j V)⟩
    · intro V v
      exact v.elim (fun l => (b.1 l).trans t.le) (fun l => (c.1 l).trans u.le)
    · intro V v
      have l : T ≤ V := b.2 fun _ k => v (.inl k)
      have r : U ≤ V := c.2 fun _ k => v (.inr k)
      change S.val ≤ V.val
      rw [← q]
      exact sup_le l r

end GermGeometry

theorem uniqueBranches : Expected.uniqueBranches := by
  intro n S
  obtain ⟨C,f,c,i⟩ := finiteDecomposition S
  let B := {T | GermBranch S T}
  have fin : B.Finite := by
    apply f.subset
    intro T t
    obtain ⟨U,u,l⟩ := containsMember f c ((primeIff T).mp t.1) t.2.1
    exact (t.2.2 U (i U u) l (c.1 u)) ▸ u
  have lub : IsLUB B S := by
    refine ⟨fun T h => h.2.1,?_⟩
    intro V v
    apply c.2
    intro T t
    obtain ⟨U,l,u,m⟩ := f.exists_le_maximal t
    apply l.trans
    apply v
    refine ⟨i U u,c.1 u,?_⟩
    intro W w k s
    obtain ⟨R,r,a⟩ := containsMember f c ((primeIff W).mp w) s
    exact le_antisymm (a.trans (m r (k.trans a))) k
  refine ⟨⟨fin,lub,fun T t => t.1,fun T t U u k => (t.2.2 U u.1 k u.2.1).symm⟩,?_⟩
  rintro C ⟨c,m,i,a⟩
  apply Set.Subset.antisymm
  · intro T t
    obtain ⟨U,u,l⟩ := containsMember fin lub ((primeIff T).mp (i T t)) (m.1 t)
    obtain ⟨V,v,k⟩ := containsMember c m ((primeIff U).mp u.1) u.2.1
    have e := a T t V v (l.trans k)
    exact (le_antisymm l (k.trans e.ge)).symm ▸ u
  · intro T t
    obtain ⟨U,u,l⟩ := containsMember c m ((primeIff T).mp t.1) t.2.1
    exact (t.2.2 U (i U u) l (m.1 u)) ▸ u

end FourVolumes.AN05

namespace FourVolumes.AN05.GermGeometry
open Sheets
variable {n d k : ℕ} {Z W Y : Set (Cn n)} {x : Cn n}

lemma mapDiff {f : Cn n → Cn d} (h : HolomorphicMapOn f Z) (hx : x ∈ Z) :
    DifferentiableAt ℂ f x :=
  ((holomorphicMapIff h.1).mp h).differentiableAt (h.1.mem_nhds hx)

lemma dimLE (r : ReducedRegularAt Z x d) (s : ReducedRegularAt W x k)
    (e : ∀ᶠ y in 𝓝 x, y ∈ Z → y ∈ W) : d ≤ k := by
  obtain ⟨xz,U,V,f,g,xu,F,G,a,b,c,l⟩ := r
  obtain ⟨xw,A,B,p,q,xa,P,Q,i,j,m,o⟩ := s
  have v := a (show x ∈ U ∩ Z from ⟨xu,xz⟩)
  have gx : g (f x) = x := c ⟨xu,xz⟩
  have qx : q (p x) = x := m ⟨xa,xw⟩
  have dg := mapDiff G v
  have dp := mapDiff P xa
  have dq := mapDiff Q (i (show x ∈ A ∩ W from ⟨xa,xw⟩))
  have df := mapDiff F xu
  have h : DifferentiableAt ℂ (p ∘ g) (f x) :=
    DifferentiableAt.comp _ (by rw [gx]; exact dp) dg
  have u : DifferentiableAt ℂ (f ∘ q) ((p ∘ g) (f x)) := by
    rw [Function.comp_apply,gx]
    exact DifferentiableAt.comp _ (by rw [qx]; exact df) dq
  have t : Tendsto g (𝓝 (f x)) (𝓝 x) := by simpa only [gx] using dg.continuousAt.tendsto
  have eq : id =ᶠ[𝓝 (f x)] (f ∘ q) ∘ (p ∘ g) := by
    filter_upwards [G.1.mem_nhds v,t (P.1.mem_nhds xa),t.eventually e] with y hy hy' hy''
    change y = f (q (p (g y)))
    rw [m (show g y ∈ A ∩ W from ⟨hy',hy'' (b hy).2⟩),l hy]
  have D := ((u.hasFDerivAt.comp _ h.hasFDerivAt).congr_of_eventuallyEq eq).unique
    (hasFDerivAt_id (𝕜 := ℂ) (f x))
  have inj : Function.Injective (fderiv ℂ (p ∘ g) (f x)).toLinearMap := by
    intro a b hab
    have H (v : Cn d) := DFunLike.congr_fun D v
    exact (H a).symm.trans ((congrArg (fderiv ℂ (f ∘ q) ((p ∘ g) (f x))) hab).trans (H b))
  simpa [Cn] using LinearMap.finrank_le_finrank_of_injective inj

lemma denseDim (r : ReducedRegularAt Z x k) (dense : W ⊆ closure Y)
    (reg : ∀ y ∈ Y, ReducedRegularAt W y d)
    (e : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ y ∈ W) : k = d := by
  obtain ⟨xz,U,V,f,g,xu,F,G,a,b,c,l⟩ := r
  obtain ⟨A,hA,o,xa⟩ := mem_nhds_iff.mp e
  obtain ⟨y,⟨ya,yu⟩,hy⟩ := mem_closure_iff.mp (dense ((e.self_of_nhds).mp xz))
    (A ∩ U) (o.inter F.1) ⟨xa,xu⟩
  have s := reg y hy
  have r' : ReducedRegularAt Z y k := ⟨(hA ya).mpr s.1,U,V,f,g,yu,F,G,a,b,c,l⟩
  exact le_antisymm (dimLE r' s ((o.eventually_mem ya).mono fun _ h => (hA h).mp))
    (dimLE s r' ((o.eventually_mem ya).mono fun _ h => (hA h).mpr))

lemma regularConclusion (conn : IsConnected Y) (dense : Z ⊆ closure Y)
    (reg : ∀ y ∈ Y, ReducedRegularAt Z y d) :
    IsConnected {x | ∃ k, ReducedRegularAt Z x k} ∧
    Z ⊆ closure {x | ReducedRegularAt Z x d} ∧
    ∀ x k, ReducedRegularAt Z x k → k = d := by
  refine ⟨conn.subset_closure (fun y h => ⟨d,reg y h⟩) ?_,
    dense.trans (closure_mono (fun y h => reg y h)),fun x k r =>
    denseDim r dense reg (Eventually.of_forall fun _ => Iff.rfl)⟩
  rintro x ⟨k,h⟩
  exact dense h.1

variable {P : Ideal (Rn n)} {b : ProjectionBase P d}

lemma baseDiff (b : ProjectionBase P d) : Differentiable ℂ (base b) := by
  intro x
  apply differentiableAt_pi.mpr
  intro j
  exact (differentiableAt_apply (𝕜 := ℂ) (Fin.castLE b.le j) (b.coords x)).comp x
    b.coords.toContinuousLinearEquiv.differentiableAt

lemma graphRegular {ι : Type} [Finite ι] {V : Set (Cn d)} {f : ι → Cn d → Cn n}
    (hx : x ∈ Z) (hv : base b x ∈ V) (hf : ∀ i, HolomorphicMapOn (f i) V)
    (sheets : ∀ z ∈ V, Function.Injective (fun i => f i z) ∧
      Set.range (fun i => f i z) = Z ∩ base b ⁻¹' {z}) : ReducedRegularAt Z x d := by
  obtain ⟨i,hi⟩ := (sheets _ hv).2.symm.subset (show x ∈ Z ∩ base b ⁻¹' {base b x} from ⟨hx,rfl⟩)
  let A := {y | base b y ∈ V ∧ ∀ j, f j (base b y) = y → j = i}
  have o : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    change ∀ᶠ z in 𝓝 y, base b z ∈ V ∧ ∀ j, f j (base b z) = z → j = i
    refine Eventually.and ((baseDiff b y).continuousAt.eventually ((hf i).1.eventually_mem hy.1)) ?_
    apply eventually_all.mpr
    intro j
    by_cases e : j = i
    · exact Eventually.of_forall fun _ _ => e
    have c : ContinuousAt (f j ∘ base b) y :=
      (mapDiff (hf j) hy.1).continuousAt.comp (baseDiff b y).continuousAt
    exact ((c.ne_iff_eventually_ne continuousAt_id).mp
      (fun h => e (hy.2 j h))).mono fun _ h h' => (h h').elim
  have mem (z) (hz : z ∈ V) : f i z ∈ Z ∧ base b (f i z) = z :=
    (sheets z hz).2.subset ⟨i,rfl⟩
  refine ⟨hx,A,V,base b,f i,⟨hv,fun j h => (sheets _ hv).1 (h.trans hi.symm)⟩,
    (holomorphicMapIff o).mpr (baseDiff b).differentiableOn,hf i,fun _ h => h.1.1,?_,?_,
    fun z hz => (mem z hz).2⟩
  · intro z hz
    refine ⟨⟨?_,?_⟩,(mem z hz).1⟩
    · rwa [(mem z hz).2]
    · rw [(mem z hz).2]
      exact fun j h => (sheets _ hz).1 h
  · intro y hy
    obtain ⟨j,hj⟩ := (sheets _ hy.1.1).2.symm.subset
      (show y ∈ Z ∩ base b ⁻¹' {base b y} from ⟨hy.2,rfl⟩)
    rwa [← hy.1.2 j hj]

lemma productOpen (b : ProjectionBase P d) (r : Trans n d → ℝ) (s : Polyradius d) :
    IsOpen (base b ⁻¹' polydisc 0 s ∩ tube b r) := by
  apply IsOpen.inter
  · apply IsOpen.preimage (baseDiff b).continuous
    unfold polydisc
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt (by fun_prop) continuous_const
  · unfold tube
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt ((continuous_apply j.val).comp b.coords.toContinuousLinearEquiv.continuous).norm
      continuous_const

lemma smallProduct (b : ProjectionBase P d) {N : Set (Cn n)} (hN : N ∈ 𝓝 (0 : Cn n)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (r : Trans n d → ℝ) (s : Polyradius d),
    (∀ i, r i < ρ) → (∀ j, s.val j < ρ) → base b ⁻¹' polydisc 0 s ∩ tube b r ⊆ N := by
  have h : Tendsto b.coords.symm (𝓝 0) (𝓝 0) := by
    simpa using b.coords.symm.toContinuousLinearEquiv.continuous.continuousAt (x := 0) |>.tendsto
  obtain ⟨ρ,pos,sub⟩ := Metric.mem_nhds_iff.mp (h hN)
  refine ⟨ρ,pos,fun r s hr hs x hx => ?_⟩
  have m : b.coords x ∈ Metric.ball (0 : Cn n) ρ := by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff pos]
    intro i
    by_cases e : i.val < d
    · have g := (hx.1 (⟨i.val,e⟩ : Fin d)).trans (hs _)
      simpa [base,Fin.castLE] using g
    · exact (hx.2 ⟨i,le_of_not_gt e⟩).trans (hr _)
  simpa using (show b.coords.symm (b.coords x) ∈ N from sub m)
end FourVolumes.AN05.GermGeometry

namespace FourVolumes.AN05
open GermGeometry Sheets

theorem connectedRegularRepresentatives :
    Expected.connectedRegularRepresentatives := by
  intro n S irr
  let P := germVanishingIdeal S
  have prime : P.IsPrime := (primeIff S).mp irr
  obtain ⟨d,b,⟨a⟩⟩ := finiteProjectionAlgebra P
  obtain ⟨X,hX,_,c,_,_,_,k,_,g,_,_,repX,ε,pe,boxes⟩ := Sheets.finiteLocalParametrization a
  have e : X = S := hX.unique (zeroSelf S)
  subst X
  have reps (N : Set (Cn n)) (hN : N ∈ 𝓝 (0 : Cn n)) :
      ∃ U Z Y : Set (Cn n), (0 : Cn n) ∈ U ∧ U ⊆ N ∧ IsAnalyticSubset U Z ∧
        RepresentsGerm S Z ∧ (0 : Cn n) ∈ Z ∧ IsConnected Y ∧ Z ⊆ closure Y ∧
        ∀ x ∈ Y, ReducedRegularAt Z x d := by
    obtain ⟨ρ,pρ,sub⟩ := smallProduct b hN
    let r : Trans n d → ℝ := fun _ => min ρ ε / 2
    have hr : ∀ i, 0 < r i ∧ r i < min ρ ε :=
      fun _ => ⟨half_pos (lt_min pρ pe),half_lt_self (lt_min pρ pe)⟩
    obtain ⟨η,pη,H⟩ := boxes r (fun i => ⟨(hr i).1,lt_of_lt_of_le (hr i).2 (min_le_right ..)⟩)
    let s : Polyradius d := ⟨fun _ => min ρ η / 2,fun _ => half_pos (lt_min pρ pη)⟩
    have hs : ∀ j, s.val j < min ρ η := fun _ => half_lt_self (lt_min pρ pη)
    obtain ⟨ad,_,conn,dense,_⟩ := H s (fun j => lt_of_lt_of_le (hs j) (min_le_right ..))
    let U := base b ⁻¹' polydisc 0 s ∩ tube b r
    let Z := U ∩ locus g
    have o : IsOpen U := productOpen b r s
    obtain ⟨hg,_,_,_,_,_,_,fib,sheets⟩ := ad
    have z : (0 : Cn n) ∈ Z := (fib.symm.subset (Set.mem_singleton 0)).1
    refine ⟨U,Z,_,z.1,sub r s (fun i => lt_of_lt_of_le (hr i).2 (min_le_left ..))
      (fun j => lt_of_lt_of_le (hs j) (min_le_left ..)),?_,?_,z,conn,dense,?_⟩
    · refine ⟨o,Set.inter_subset_left,fun x hx => ⟨U,o,hx,Set.Subset.rfl,k,g,hg,?_⟩⟩
      exact fun x hx => ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩
    · unfold RepresentsGerm at repX ⊢
      rw [← repX,Germ.coe_eq]
      exact (o.eventually_mem z.1).mono fun x hx => propext ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩
    · intro x hx
      obtain ⟨V,v,_,f,hf,h⟩ := (sheets (base b x) hx.1.1.1 hx.1.1.2).2
      exact graphRegular (b := b) ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩ v hf h
  refine ⟨d,⟨b,⟨a⟩⟩,?_,?_⟩
  · obtain ⟨_,Z,Y,_,_,_,r,z,_,dense,reg⟩ := reps Set.univ univ_mem
    refine ⟨⟨Z,r,(mem_closure_iff_frequently.mp (dense z)).mono reg⟩,?_⟩
    rintro k ⟨W,w,h⟩
    have eq : ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ W ↔ y ∈ Z := by
      unfold RepresentsGerm at w r
      exact (Germ.coe_eq.mp (w.trans r.symm)).mono fun _ e => iff_of_eq e
    obtain ⟨x,hx,he⟩ := (h.and_eventually (eventually_eventually_nhds.mpr eq)).exists
    exact (denseDim hx dense reg he).le
  · intro N hN
    obtain ⟨U,Z,Y,u,l,h,r,_,conn,dense,reg⟩ := reps N hN
    exact ⟨U,Z,u,l,h,r,regularConclusion conn dense reg⟩

end FourVolumes.AN05
