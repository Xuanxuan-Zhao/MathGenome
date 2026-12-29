import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CechRows
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CechAlternating
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

noncomputable section
open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.Cech.Rows
variable {X : TopCat.{u}} {U : Cover X} {A : AbSheaf X} {k : ℕ}
variable {W T : Opens X} {a b : Raw U A}

section Algebra
variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]

lemma congrB (f g : List ι → G) (l : List ι)
    (h : ∀ t : List ι, t ⊆ l → f t = g t) : boundary f l = boundary g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [boundary, boundary, h l (List.subset_cons_of_subset _ (List.Subset.refl _))]
    exact congrArg (_ - ·) (ih _ _ fun t ht => h _ (List.cons_subset_cons _ ht))

lemma zeroB (f : List ι → G) (l : List ι)
    (h : ∀ t : List ι, t ⊆ l → t.length + 1 = l.length → f t = 0) :
    boundary f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [boundary, h l (List.subset_cons_of_subset _ (List.Subset.refl _)) rfl,
      ih (fun t => f (i::t)) (fun t ht e => h _ (List.cons_subset_cons _ ht)
        (congrArg Nat.succ e)), sub_zero]

lemma negB (f g : List ι → G) (l : List ι)
    (h : ∀ t : List ι, t ⊆ l → f t = -g t) : boundary f l = -boundary g l := by
  induction l generalizing f g with
  | nil => simp [boundary]
  | cons i l ih =>
    rw [boundary, boundary, h l (List.subset_cons_of_subset _ (List.Subset.refl _)),
      ih (fun t => f (i::t)) (fun t => g (i::t)) (fun t ht => h _ (List.cons_subset_cons _ ht))]
    abel

lemma boundary_hom {ι G H : Type*} [AddCommGroup G] [AddCommGroup H] (p : G →+ H)
    (f : List ι → G) (l : List ι) :
    p (boundary f l) = boundary (fun t => p (f t)) l := by
  induction l generalizing f with
  | nil => exact map_zero p
  | cons i l ih => rw [boundary, map_sub, ih, boundary]

lemma boundary_sub {ι G : Type*} [AddCommGroup G] (f g : List ι → G) (l : List ι) :
    boundary (fun t => f t - g t) l = boundary f l - boundary g l := by
  induction l generalizing f g with
  | nil => simp [boundary]
  | cons i l ih =>
    rw [boundary, ih (fun t => f (i::t)) (fun t => g (i::t)), boundary, boundary]
    abel

lemma goodSub {a b : Raw U A} (h : Good k a) (g : Good k b) : Good k (a-b) where
  natural W T p l hl := by
    simp only [Pi.sub_apply, map_sub, h.natural W T p l hl, g.natural W T p l hl]
  support W l hl hn := by simp [h.support W l hl hn, g.support W l hl hn]
  repeat_zero W l hl hn := by simp [h.repeat_zero W l hl hn, g.repeat_zero W l hl hn]
  swap W s i j t hl := by
    simp only [Pi.sub_apply, h.swap W s i j t hl, g.swap W s i j t hl]
    abel

lemma square (f : List ι → G) (l : List ι) : boundary (boundary f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [boundary]
    change boundary f l - boundary (fun t => f t - boundary (fun r => f (i::r)) t) l = 0
    rw [boundary_sub, ih, sub_zero, sub_self]
end Algebra


lemma fitSub {l r : List (Idx U)} (h : Fits U W l) (s : r ⊆ l) : Fits U W r :=
  fun j hj => h j (s hj)

lemma fitCons {l : List (Idx U)} (h : Fits U W l) {i} (e : W ≤ U.sets i) :
    Fits U W (i::l) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact e
  exact h j hj

lemma appSub {p q l r : List (Idx U)} (h : p ⊆ q) (g : l ⊆ r) : p ++ l ⊆ q ++ r := by
  intro i hi
  exact List.mem_append.mpr ((List.mem_append.mp hi).imp (fun e => h e) (fun e => g e))

lemma altB (ha : Good k a) (p s : List (Idx U)) (i j : Idx U) (t : List (Idx U))
    (hl : Fits U W (p ++ (s ++ i::j::t))) :
    let f := fun r => a W (p ++ r)
    boundary f (s ++ i::j::t) = -boundary f (s ++ j::i::t) ∧
    (i = j → boundary f (s ++ i::j::t) = 0) := by
  dsimp only
  induction s generalizing p with
  | nil =>
    simp only [List.nil_append, boundary]
    have hf : ∀ r : List (Idx U), r ⊆ t → Fits U W (p ++ i::j::r) :=
      fun r hr => fitSub hl (appSub (List.Subset.refl _)
        (List.cons_subset_cons i (List.cons_subset_cons j hr)))
    constructor
    · rw [negB (fun r => a W (p ++ i::j::r)) (fun r => a W (p ++ j::i::r)) t
        (fun r hr => ha.swap W p i j r (hf r hr))]
      abel
    · rintro rfl
      rw [zeroB (fun r => a W (p ++ i::i::r)) t (fun r hr _ =>
        ha.repeat_zero W _ (hf r hr) (fun e =>
          List.not_nodup_cons_of_mem List.mem_cons_self e.of_append_right))]
      simp
  | cons x s ih =>
    have h := ih (p ++ [x]) (by simpa using hl)
    simp only [List.append_assoc, List.singleton_append] at h
    have hf : Fits U W ((p ++ s) ++ i::j::t) := by
      rw [List.append_assoc]
      exact fitSub hl (appSub (List.Subset.refl _)
        (List.subset_cons_of_subset _ (List.Subset.refl _)))
    have e := ha.swap W _ _ _ _ hf
    rw [List.append_assoc, List.append_assoc] at e
    simp only [List.cons_append, boundary]
    constructor
    · rw [e, h.1]
      abel
    · intro hij
      rw [h.2 hij]
      subst j
      have z := ha.repeat_zero W _ hf (fun d =>
        List.not_nodup_cons_of_mem List.mem_cons_self d.of_append_right)
      rw [List.append_assoc] at z
      rw [z, sub_zero]

lemma swapB (ha : Good k a) (s : List (Idx U)) i j t
    (hl : Fits U W (s ++ i::j::t)) :
    δ a W (s ++ i::j::t) = -δ a W (s ++ j::i::t) :=
  (altB ha [] s i j t hl).1

lemma dupB (ha : Good k a) (p m : List (Idx U)) i t
    (hl : Fits U W (p ++ i::(m ++ i::t))) :
    δ a W (p ++ i::(m ++ i::t)) = 0 := by
  induction m generalizing p with
  | nil => exact (altB ha [] p i i t hl).2 rfl
  | cons x m ih =>
    rw [List.cons_append] at hl ⊢
    rw [swapB ha _ _ _ _ hl]
    have hf := fitSub hl ((List.Perm.swap i x (m ++ i::t)).append_left p).subset
    have e := ih (p ++ [x]) (by simpa using hf)
    simpa using congrArg Neg.neg e

lemma repeatB (ha : Good k a) (p l : List (Idx U)) (hl : Fits U W (p ++ l))
    (hn : ¬l.Nodup) : δ a W (p ++ l) = 0 := by
  induction l generalizing p with
  | nil => exact (hn List.nodup_nil).elim
  | cons i l ih =>
    by_cases h : i ∈ l
    · obtain ⟨m,t,rfl⟩ := List.append_of_mem h
      exact dupB ha p m i t hl
    simpa using ih (p ++ [i]) (by simpa using hl) (fun d => hn (List.nodup_cons.mpr ⟨h,d⟩))

lemma goodδ (ha : Good k a) : Good (k+1) (δ a) where
  natural W T h l hl := (boundary_hom (res A h) (a W) l).trans
    (congrB _ (a T) l fun t ht => ha.natural W T h t (fitSub hl ht))
  support W l hl hn := zeroB (a W) l fun t ht e =>
    ha.support W t (fitSub hl ht) (by omega)
  repeat_zero W l hl hn := repeatB ha [] l hl hn
  swap W s i j t hl := swapB ha s i j t hl


lemma twice {D : Opens X} (h : T ≤ W) (g : D ≤ T) (x : Sec A W) :
    res A g (res A h x) = res A (g.trans h) x :=
  (A.obj.map_comp_apply (homOfLE h).op (homOfLE g).op x).symm

lemma extendPair (hf : flabby A) {D E : Opens X} (hd : D ≤ W) (he : E ≤ W)
    (x : Sec A D) (y : Sec A E)
    (compat : ∀ T (p : T ≤ D) (q : T ≤ E), res A p x = res A q y) :
    ∃ z : Sec A W, res A hd z = x ∧ res A he z = y := by
  let F : Bool → Opens X := fun i => if i then D else E
  let s : (i : Bool) → Sec A (F i)
    | true => x
    | false => y
  have c : TopCat.Presheaf.IsCompatible A.obj F s := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact (compat _ inf_le_right inf_le_left).symm
    · exact compat _ inf_le_left inf_le_right
    · rfl
  obtain ⟨v,hv,_⟩ := TopCat.Sheaf.existsUnique_gluing A F s c
  have le : iSup F ≤ W := iSup_le fun i => by cases i; exact he; exact hd
  obtain ⟨z,hz⟩ := hf le v
  change res A le z = v at hz
  have e (i : Bool) : res A ((le_iSup F i).trans le) z = s i := by
    rw [← twice le (le_iSup F i), hz]
    exact hv i
  exact ⟨z,e true,e false⟩

def Vanish (a : Raw U A) (S : Opens X) :=
  ∀ W, W ≤ S → ∀ l, Fits U W l → a W l = 0

lemma vanSup {S D : Opens X} (ha : Good k a) (hs : Vanish a S) (hd : Vanish a D) :
    Vanish a (S ⊔ D) := by
  intro W hw l hl
  have eq (T : Opens X) (ht : T ≤ W) (e : a T l = 0) :
      res A ht (a W l) = res A ht 0 := by rw [ha.natural W T ht l hl, e, map_zero]
  exact TopCat.Sheaf.eq_of_locally_eq₂ A
    (homOfLE (inf_le_left : W ⊓ S ≤ W)) (homOfLE (inf_le_left : W ⊓ D ≤ W))
    (by rw [← inf_sup_left, inf_eq_left.mpr hw]) _ _
    (eq _ inf_le_left (hs _ inf_le_right l fun j hj => inf_le_left.trans (hl j hj)))
    (eq _ inf_le_left (hd _ inf_le_right l fun j hj => inf_le_left.trans (hl j hj)))

lemma vanBot (a : Raw U A) : Vanish a ⊥ := by
  intro W hw l _
  exact TopCat.Sheaf.eq_of_locally_eq' A (fun _ : Empty => W) W
    (fun _ => 𝟙 _) (hw.trans bot_le) _ _ (fun i => nomatch i)


lemma correction (hf : flabby A) (ha : Good (k+1) a) (hc : Agree (δ a) 0)
    {S : Opens X} (hs : Vanish a S) (i : Idx U) :
    ∃ b : Raw U A, Good k b ∧ Vanish (a - δ b) (S ⊔ U.sets i) := by
  let P := fun (W : Opens X) (l : List (Idx U)) (x : Sec A W) =>
    ∀ T (h : T ≤ W), (T ≤ S → res A h x = 0) ∧
      (T ≤ U.sets i → res A h x = a T (i::l))
  have choice : ∃ b : Raw U A, Good k b ∧ ∀ W l, Fits U W l → P W l (b W l) := by
    apply Choice.alternating U A k P
    · intro W T h l x _ hx D g
      rw [twice]
      exact hx D (g.trans h)
    · intro W s j m t x hl hx T h
      rw [map_neg]
      constructor
      · intro e
        rw [(hx T h).1 e, neg_zero]
      · intro e
        have ht := fitCons (show Fits U T (s ++ j::m::t) from
          fun r hr => h.trans (hl r hr)) e
        rw [(hx T h).2 e]
        exact neg_eq_iff_eq_neg.mpr (ha.swap T (i::s) j m t ht)
    · intro W l hl hn T h
      rw [map_zero]
      refine ⟨fun _ => rfl, fun e => Eq.symm ?_⟩
      have ht := fitCons (show Fits U T l from fun r hr => h.trans (hl r hr)) e
      rcases hn with hn | hn
      · exact ha.support T _ ht (by simpa)
      · exact ha.repeat_zero T _ ht (fun d => hn (List.nodup_cons.mp d).2)
    · intro l _ _
      let W := ⨅ j ∈ l, U.sets j
      have hl : Fits U W l := fun j hj => iInf₂_le j hj
      let D := W ⊓ U.sets i
      let E := W ⊓ S
      have hd : Fits U D (i::l) :=
        fitCons (fun j hj => inf_le_left.trans (hl j hj)) inf_le_right
      obtain ⟨z,hz,he⟩ := extendPair hf (inf_le_left : D ≤ W) (inf_le_left : E ≤ W)
        (a D (i::l)) 0 (by
          intro T p q
          rw [ha.natural D T p _ hd, map_zero]
          exact hs T (q.trans inf_le_right) _ fun j hj => p.trans (hd j hj))
      refine ⟨z, ?_⟩
      intro T h
      constructor
      · intro e
        have g : T ≤ E := le_inf h e
        rw [← twice (inf_le_left : E ≤ W) g, he, map_zero]
      · intro e
        have g : T ≤ D := le_inf h e
        rw [← twice (inf_le_left : D ≤ W) g, hz, ha.natural D T g _ hd]
  obtain ⟨b,hb,hp⟩ := choice
  refine ⟨b,hb,vanSup (goodSub ha (goodδ hb)) ?_ ?_⟩
  · intro W hw l hl
    change a W l - boundary (b W) l = 0
    rw [hs W hw l hl, zeroB (b W) l, sub_zero]
    intro t ht _
    have h := fitSub hl ht
    exact (hb.natural W W le_rfl t h).symm.trans ((hp W t h W le_rfl).1 hw)
  · intro W hw l hl
    change a W l - boundary (b W) l = 0
    rw [congrB (b W) (fun t => a W (i::t)) l (by
      intro t ht
      have h := fitSub hl ht
      exact (hb.natural W W le_rfl t h).symm.trans ((hp W t h W le_rfl).2 hw))]
    exact hc W (i::l) (fitCons hl hw)


lemma goodAdd (h : Good k a) (g : Good k b) : Good k (a+b) where
  natural W T p l hl := by
    simp only [Pi.add_apply, map_add, h.natural W T p l hl, g.natural W T p l hl]
  support W l hl hn := by simp [h.support W l hl hn, g.support W l hl hn]
  repeat_zero W l hl hn := by simp [h.repeat_zero W l hl hn, g.repeat_zero W l hl hn]
  swap W s i j t hl := by
    simp only [Pi.add_apply, h.swap W s i j t hl, g.swap W s i j t hl]
    abel

lemma boundary_add {ι G : Type*} [AddCommGroup G] (f g : List ι → G) (l : List ι) :
    boundary (fun t => f t + g t) l = boundary f l + boundary g l := by
  induction l generalizing f g with
  | nil => simp [boundary]
  | cons i l ih =>
    rw [boundary, ih (fun t => f (i::t)) (fun t => g (i::t)), boundary, boundary]
    abel

lemma solve (hf : flabby A) (ha : Good (k+1) a) (hc : Agree (δ a) 0)
    (s : Finset (Idx U)) :
    ∃ b : Raw U A, Good k b ∧ Vanish (a - δ b) (s.sup U.sets) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    refine ⟨0, ?_, vanBot _⟩
    constructor <;> intros <;> simp
  | @insert i s hi ih =>
    obtain ⟨b,hb,hs⟩ := ih
    have h : Agree (δ (a - δ b)) 0 := by
      intro W l hl
      refine (boundary_sub (a W) (δ b W) l).trans ?_
      rw [show boundary (δ b W) l = 0 from square (b W) l, sub_zero]
      exact hc W l hl
    obtain ⟨c,hc',hv⟩ := correction hf (goodSub ha (goodδ hb)) h hs i
    rw [Finset.sup_insert, sup_comm]
    refine ⟨b+c, goodAdd hb hc', ?_⟩
    intro W hw l hl
    change a W l - boundary (fun t => b W t + c W t) l = 0
    rw [boundary_add, ← sub_sub]
    exact hv W hw l hl

lemma injectiveAug (ha : Good 0 a) (hc : Agree (δ a) 0) : Agree a 0 := by
  intro W l hl
  by_cases e : l = []
  · subst l
    let F := fun i : Idx U => W ⊓ U.sets i
    have cover : W ≤ iSup F := by
      intro x hx
      obtain ⟨i,hi⟩ := U.covers x
      exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩
    refine TopCat.Sheaf.eq_of_locally_eq' A F W (fun i => homOfLE inf_le_left)
      cover (a W []) 0 ?_
    intro i
    change res A (inf_le_left : F i ≤ W) (a W []) = res A _ 0
    rw [ha.natural W _ _ _ hl, map_zero]
    have z := hc (F i) [i] (fitCons (show Fits U (F i) [] by simp [Fits])
      (show F i ≤ U.sets i from inf_le_right))
    simpa [δ, boundary] using z
  exact ha.support W l hl (by simpa)

theorem exactRows : rowType.{u} := by
  intro X U A hf
  refine ⟨fun _ ha hc => injectiveAug ha hc,
    fun _ a ha => ⟨goodδ ha, fun W l _ => square (a W) l⟩, ?_⟩
  intro k a ha hc
  obtain ⟨b,hb,hv⟩ := solve hf ha hc Finset.univ
  refine ⟨b,hb,?_⟩
  intro W l hl
  have hw : W ≤ Finset.univ.sup U.sets := by
    intro x _
    obtain ⟨i,hi⟩ := U.covers x
    exact (Finset.le_sup (f := U.sets) (Finset.mem_univ i)) hi
  exact (sub_eq_zero.mp (show a W l - δ b W l = 0 from hv W hw l hl)).symm

end FourVolumes.AN05.Cech.Rows

