import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ClosedGameCover
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.ClosedGameCover
open GameRules Cover
open PC2D1.FND05.SequenceTrees (body initial length_initial cylinder_initial)
open PC2D1.FND05.SequenceTrees renaming Tree → PT
open scoped List
open private initial_prefix from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules
universe u
variable {M : Type u} {G : Game M} {F : Set (ℕ → M)} {k : ℕ}

private theorem down {s t : List M} (h : s <+: t) (ht : R F t) : R F s := by
  obtain ⟨x,hx,e⟩ := ht
  have p := initial_prefix x h.length_le
  rw [e] at p
  exact ⟨x,hx, (List.prefix_or_prefix_of_prefix p h).elim
    (fun q => q.eq_of_length (length_initial _ _))
    (fun q => (q.eq_of_length (length_initial _ _).symm).symm)⟩

private theorem full (T : PT M) (hp : Pruned T) (t : List M) (ht : t ∈ T.val) :
    ∃ Q : PT M, t ∈ Q.val ∧ Q.val ⊆ T.val ∧
      (∀ s ∈ Q.val, s <+: t ∨ t <+: s) ∧ Pruned Q ∧
      ∀ s ∈ T.val, t <+: s → s ∈ Q.val := by
  let Q : PT M := ⟨{s | s ∈ T.val ∧ (s <+: t ∨ t <+: s)}, by
    intro a b h hb
    exact ⟨T.property h hb.1,hb.2.elim (fun p => .inl (h.trans p))
      (List.prefix_or_prefix_of_prefix h)⟩⟩
  refine ⟨Q,⟨ht,.inl (by simp)⟩,fun _ h => h.1,fun _ h => h.2,?_,
    fun _ h p => ⟨h,.inr p⟩⟩
  intro s hs
  by_cases h : t <+: s
  · obtain ⟨a,ha⟩ := hp s hs.1
    exact ⟨a,ha,.inr (h.trans (List.prefix_append ..))⟩
  obtain ⟨w,rfl⟩ := hs.2.resolve_right h
  cases w with
  | nil => simp at h
  | cons a w =>
    have p : s ++ [a] <+: s ++ a :: w := ⟨w,by simp⟩
    exact ⟨a,T.property p ht,.inl p⟩

theorem replies : Expected.replies.{u} := by
  intro M G F s P b ho turnII hb
  let t := s ++ [b]
  have ht : t ∈ P.val := ho.choose_spec.2.2.2 s ho.choose_spec.1 (by simp)
    (by simp [turnII]) b hb
  have hp := ho.choose_spec.2.2.1
  by_cases e : ∃ w, t ++ w ∈ P.val ∧ ¬ R F (t ++ w)
  · obtain ⟨w,hw,out⟩ := e
    by_cases even : w.length % 2 = 0
    · exact ⟨_,.exit w even hw out⟩
    obtain ⟨a,ha⟩ := hp _ hw
    refine ⟨_,.exit (w ++ [a]) (by simp; omega) (by rwa [← List.append_assoc]) ?_⟩
    rw [← List.append_assoc]
    exact fun h => out (down (List.prefix_append ..) h)
  obtain ⟨Q,q,sub,past,pr,allQ⟩ := full P hp t ht
  have inside : ∀ z ∈ P.val, t <+: z → R F z := by
    rintro _ hz ⟨w,rfl⟩
    exact of_not_not fun no => e ⟨w,hz,no⟩
  refine ⟨_,.safe Q q sub past pr ?_ (fun s _ p _ a ha =>
    allQ _ ha (p.trans (List.prefix_append ..)))⟩
  intro z hz
  exact (past z hz).elim (fun h => down h (inside t ht (by simp))) (inside z (sub hz))

private theorem splitPre {α : Type u} {x y z : List α} (p : x <+: y ++ z) :
    x <+: y ∨ ∃ w, w <+: z ∧ x = y ++ w := by
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append y z) with h|⟨w,rfl⟩
  · exact .inl h
  obtain ⟨l,e⟩ := p
  exact .inr ⟨w,⟨l,List.append_cancel_left (by rw [← List.append_assoc]; exact e)⟩,rfl⟩

private theorem snocPre {α : Type u} {x y : List α} {a : α} (p : x <+: y ++ [a]) :
    x <+: y ∨ x = y ++ [a] := by
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append y [a]) with h|h
  · exact .inl h
  by_cases e : y.length = x.length
  · rw [h.eq_of_length e]; simp
  exact .inr (p.eq_of_length (by have h1 := p.length_le; have h2 := h.length_le; simp at h1 ⊢; omega))

private theorem tree : PC2D1.FND05.SequenceTrees.IsTree {s | Legal G F k s} := by
  intro x y p h
  change Legal G F k x
  have early (s : List M) (hs : s ∈ G.tree.val) (l : s.length ≤ 2*k)
      (q : x <+: s.map plain) : Legal G F k x := by
    obtain ⟨z,hz,rfl⟩ := List.prefix_map_iff.mp q
    exact .early z (G.tree.property hz hs) (hz.length_le.trans l)
  have offered (s : List M) (a : M) (P : PT M) (l : s.length = 2*k)
      (o : Offer G (s ++ [a]) P) (q : x <+: s.map plain ++ [(a,.offer P)]) :
      Legal G F k x := by
    rcases snocPre q with z|rfl
    · exact early s (G.tree.property (List.prefix_append ..) o.choose) l.le z
    exact .offered s a P l o
  cases h with
  | early s hs l => exact early s hs l p
  | offered s a P l o => exact offered s a P l o p
  | later s a b P r v l o d m f =>
    rcases splitPre p with q|⟨w,q,rfl⟩
    · rw [show [(a,Tag.offer P),(b,r)] = [(a,Tag.offer P)] ++ [(b,r)] from rfl,
        ← List.append_assoc] at q
      rcases snocPre q with q|rfl
      · exact offered s a P l o q
      rw [List.append_assoc]
      rw [← List.append_nil (s.map plain ++ _)]
      refine .later s a b P r [] l o d (by rw [List.append_nil]; exact G.tree.property (List.prefix_append ..) m) ?_
      cases d with
      | exit => exact Or.inl List.nil_prefix
      | safe Q root _ _ _ _ _ => simpa [Follows] using root
    obtain ⟨z,⟨w,rfl⟩,rfl⟩ := List.prefix_map_iff.mp q
    rw [← List.append_assoc] at m
    refine .later s a b P r z l o d (G.tree.property (List.prefix_append ..) m) ?_
    cases d with
    | exit =>
      change _ ∨ _ at f
      exact f.elim (fun e => Or.inl ((List.prefix_append z w).trans e))
        (List.prefix_or_prefix_of_prefix (List.prefix_append z w))
    | safe Q _ _ _ _ _ _ =>
      simp only [Follows, ← List.append_assoc] at f
      exact Q.property (List.prefix_append ..) f

private theorem advance {x : List (Move M)} (h : Legal G F k x) :
    ∃ a, Legal G F k (x ++ [a]) := by
  cases h with
  | early s m l =>
    obtain ⟨a,ha⟩ := G.pruned s m
    rcases l.eq_or_lt with e|e
    · obtain ⟨Q,q,sub,past,pr,allQ⟩ := full _ G.pruned _ ha
      exact ⟨_,.offered s a Q e ⟨ha,q,fun z hz => ⟨sub hz,past z hz⟩,pr,
        fun z _ p _ b hb => allQ _ hb (p.trans (List.prefix_append ..))⟩⟩
    exact ⟨plain a,by simpa using Legal.early (F := F) (k := k) (s ++ [a]) ha (by simp; omega)⟩
  | offered s a P l o =>
    obtain ⟨b,hb⟩ := G.pruned _ o.choose
    obtain ⟨r,d⟩ := replies G F _ P b o (by simp [turn,l]) hb
    rw [List.append_assoc] at hb d
    refine ⟨(b,r),?_⟩
    rw [List.append_assoc]
    rw [← List.append_nil (s.map plain ++ _)]
    refine .later s a b P r [] l o d (by rwa [List.append_nil]) ?_
    cases d with
    | exit => exact Or.inl List.nil_prefix
    | safe Q root _ _ _ _ _ => simpa [Follows] using root
  | later s a b P r v l o d m f =>
    suffices ∃ c, (s ++ [a,b]) ++ (v ++ [c]) ∈ G.tree.val ∧
        Follows (s ++ [a,b]) (v ++ [c]) r by
      obtain ⟨c,hc,fc⟩ := this
      exact ⟨plain c, by simpa using Legal.later s a b P r (v ++ [c]) l o d hc fc⟩
    have sub : P.val ⊆ G.tree.val := fun _ h => (o.choose_spec.2.1 h).1
    cases d with
    | safe Q _ sq _ pr _ _ =>
      obtain ⟨c,hc⟩ := pr _ f
      rw [List.append_assoc] at hc
      exact ⟨c,sub (sq hc),hc⟩
    | exit w _ hw _ =>
      by_cases p : w <+: v
      · obtain ⟨c,hc⟩ := G.pruned _ m
        exact ⟨c,by rwa [← List.append_assoc],Or.inr (p.trans (List.prefix_append ..))⟩
      simp only [Follows] at f
      obtain ⟨z,rfl⟩ := f.resolve_right p
      cases z with
      | nil => simp at p
      | cons c z =>
        refine ⟨c,G.tree.property ⟨z,by simp⟩ (sub hw),Or.inl ⟨z,by simp⟩⟩

private theorem forget {x : List (Move M)} (h : Legal G F k x) :
    x.map Prod.fst ∈ G.tree.val := by
  cases h with
  | early s m => simpa [Function.comp_def,plain] using m
  | offered s a P _ o => simpa [Function.comp_def,plain] using o.choose
  | later s a b P r v _ _ _ m => simpa [Function.comp_def,plain] using m

private theorem small {x : List (Move M)} (h : Legal G F k x) (l : x.length ≤ 2*k) :
    (x.map Prod.fst).map plain = x := by
  cases h with
  | early => simp [Function.comp_def,plain]
  | offered => simp at l; omega
  | later => simp at l; omega

private def test (F : Set (ℕ → M)) (k n : ℕ) (s : List M) : Tag M → Prop
  | .safe _ => R F s
  | .exit w => 2*k+2+w.length ≤ n → ¬ R F s
  | _ => False

private theorem long {x : List (Move M)} (h : Legal G F k x) (l : 2*k+1 < x.length) :
    test F k x.length (x.map Prod.fst) x[2*k+1].2 := by
  cases h with
  | early => simp at l; omega
  | offered => simp at l; omega
  | later s a b P r v len o d m f =>
    rw [List.getElem_append_left (by simp [len]),
      List.getElem_append_right (by simp [len])]
    simp only [List.length_map,len, Nat.add_sub_cancel_left,List.getElem_cons_succ,
      List.getElem_cons_zero]
    have e : (s.map plain ++ [(a,Tag.offer P),(b,r)] ++ v.map plain).map Prod.fst =
        (s ++ [a,b]) ++ v := by simp [Function.comp_def,plain]
    rw [e]
    cases d with
    | safe Q _ _ _ _ inside _ => exact inside _ f
    | exit w _ _ out =>
      intro hn hr
      simp [len] at hn
      simp only [Follows] at f
      have p : w <+: v := by
        rcases f with p|p
        · rw [p.eq_of_length (by have := p.length_le; omega)]
        exact p
      obtain ⟨z,rfl⟩ := p
      rw [← List.append_assoc] at hr
      exact out (down (List.prefix_append ..) hr)

private theorem decideRun [TopologicalSpace M] [DiscreteTopology M]
    (hf : F ⊆ body G.tree) (hc : IsClosed ((Subtype.val : body G.tree → ℕ → M) ⁻¹' F))
    (x : ℕ → Move M) (hx : ∀ n, Legal G F k (initial x n)) :
    (fun i => (x i).1) ∈ F ↔ Safe (x (2*k+1)).2 := by
  let y := fun i => (x i).1
  have e (n : ℕ) : (initial x n).map Prod.fst = initial y n := by
    simp [initial,y,Function.comp_def]
  have hy : y ∈ body G.tree := fun n => e n ▸ forget (hx n)
  have ht (n : ℕ) (hn : 2*k+1 < n) : test F k n (initial y n) (x (2*k+1)).2 := by
    have h := long (hx n) (by rwa [length_initial])
    rw [e] at h
    simpa [initial] using h
  constructor
  · intro h
    have hr (n : ℕ) : R F (initial y n) := ⟨y,h,by rw [length_initial]⟩
    have h0 := ht (2*k+2) (by omega)
    cases eq : (x (2*k+1)).2 with
    | plain | offer => rw [eq] at h0; exact False.elim h0
    | safe => trivial
    | exit w =>
      have h1 := ht (2*k+2+w.length) (by omega)
      rw [eq] at h1
      exact False.elim (h1 le_rfl (hr _))
  · intro h
    have hr (n : ℕ) : R F (initial y n) := by
      have h1 := ht (n+2*k+2) (by omega)
      apply down (initial_prefix y (show n ≤ n+2*k+2 by omega))
      cases eq : (x (2*k+1)).2 <;> rw [eq] at h h1
      · exact False.elim h
      · exact False.elim h
      · exact False.elim h
      · exact h1
    obtain ⟨C,c,eq⟩ := isClosed_induced_iff.mp hc
    have iffC (z : ℕ → M) (hz : z ∈ body G.tree) : z ∈ C ↔ z ∈ F :=
      Set.ext_iff.mp eq ⟨z,hz⟩
    apply (iffC y hy).mp
    by_contra no
    obtain ⟨_,⟨z,n,rfl⟩,hz,sub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => M)).exists_subset_of_mem_open
        (show y ∈ Cᶜ from no) c.isOpen_compl
    rw [← PiNat.mem_cylinder_iff_eq.mp hz, ← cylinder_initial] at sub
    obtain ⟨w,hw,ew⟩ := hr n
    exact sub ew ((iffC w (hf hw)).mpr hw)

def auxiliary (G : Game M) (F : Set (ℕ → M)) (k : ℕ) : Game (Move M) where
  tree := ⟨{s | Legal G F k s}, tree⟩
  root := Legal.early [] G.root (Nat.zero_le _)
  pruned := fun _ h => advance h
  payoff := ∅
  legal := Set.empty_subset _

def projection (G : Game M) (F : Set (ℕ → M)) (k : ℕ) :
    Projection k (auxiliary G F k) G where
  project s := ⟨s.val.map Prod.fst,forget s.property⟩
  length_eq _ := List.length_map _
  prefix_map _ _ h := h.map _
  early := by
    let i : Move M ↪ Move M ⊕ M := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩
    let j : M ↪ Move M ⊕ M := ⟨fun a => i (plain a),fun _ _ e =>
      congrArg Prod.fst (i.injective e)⟩
    have eq (x : List (Move M)) (h : Legal G F k x) (l : x.length ≤ 2*k) :
        x.map i = (x.map Prod.fst).map j := by
      change _ = (x.map Prod.fst).map (i ∘ plain)
      rw [← List.map_map,small h l]
    refine ⟨i,j,Set.Subset.antisymm ?_ ?_,fun s l => eq _ s.property l⟩
    · rintro _ ⟨x,⟨h,l⟩,rfl⟩
      exact ⟨x.map Prod.fst,⟨forget (F := F) (k := k) h,by simpa using l⟩,
        (eq x h l).symm⟩
    · rintro _ ⟨x,⟨h,l⟩,rfl⟩
      exact ⟨x.map plain,⟨Legal.early x h l,by simpa using l⟩,List.map_map⟩

theorem construction : Expected.construction.{u} := by
  intro M _ _ G F k hf hc
  let S := auxiliary G F k
  have d (x : ℕ → Move M) (hx : x ∈ body S.tree) :=
    decideRun (k := k) hf hc x hx
  refine ⟨S,projection G F k,rfl,fun _ => rfl,d,?_⟩
  letI : TopologicalSpace (Move M) := ⊥
  letI : DiscreteTopology (Move M) := ⟨rfl⟩
  let f : body S.tree → Move M := fun x => x.val (2*k+1)
  have cf : Continuous f := (continuous_apply _).comp continuous_subtype_val
  have e : {x : body S.tree | (fun i => (x.val i).1) ∈ F} =
      f ⁻¹' {a | Safe a.2} := Set.ext fun x => d _ x.property
  rw [e]
  exact (show IsClopen {a : Move M | Safe a.2} from
    ⟨isClosed_discrete _,isOpen_discrete _⟩).preimage cf

end PC2D1.FND06.ClosedGameCover
