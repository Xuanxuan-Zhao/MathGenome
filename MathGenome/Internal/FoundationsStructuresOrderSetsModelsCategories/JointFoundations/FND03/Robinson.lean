import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Robinson

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v a b c d e f w
namespace JointFoundations.FND03
namespace Robinson

variable {L : Language.{u,v}} {A : Language.{a,b}} {B : Language.{c,d}}
  {S : A.Theory} {T : B.Theory}

/-- Build the elementary limit of a sequence given just its successor maps. -/
private theorem chainLimit (X : ℕ → Theory.ModelType.{a,b,w} S)
    (s : ∀ n, X n ↪ₑ[A] X (n+1)) :
    ∃ (M : Theory.ModelType.{a,b,w} S) (k : ∀ n, X n ↪ₑ[A] M),
      (∀ n x, k (n+1) (s n x) = k n x) ∧ ∀ y : M, ∃ n x, k n x = y := by
  let G := fun n => (X n : Type w)
  let g := DirectedSystem.natLERec (G' := G) (fun n => (s n).toEmbedding)
  have elem (m n : ℕ) (h : m ≤ n) :
      ∃ t : X m ↪ₑ[A] X n, ∀ x, t x = g m n h x := by
    induction h with
    | refl =>
      refine ⟨ElementaryEmbedding.refl A _, fun x => ?_⟩
      simp [g, DirectedSystem.natLERec, Nat.leRecOn_self]
    | @step n h ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨(s n).comp t, fun x => ?_⟩
      rw [ElementaryEmbedding.comp_apply, ht]
      simp only [g, DirectedSystem.natLERec, Nat.leRecOn_succ h, Embedding.comp_apply,
        ElementaryEmbedding.coe_toEmbedding]
  let t (m n : ℕ) (h : m ≤ n) : X m ↪ₑ[A] X n :=
    ⟨g m n h, by
      intro l p x
      rw [← funext (elem m n h).choose_spec]
      exact (elem m n h).choose.map_formula p x⟩
  let r := fun i j h => (t i j h).toEmbedding
  let : DirectedSystem G (fun i j h => r i j h) :=
    inferInstanceAs (DirectedSystem G (fun i j h => g i j h))
  obtain ⟨hne, hk⟩ := elementaryDirectedLimit G t
  choose k he using hk
  let M := Language.DirectLimit G r
  have : M ⊨ S := ((k 0).theory_model_iff S).mp (X 0).is_model
  refine ⟨Theory.ModelType.of S M, k, ?_, ?_⟩
  · intro n x
    refine (he (n+1) (s n x)).trans (Eq.trans ?_ (he n x).symm)
    have H : r n (n+1) (Nat.le_succ n) x = s n x := by
      change g n (n+1) _ x = _
      simp [g, DirectedSystem.natLERec, Nat.leRecOn_succ (le_refl n), Nat.leRecOn_self]
    rw [← H]
    exact Language.DirectLimit.of_f (f := r)
  · intro y
    obtain ⟨n,x,h⟩ := Language.DirectLimit.exists_of (f := r) y
    exact ⟨n,x,(he n x).trans h⟩

/-- A compatible family covering the target identifies it with the direct limit. -/
private theorem coneIso (G : ℕ → Type w) [∀ n, L.Structure (G n)]
    (s : ∀ n, G n ↪[L] G (n+1)) (M : Type w) [L.Structure M]
    (k : ∀ n, G n ↪[L] M) (hk : ∀ n x, k (n+1) (s n x) = k n x)
    (sur : ∀ y : M, ∃ n x, k n x = y) :
    Nonempty (Language.DirectLimit G (DirectedSystem.natLERec s) ≃[L] M) := by
  have H (i j : ℕ) (h : i ≤ j) (x : G i) :
      k j (DirectedSystem.natLERec s i j h x) = k i x := by
    induction h with
    | refl => simp [DirectedSystem.natLERec, Nat.leRecOn_self]
    | @step j h ih =>
      rw [DirectedSystem.natLERec, Nat.leRecOn_succ h, Embedding.comp_apply, hk]
      exact ih
  let l := Language.DirectLimit.lift L ℕ G (DirectedSystem.natLERec s) k H
  have hl : Function.Surjective l := by
    intro y
    obtain ⟨n,x,rfl⟩ := sur y
    exact ⟨Language.DirectLimit.of L ℕ G (DirectedSystem.natLERec s) n x, rfl⟩
  exact ⟨⟨_root_.Equiv.ofBijective l ⟨l.injective,hl⟩, l.map_fun', l.map_rel'⟩⟩

private abbrev red (i : L →ᴸ A) (X : S.ModelType) : Theory.ModelType (∅ : L.Theory) :=
  let := i.reduct X
  Theory.ModelType.of _ X

private def reduceMap (i : L →ᴸ A) {X Y : S.ModelType} (k : X ↪ₑ[A] Y) :
    red i X ↪[L] red i Y where
  toFun := k
  inj' := k.injective
  map_fun' := fun F x => k.toEmbedding.map_fun (i.onFunction F) x
  map_rel' := fun R x => k.toEmbedding.map_rel (i.onRelation R) x

variable {i : L →ᴸ A} {j : L →ᴸ B}

private theorem extend (X : Theory.ModelType.{a,b,w} S) (Y : Theory.ModelType.{c,d,w} T)
    (k : red i X ↪ₑ[L] red j Y) :
    ∃ (X' : Theory.ModelType.{a,b,w} S) (l : red j Y ↪ₑ[L] red i X') (s : X ↪ₑ[A] X'),
      ∀ x, l (k x) = s x := by
  let := i.reduct X
  obtain ⟨D,str,ne,l,s,hs⟩ := elementaryJointExtensionOver i (red j Y) X (red i X) k
    (ElementaryEmbedding.refl L _)
  have : D ⊨ S := (s.theory_model_iff S).mp X.is_model
  exact ⟨Theory.ModelType.of S D, l, s, hs⟩

private structure Stage (i : L →ᴸ A) (j : L →ᴸ B) (S : A.Theory) (T : B.Theory) where
  X : Theory.ModelType.{a,b,w} S
  Y : Theory.ModelType.{c,d,w} T
  k : red i X ↪ₑ[L] red j Y

/-- Two successive amalgamations advance both chains. The X stages cover both
limits since each Y stage embeds into the next X stage. -/
private theorem commonLimit (P : Stage.{u,v,a,b,c,d,w} i j S T) :
    ∃ (M : Theory.ModelType.{a,b,w} S) (N : Theory.ModelType.{c,d,w} T),
      Nonempty (red i M ≃[L] red j N) := by
  have step (p : Stage.{u,v,a,b,c,d,w} i j S T) :
      ∃ (q : Stage.{u,v,a,b,c,d,w} i j S T) (l : red j p.Y ↪ₑ[L] red i q.X)
        (s : p.X ↪ₑ[A] q.X) (t : p.Y ↪ₑ[B] q.Y),
        (∀ x, l (p.k x) = s x) ∧ (∀ y, q.k (l y) = t y) := by
    obtain ⟨X,l,s,hs⟩ := extend p.X p.Y p.k
    obtain ⟨Y,k,t,ht⟩ := extend p.Y X l
    exact ⟨⟨X,Y,k⟩,l,s,t,hs,ht⟩
  choose next l s t hs ht using step
  let p : ℕ → Stage.{u,v,a,b,c,d,w} i j S T := fun n => Nat.rec P (fun _ => next) n
  obtain ⟨M,m,hm,sm⟩ := chainLimit (fun n => (p n).X) (fun n => s (p n))
  obtain ⟨N,r,hr,sr⟩ := chainLimit (fun n => (p n).Y) (fun n => t (p n))
  let G := fun n => (red i (p n).X : Type w)
  let f : ∀ n, G n ↪[L] G (n+1) := fun n => reduceMap i (s (p n))
  obtain ⟨E⟩ := coneIso G f (red i M) (fun n => reduceMap i (m n)) hm sm
  let d : ∀ n, G n ↪[L] red j N :=
    fun n => (reduceMap j (r n)).comp (p n).k.toEmbedding
  have hd (n : ℕ) (x : G n) : d (n+1) (f n x) = d n x := by
    have eq := (congrArg (next (p n)).k (hs (p n) x).symm).trans (ht (p n) ((p n).k x))
    exact (congrArg (r (n+1)) eq).trans (hr n _)
  have sd (y : red j N) : ∃ n x, d n x = y := by
    obtain ⟨n,x,h⟩ := sr y
    exact ⟨n+1, l (p n) x, (congrArg (r (n+1)) (ht (p n) x)).trans ((hr n x).trans h)⟩
  obtain ⟨F⟩ := coneIso G f (red j N) d hd sd
  exact ⟨M,N,⟨F.comp E.symm⟩⟩

/-- Extend compatible interpretations to the ambient symbols, filling unused ones arbitrarily. -/
private theorem merge {X Y Z V : Type*} [Nonempty V] (p : X → Z) (q : Y → Z)
    (hp : Function.Injective p) (hq : Function.Injective q) (m : X → V) (n : Y → V)
    (h : ∀ x y, p x = q y → m x = n y) :
    ∃ g : Z → V, (∀ x, g (p x) = m x) ∧ ∀ y, g (q y) = n y := by
  classical
  let g := Function.extend p m (Function.extend q n (fun _ => Classical.arbitrary V))
  refine ⟨g, fun x => hp.extend_apply _ _ x, fun y => ?_⟩
  by_cases H : ∃ x, p x = q y
  · obtain ⟨x,hx⟩ := H
    exact (congrArg g hx.symm).trans ((hp.extend_apply _ _ x).trans (h x y hx))
  · unfold g
    rw [Function.extend, dite_eq_right H]
    exact hq.extend_apply _ _ y

private theorem combine {K : Language.{e,f}} (p : A →ᴸ K) (q : B →ᴸ K)
    (hp : p.Injective) (hq : q.Injective)
    (M : Type w) [Nonempty M] [A.Structure M] [B.Structure M] [M ⊨ S] [M ⊨ T]
    (hf : ∀ {n} (x : A.Functions n) (y : B.Functions n), p.onFunction x = q.onFunction y →
      ∀ v : Fin n → M, funMap x v = funMap y v)
    (hr : ∀ {n} (x : A.Relations n) (y : B.Relations n), p.onRelation x = q.onRelation y →
      ∀ v : Fin n → M, RelMap x v ↔ RelMap y v) :
    (p.onTheory S ∪ q.onTheory T).IsSatisfiable := by
  choose F Fp Fq using fun n => merge
    (X := A.Functions n) (Y := B.Functions n) (Z := K.Functions n) (V := (Fin n → M) → M)
    (fun x => p.onFunction x) (fun y => q.onFunction y) hp.onFunction hq.onFunction funMap funMap
    (fun x y h => funext (hf x y h))
  choose R Rp Rq using fun n => merge
    (X := A.Relations n) (Y := B.Relations n) (Z := K.Relations n) (V := (Fin n → M) → Prop)
    (fun x => p.onRelation x) (fun y => q.onRelation y) hp.onRelation hq.onRelation RelMap RelMap
    (fun x y h => funext fun v => propext (hr x y h v))
  let : K.Structure M := ⟨fun {n} => F n, fun {n} => R n⟩
  have : p.IsExpansionOn M :=
    ⟨fun x v => congrFun (Fp _ x) v, fun x v => congrFun (Rp _ x) v⟩
  have : q.IsExpansionOn M :=
    ⟨fun x v => congrFun (Fq _ x) v, fun x v => congrFun (Rq _ x) v⟩
  have : M ⊨ p.onTheory S ∪ q.onTheory T :=
    ((p.onTheory_model S).mpr ‹M ⊨ S›).union ((q.onTheory_model T).mpr ‹M ⊨ T›)
  exact Theory.Model.isSatisfiable M

private theorem initial (U : L.Theory) (h : U.IsComplete)
    (hi : i.onTheory U ⊆ S) (hj : j.onTheory U ⊆ T)
    (X : Theory.ModelType.{a,b,w} S) (Y : Theory.ModelType.{c,d,w} T) :
    Nonempty (Stage.{u,v,a,b,c,d,w} i j S T) := by
  let := i.reduct X
  let := j.reduct Y
  have : X ⊨ U := (i.onTheory_model U).mp (X.is_model.mono hi)
  have : Y ⊨ U := (j.onTheory_model U).mp (Y.is_model.mono hj)
  have eq : ElementarilyEquivalent L X Y :=
    (h.eq_complete_theory X).symm.trans (h.eq_complete_theory Y)
  obtain ⟨D,str,ne,⟨k⟩,⟨g⟩⟩ := elementaryJointExtension j X Y eq
  have : D ⊨ T := (g.theory_model_iff T).mp Y.is_model
  exact ⟨⟨X,Theory.ModelType.of T D,k⟩⟩

end Robinson

open Robinson

/-- Robinson joint consistency for theories in two sublanguages of an ambient language.
Every overlap must lift to the common language, separately for each kind and arity. -/
theorem robinson :
  ∀ {L : Language.{u,v}} {A : Language.{a,b}} {B : Language.{c,d}}
    {K : Language.{e,f}} (i : L →ᴸ A) (j : L →ᴸ B) (p : A →ᴸ K) (q : B →ᴸ K),
    p.Injective → q.Injective →
    (∀ {n} (x : A.Functions n) (y : B.Functions n), p.onFunction x = q.onFunction y →
      ∃ z : L.Functions n, i.onFunction z = x ∧ j.onFunction z = y) →
    (∀ {n} (x : A.Relations n) (y : B.Relations n), p.onRelation x = q.onRelation y →
      ∃ z : L.Relations n, i.onRelation z = x ∧ j.onRelation z = y) →
    ∀ (U : L.Theory) (S : A.Theory) (T : B.Theory),
    U.IsComplete → i.onTheory U ⊆ S → j.onTheory U ⊆ T →
    S.IsSatisfiable → T.IsSatisfiable →
    (p.onTheory S ∪ q.onTheory T).IsSatisfiable := by
  intro L A B K i j p q hp hq hf hr U S T h hi hj hS hT
  let X : Theory.ModelType.{a,b,max a b c d} S := Theory.ModelType.ulift.{a,b,max a b,max c d} hS.some
  let Y : Theory.ModelType.{c,d,max a b c d} T := Theory.ModelType.ulift.{c,d,max c d,max a b} hT.some
  obtain ⟨P⟩ := initial U h hi hj X Y
  obtain ⟨M,N,⟨E⟩⟩ := commonLimit P
  let e : M ≃ N := E.toEquiv
  let : A.Structure N := e.inducedStructure
  have : N ⊨ S := (e.inducedStructureEquiv.toElementaryEmbedding.theory_model_iff S).mp M.is_model
  apply combine p q hp hq N
  · intro n x y eq v
    obtain ⟨z,rfl,rfl⟩ := hf x y eq
    let tuple : Fin n → red j N := v
    have H := E.map_fun z (E.symm ∘ tuple)
    rw [← Function.comp_assoc, show (E ∘ E.symm) = id from funext E.apply_symm_apply,
      Function.id_comp] at H
    exact H
  · intro n x y eq v
    obtain ⟨z,rfl,rfl⟩ := hr x y eq
    let tuple : Fin n → red j N := v
    have H := E.map_rel z (E.symm ∘ tuple)
    rw [← Function.comp_assoc, show (E ∘ E.symm) = id from funext E.apply_symm_apply,
      Function.id_comp] at H
    exact H.symm

end JointFoundations.FND03
