import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C05_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Geometry
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Bases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Degree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ambient
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language Set Cardinal
open private cut cut_spec side bound finiteCover algebraicPack pack pack_spec
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Geometry
universe u v w z
namespace JointFoundations.FND03
open BF
noncomputable section
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {n k : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → M}

private def unary (D : Set M) := {a : Fin 1 → M | a 0 ∈ D}

omit [Nonempty M] in
private theorem defUnary (δ : TupleFormula L (n+1)) (c : Fin n → M) :
    (univ : Set M).Definable L (unary (unarySolutions δ c)) := by
  apply definable_iff_exists_formula_sum.mpr
  refine ⟨δ.relabel (Fin.cons (.inr 0) (fun i => .inl ⟨c i,trivial⟩)), ?_⟩
  ext a
  simp [unary,unarySolutions, Formula.realize_relabel,Fin.comp_cons]
  rfl

omit [Nonempty M] in
private theorem toUnary {X : Set (Fin 1 → M)} (h : (univ : Set M).Definable L X) :
    ∃ (k : ℕ) (ψ : TupleFormula L (k+1)) (d : Fin k → M), X = unary (unarySolutions ψ d) := by
  classical
  obtain ⟨A,_,ha⟩ := definable_iff_finitely_definable.mp h
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp ha
  let e := Fintype.equivFin (↥A)
  refine ⟨_, φ.relabel (Sum.elim (fun i => (e i).succ) (fun _ => 0)),
    fun i => (e.symm i).val, ?_⟩
  ext a
  simp only [unary,unarySolutions,mem_ofPred_eq,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with i|i
  · simp
  · rw [Subsingleton.elim i 0]; simp

private theorem rankInf (L : Language.{u,v}) [L.Structure M] (D : Set M) :
    morleyRankGE L (unary D) 1 ↔ D.Infinite := by
  have h := morleyRankGE_add_one L (unary D) 0
  rw [zero_add] at h
  rw [h]
  constructor
  · rintro ⟨S,hs,p⟩
    choose a ha using fun i => (morleyRankGE_zero ..).mp (hs i).2.2
    let f : ℕ → D := fun i => ⟨a i 0,(hs i).1 (ha i)⟩
    have inj : Function.Injective f := by
      intro i j hij
      have eq : a i = a j := funext fun t => by
        rw [Subsingleton.elim t 0]; exact congrArg Subtype.val hij
      exact by_contra fun ne => disjoint_left.mp (p ne) (ha i) (eq.symm ▸ ha j)
    exact infinite_coe_iff.mp (Infinite.of_injective f inj)
  · intro inf
    let e := inf.natEmbedding
    refine ⟨fun i => unary {(e i).val}, fun i => ⟨?_,Definable.singleton_of_mem L
      (mem_univ _),(morleyRankGE_zero ..).mpr ⟨fun _ => (e i).val,rfl⟩⟩,?_⟩
    · intro a ha
      change a 0 = (e i).val at ha
      exact show a 0 ∈ D by rw [ha]; exact (e i).property
    · intro i j ne
      exact disjoint_left.mpr fun a hi hj => ne (e.injective (Subtype.ext
        ((show a 0 = _ from hi).symm.trans hj)))

private theorem minimalCut (h : StronglyMinimal δ c) (ψ : TupleFormula L (k+1)) (d : Fin k → M) :
    (unarySolutions δ c ∩ unarySolutions ψ d).Finite ∨
    (unarySolutions δ c \ unarySolutions ψ d).Finite :=
  h.inExtension (ElementaryEmbedding.refl L M) ψ d

private theorem transferCut {κ : Cardinal.{z}} (sat : IsSaturated L M κ)
    (inf : (unarySolutions δ c).Infinite)
    (localCut : ∀ {k : ℕ} (ψ : TupleFormula L (k+1)) (d : Fin k → M),
      (unarySolutions δ c ∩ unarySolutions ψ d).Finite ∨
      (unarySolutions δ c \ unarySolutions ψ d).Finite) : StronglyMinimal δ c := by
  refine ⟨inf,?_⟩
  intro N _ _ e k ψ d
  let R := range fun i => (e (c i), c i)
  have hr : Good L R := by
    intro m a b hab φ
    have eq : a = e ∘ b := by
      funext j
      obtain ⟨i,hi⟩ := hab j
      exact (congrArg Prod.fst hi).symm.trans (congrArg e (congrArg Prod.snd hi))
    rw [eq,e.map_formula]
  have sm : Below κ (Fin n) := by
    unfold Below
    simpa using (natCast_lt_aleph0 (n := n)).trans_le sat.1
  obtain ⟨S,b,g,sub,hb⟩ := Good.many sat d hr (sm.rng _)
  have ex : ∃ t, (side (unarySolutions δ c) (unarySolutions ψ b) t).Finite :=
    (localCut ψ b).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨t,ht⟩ := ex
  obtain ⟨m,hm⟩ := finiteCover ht
  have test := g.all (Sum.elim (e ∘ c) d) (Sum.elim c b)
    (by rintro (i|i); exact sub ⟨i,rfl⟩; exact hb i) (bound (cut δ ψ t) m)
  rw [cut_spec,cut_spec] at test
  obtain ⟨f,hf⟩ := test.mpr hm
  have hf := (finite_range f).subset hf
  cases t
  · exact Or.inl hf
  · exact Or.inr hf

private theorem noSplit (h : StronglyMinimal δ c) {X Y : Set (Fin 1 → M)}
    (sx : X ⊆ unary (unarySolutions δ c)) (sy : Y ⊆ unary (unarySolutions δ c))
    (dx : (univ : Set M).Definable L X) (dy : (univ : Set M).Definable L Y)
    (rx : morleyRankGE L X 1) (ry : morleyRankGE L Y 1) (dis : Disjoint X Y) : False := by
  obtain ⟨k,ψ,d,rfl⟩ := toUnary dx
  obtain ⟨l,φ,b,rfl⟩ := toUnary dy
  rcases minimalCut h ψ d with hf|hf
  · exact (rankInf ..).mp rx (hf.subset fun x hx =>
      ⟨sx (a := fun _ => x) hx,hx⟩)
  · exact (rankInf ..).mp ry (hf.subset fun x hx =>
      ⟨sy (a := fun _ => x) hx,fun hy => disjoint_left.mp dis (show (fun _ => x) ∈ unary (unarySolutions ψ d) from hy) hx⟩)

theorem rankOneMinimal {κ : Cardinal.{z}} (sat : IsSaturated L M κ) {n : ℕ}
    (δ : TupleFormula L (n+1)) (c : Fin n → M) (inf : (unarySolutions δ c).Infinite) :
    HasMorleyDegree L {a : Fin 1 → M | a 0 ∈ unarySolutions δ c} 1 1 ↔
      StronglyMinimal δ c := by
  let D := unarySolutions δ c
  have hd := defUnary δ c
  constructor
  · intro deg
    apply transferCut sat inf
    intro k ψ d
    by_contra! bad
    let S := unarySolutions ψ d
    have ds := defUnary ψ d
    have rank (A : Set M) (ha : A ⊆ D) (hi : A.Infinite) : HasMorleyRank L (unary A) 1 :=
      ⟨(rankInf ..).mpr hi,fun r => deg.1.2 (morleyRankGE_mono (fun _ h => ha h) r)⟩
    have w : morleyDegreeWitness L (unary D) 1 2 := by
      refine ⟨![unary (D ∩ S),unary (D \ S)],?_,?_⟩
      · intro i
        fin_cases i
        · exact ⟨inter_subset_left,hd.inter ds,rank _ inter_subset_left bad.1⟩
        · exact ⟨sdiff_subset,hd.sdiff ds,rank _ sdiff_subset bad.2⟩
      · have dis : Disjoint (unary (D ∩ S)) (unary (D \ S)) :=
          disjoint_left.mpr fun _ h g => g.2 h.2
        intro i j ne
        fin_cases i <;> fin_cases j
        · exact (ne rfl).elim
        · exact dis
        · exact dis.symm
        · exact (ne rfl).elim
    exact (by decide : ¬ 2 ≤ 1) (deg.2.2 2 w)
  · intro h
    have r : HasMorleyRank L (unary D) 1 := by
      refine ⟨(rankInf ..).mpr inf,?_⟩
      intro hr
      obtain ⟨S,hs,p⟩ := (morleyRankGE_add_one ..).mp hr
      exact noSplit h (hs 0).1 (hs 1).1 (hs 0).2.1 (hs 1).2.1 (hs 0).2.2 (hs 1).2.2
        (p (show (0 : ℕ) ≠ 1 by decide))
    refine ⟨r,⟨fun _ => unary D,fun _ => ⟨Subset.rfl,hd,r⟩,
      fun i j ne => (ne (Subsingleton.elim i j)).elim⟩,?_⟩
    rintro k ⟨S,hs,p⟩
    by_contra! hk
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,hk⟩
    exact noSplit h (hs i).1 (hs j).1 (hs i).2.1 (hs j).2.1 (hs i).2.2.1 (hs j).2.2.1
      (p (show i ≠ j from fun eq => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val eq)))

private theorem genericTest (h : StronglyMinimal δ c) {A : Set M} {x : M}
    (hx : x ∈ unarySolutions δ c) (hn : x ∉ acl L A) (hc : range c ⊆ A)
    (ψ : TupleFormula L (k+1)) (d : Fin k → M) (hd : range d ⊆ A) :
    x ∈ unarySolutions ψ d ↔ (unarySolutions δ c \ unarySolutions ψ d).Finite := by
  have avoid (t : Bool) (hf : (side (unarySolutions δ c) (unarySolutions ψ d) t).Finite) :
      x ∉ side (unarySolutions δ c) (unarySolutions ψ d) t := by
    have eq : {z | (cut δ ψ t).Realize (fun i => i.elim z (Sum.elim c d))} =
        side (unarySolutions δ c) (unarySolutions ψ d) t := by
      ext z
      cases t <;> simp [cut,side,Formula.realize_relabel,Fin.comp_cons] <;> rfl
    have ha : ∀ i, Sum.elim c d i ∈ A := by
      rintro (i|i)
      · exact hc (mem_range_self i)
      · exact hd (mem_range_self i)
    rw [← eq] at hf ⊢
    exact fun hm => hn (algebraicPack _ _ ha hm hf)
  constructor
  · intro hm
    exact (minimalCut h ψ d).resolve_left fun hf => avoid false hf ⟨hx,hm⟩
  · intro hf
    exact by_contra fun hm => avoid true hf ⟨hx,hm⟩

private def FreeTuple (L : Language.{u,v}) [L.Structure M] (D C : Set M) (a : Fin k → M) :=
  ∀ i, a i ∈ D ∧ a i ∉ acl L ((range a \ {a i}) ∪ C)

private theorem peel {D C : Set M} (a : Fin (k+1) → M) (inj : Function.Injective a)
    (ha : FreeTuple L D C a) :
    Function.Injective (Fin.tail a) ∧ FreeTuple L D C (Fin.tail a) ∧
    a 0 ∉ acl L (range (Fin.tail a) ∪ C) := by
  have sub : range (Fin.tail a) ⊆ range a := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,rfl⟩
  refine ⟨inj.comp (Fin.succ_injective _),fun i => ⟨(ha i.succ).1,fun hm =>
    (ha i.succ).2 (acl_mono L (union_subset_union (sdiff_subset_sdiff sub Subset.rfl) Subset.rfl) hm)⟩,
    fun hm => (ha 0).2 (acl_mono L (union_subset_union ?_ Subset.rfl) hm)⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.succ,rfl⟩,fun eq => Fin.succ_ne_zero i (inj eq)⟩

private theorem sameTests (h : StronglyMinimal δ c) (a b : Fin k → M)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (ha : FreeTuple L (unarySolutions δ c) (range c) a)
    (hb : FreeTuple L (unarySolutions δ c) (range c) b) :
    ∀ φ : L.Formula (Fin n ⊕ Fin k), φ.Realize (Sum.elim c a) ↔ φ.Realize (Sum.elim c b) := by
  induction k with
  | zero =>
    rw [Subsingleton.elim a b]
    exact fun _ => Iff.rfl
  | succ k ih =>
    obtain ⟨ia',ha',na⟩ := peel a ia ha
    obtain ⟨ib',hb',nb⟩ := peel b ib hb
    have ht := ih _ _ ia' ib' ha' hb'
    intro φ
    let α := Fin n ⊕ Fin k
    let f : Fin n ⊕ Fin (k+1) → Option α :=
      Sum.elim (some ∘ Sum.inl) (Fin.cons none (some ∘ Sum.inr))
    let q := φ.relabel f
    let E := (Fintype.equivFin α).symm
    obtain ⟨χ,hχ⟩ := definableCofinite h (pack q)
    let test := χ.relabel (Sum.elim Sum.inl E)
    have step (s : Fin (k+1) → M) (hs : s 0 ∈ unarySolutions δ c)
        (ns : s 0 ∉ acl L (range (Fin.tail s) ∪ range c)) :
        φ.Realize (Sum.elim c s) ↔ test.Realize (Sum.elim c (Fin.tail s)) := by
      let t := Sum.elim c (Fin.tail s)
      have sub : range (t ∘ E) ⊆ range (Fin.tail s) ∪ range c := by
        apply range_subset_iff.mpr
        intro i
        change t (E i) ∈ _
        cases E i with
        | inl j => exact .inr ⟨j,rfl⟩
        | inr j => exact .inl ⟨j,rfl⟩
      unfold test
      rw [Formula.realize_relabel,Sum.comp_elim,
        show Sum.elim c (Fin.tail s) ∘ Sum.inl = c from rfl,hχ,
        ← genericTest h hs ns subset_union_right (pack q) _ sub]
      change _ ↔ s 0 ∈ unarySolutions (pack q) (t ∘ (Fintype.equivFin α).symm)
      rw [pack_spec,mem_ofPred_eq]
      unfold q
      rw [Formula.realize_relabel]
      apply iff_of_eq
      congr 1
      funext i
      rcases i with i|i
      · rfl
      · cases i using Fin.cases <;> simp [f,t,Fin.tail]
    exact (step a (ha 0).1 na).trans ((ht test).trans (step b (hb 0).1 nb).symm)

theorem minimalGeometry (h : StronglyMinimal δ c) (E : Set M) (he : E ⊆ unarySolutions δ c) :
    let cl := fun X : Set M => acl L (X ∪ range c) ∩ E
    IsPregeometryOn E cl ∧ (∃ B, ClBasis cl E B) ∧
    (∀ B C, ClBasis cl E B → ClBasis cl E C → #B = #C) ∧
    ∀ {k : ℕ} (a b : Fin k → M),
      range a ⊆ E → range b ⊆ E → Function.Injective a → Function.Injective b →
      ClIndependent cl (range a) → ClIndependent cl (range b) →
      (namedTheory L (range c)).typeOf a = (namedTheory L (range c)).typeOf b := by
  intro cl
  let D := unarySolutions δ c
  let g := fun X : Set M => acl L (X ∪ range c) ∩ D
  obtain ⟨bd,ext,mon,idem,fin,ex⟩ := aclPregeometry h (range c) Subset.rfl
  have geom : IsPregeometryOn D g := by
    refine ⟨fun {_} _ => bd _,fun {_} => ext _,?_,?_,?_⟩
    · intro X Y _ _ hs
      exact (mon hs).trans (idem Y).le
    · intro X x _ hx
      obtain ⟨F,hf,sub,hm⟩ := (fin X x).mp hx
      exact ⟨F,sub,hf,hm⟩
    · intro X x y _ _ hy
      exact ex X x y hy
  have ge : IsPregeometryOn E cl := by
    have eq : (fun X => g (X ∪ ∅) ∩ E) = cl := by
      funext X
      simp only [g,cl,union_empty,inter_assoc,inter_eq_self_of_subset_right he,D]
    rw [← eq]
    exact geom.induced he (empty_subset _)
  obtain ⟨B,_,hb⟩ := ge.extendBasis (empty_subset E) (by intro x hx; cases hx)
  refine ⟨ge,⟨B,hb⟩,fun _ _ => ge.basisCardinal,?_⟩
  intro k a b sa sb ia ib ha hb
  have free (s : Fin k → M) (hs : range s ⊆ E) (ind : ClIndependent cl (range s)) :
      FreeTuple L D (range c) s := fun i =>
    ⟨he (hs ⟨i,rfl⟩),fun hx => ind _ ⟨i,rfl⟩ ⟨hx,hs ⟨i,rfl⟩⟩⟩
  have ht := sameTests h a b ia ib (free a sa ha) (free b sb hb)
  choose r hr using fun x : range c => x.property
  apply SetLike.ext
  intro φ
  obtain ⟨ψ,rfl⟩ := Formula.equivSentence.surjective φ
  rw [Theory.CompleteType.formula_mem_typeOf,Theory.CompleteType.formula_mem_typeOf]
  refine (namesToVariables (L := L) a default ψ).symm.trans (Iff.trans ?_
    (namesToVariables (L := L) b default ψ))
  let p : L.Formula (range c ⊕ Fin k) := BoundedFormula.constantsVarsEquiv ψ
  let f : range c ⊕ Fin k → Fin n ⊕ Fin k := Sum.elim (Sum.inl ∘ r) Sum.inr
  have eq (s : Fin k → M) : Sum.elim c s ∘ f = Sum.elim (Subtype.val : range c → M) s := by
    funext i
    rcases i with i|i
    · exact hr i
    · rfl
  have test := ht (p.relabel f)
  rw [Formula.realize_relabel,Formula.realize_relabel,eq,eq] at test
  exact test

theorem modelClosure {N : Type z} [L.Structure N] [Nonempty N] (e : N ↪ₑ[L] M) {n : ℕ}
    (δ : TupleFormula L (n+1)) (c : Fin n → M) (hc : range c ⊆ range e)
    (X : Set M) (hx : X ⊆ range e) :
    acl L (X ∪ range c) ∩ unarySolutions δ c =
      acl L (X ∪ range c) ∩ (unarySolutions δ c ∩ range e) := by
  have sub := acl_subset_range L e _ (union_subset hx hc)
  exact Subset.antisymm (fun _ h => ⟨h.1,h.2,sub h.1⟩) (fun _ h => ⟨h.1,h.2.1⟩)

end
end JointFoundations.FND03
