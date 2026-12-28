import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PureExtension
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PureEquations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes

open FirstOrder FirstOrder.Language Cardinal Module
namespace JointFoundations.FND03
namespace PureExtension
variable {G U : Type*} [AddCommGroup G] [AddCommGroup U]
local notation "L" => addGroupLanguage

private lemma mulTerm {A : Set U} {α : Type} (t : L[[A]].Term α) (k : ℤ) :
    ∃ s : L[[A]].Term α, ∀ v : α → U, s.realize v = k • t.realize v := by
  let plus := ((L).lhomWithConstants A).onFunction (n := 2) AddGroupFunc.add
  let minus := ((L).lhomWithConstants A).onFunction (n := 1) AddGroupFunc.neg
  have nat (n : ℕ) : ∃ s : L[[A]].Term α, ∀ v : α → U, s.realize v = n • t.realize v := by
    induction n with
    | zero =>
      refine ⟨plus.apply₂ t (minus.apply₁ t), fun v => ?_⟩
      rw [Term.realize_functions_apply₂, Term.realize_functions_apply₁, zero_smul]
      exact add_neg_cancel _
    | succ n ih =>
      obtain ⟨s,hs⟩ := ih
      refine ⟨plus.apply₂ s t, fun v => ?_⟩
      rw [Term.realize_functions_apply₂, hs, succ_nsmul]
      rfl
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using nat n
  | negSucc n =>
    obtain ⟨s,hs⟩ := nat (n+1)
    refine ⟨minus.apply₁ s, fun v => ?_⟩
    rw [Term.realize_functions_apply₁, hs, Int.negSucc_eq, neg_smul, ← Nat.cast_succ, natCast_zsmul]
    rfl

private lemma constraint {A : Set U} (b : A) (k n : ℤ) :
    ∃ φ : L[[A]].Formula (Fin 1), ∀ v : Fin 1 → U,
      φ.Realize v ↔ ∃ y : U, n • y = b.val + k • v 0 := by
  obtain ⟨s,hs⟩ := mulTerm (A := A) (α := Fin 1 ⊕ Fin 1) (.var (.inl 0)) k
  obtain ⟨t,ht⟩ := mulTerm (A := A) (α := Fin 1 ⊕ Fin 1) (.var (.inr 0)) n
  let plus := ((L).lhomWithConstants A).onFunction (n := 2) AddGroupFunc.add
  let ψ : L[[A]].BoundedFormula (Fin 1) 1 :=
    Term.bdEqual t (plus.apply₂ ((L).con b).term s)
  refine ⟨ψ.exs, fun v => ?_⟩
  rw [BoundedFormula.realize_exs]
  simp only [ψ, BoundedFormula.realize_bdEqual, ht, Term.realize_functions_apply₂, hs]
  exact ⟨fun ⟨x,h⟩ => ⟨x 0,h⟩, fun ⟨x,h⟩ => ⟨fun _ => x,h⟩⟩

private lemma simultaneous (sat : IsSaturated L U (ℵ_ 1 : Cardinal.{0}))
    {I : Type} [Countable I] (b : I → U) (k n : I → ℤ)
    (fin : ∀ s : Finset I, ∃ x : U, ∀ i ∈ s, ∃ y : U, n i • y = b i + k i • x) :
    ∃ x : U, ∀ i, ∃ y : U, n i • y = b i + k i • x := by
  let A := Set.range b
  choose φ hφ using fun i => constraint (A := A) ⟨b i,i,rfl⟩ (k i) (n i)
  let T := namedTheory L A
  let C := fun i => T.typesWith (Formula.equivSentence (φ i))
  have h : (⋂ i, C i).Nonempty := by
    apply CompactSpace.iInter_nonempty (fun i => CompleteType.isClosed_typesWith _)
    intro s
    obtain ⟨x,hx⟩ := fin s
    refine ⟨T.typeOf (fun _ : Fin 1 => x), Set.mem_iInter₂.mpr fun i hi => ?_⟩
    exact Theory.CompleteType.formula_mem_typeOf.mpr ((hφ i _).mpr (hx i hi))
  obtain ⟨p,hp⟩ := h
  have small : Cardinal.lift.{0} (#A) < Cardinal.lift (ℵ_ 1 : Cardinal.{0}) := by
    have : Countable A := Set.countable_range b
    simp
  obtain ⟨v,rfl⟩ := sat.2 A small p
  refine ⟨v 0,fun i => (hφ i v).mp ?_⟩
  exact Theory.CompleteType.formula_mem_typeOf.mp (Set.mem_iInter.mp hp i)

-- Including n = 0 forces the relation to be single-valued.
private def Good (S : AddSubgroup (G × U)) : Prop :=
  ∀ p ∈ S, ∀ (n : ℤ) (y : G), n • y = p.1 → ∃ z : U, n • z = p.2

variable {S : AddSubgroup (G × U)}

private lemma unique (h : Good S) {a : G} {b c : U} (hb : (a,b) ∈ S) (hc : (a,c) ∈ S) :
    b = c := by
  obtain ⟨z,hz⟩ := h _ (S.sub_mem hb hc) 0 0 (by simp)
  exact sub_eq_zero.mp (by simpa using hz.symm)

-- A finite tuple in G can be sent to U respecting every linear combination
-- already prescribed by the graph.
private lemma transfer (h : Good S) {J : Type*} [Fintype J]
    (B : Basis J ℤ (J → ℤ)) (E : (J → ℤ) →ₗ[ℤ] G) :
    ∃ T : (J → ℤ) →ₗ[ℤ] U, ∀ v b, (E v,b) ∈ S → T v = b := by
  classical
  let N := (S.map (AddMonoidHom.fst G U)).toIntSubmodule.comap E
  obtain ⟨m,s⟩ := N.smithNormalForm B
  have lift (i : Fin m) : ∃ z : U, (E (s.bN i : J → ℤ), s.a i • z) ∈ S := by
    obtain ⟨p,hp,he⟩ := AddSubgroup.mem_map.mp
      (show E (s.bN i : J → ℤ) ∈ S.map (AddMonoidHom.fst G U) from (s.bN i).property)
    change p.1 = E (s.bN i : J → ℤ) at he
    obtain ⟨z,hz⟩ := h p hp (s.a i) (E (s.bM (s.f i))) (by rw [he, s.snf, map_smul])
    exact ⟨z, by rw [hz, ← he]; exact hp⟩
  choose z hz using lift
  let T := s.bM.constr ℤ (Function.extend s.f z (fun _ => (0 : U)))
  let F := (E.prod T).comp N.subtype
  have mem (i : Fin m) : F (s.bN i) ∈ S := by
    change (E (s.bN i : J → ℤ), T (s.bN i : J → ℤ)) ∈ S
    have ht : T (s.bN i : J → ℤ) = s.a i • z i := by
      rw [s.snf, map_smul]
      simp only [T, Basis.constr_basis, s.f.injective.extend_apply]
    rw [ht]
    exact hz i
  refine ⟨T, fun v b hv => ?_⟩
  have hn : v ∈ N := AddSubgroup.mem_map.mpr ⟨(E v,b),hv,rfl⟩
  suffices F ⟨v,hn⟩ ∈ S from unique h this hv
  rw [← s.bN.sum_repr (⟨v,hn⟩ : N), map_sum]
  apply S.sum_mem
  intro i _
  rw [map_smul]
  exact S.zsmul_mem (mem i) _

private lemma finiteConstraints (h : Good S) (x : G) {I : Type} [Fintype I]
    (p : I → G × U) (hp : ∀ i, p i ∈ S) (k n : I → ℤ)
    (sol : ∀ i, ∃ y : G, n i • y = (p i).1 + k i • x) :
    ∃ u : U, ∀ i, ∃ z : U, n i • z = (p i).2 + k i • u := by
  classical
  choose y hy using sol
  let B := Pi.basisFun ℤ (Option I)
  let E := B.constr ℤ (fun j => Option.elim j x y)
  obtain ⟨T,hT⟩ := transfer h B E
  refine ⟨T (B none), fun i => ⟨T (B (some i)), ?_⟩⟩
  let v := n i • B (some i) - k i • B none
  have he : E v = (p i).1 := by
    simp only [v, E, map_sub, map_smul, Basis.constr_basis, Option.elim, hy, add_sub_cancel_right]
  have ht := hT v (p i).2 (by rw [he]; exact hp i)
  simp only [v, map_sub, map_smul] at ht
  exact sub_eq_iff_eq_add.mp ht

private lemma step (h : Good S) (sat : IsSaturated L U (ℵ_ 1 : Cardinal.{0})) (x : G) :
    ∃ u : U, Good (S ⊔ AddSubgroup.zmultiples (x,u)) := by
  let I := {a : ℤ × ℤ // ∃ p ∈ S, ∃ y : G, a.2 • y = p.1 + a.1 • x}
  choose p hp hy using fun i : I => i.property
  let k := fun i : I => i.val.1
  let n := fun i : I => i.val.2
  obtain ⟨u,hu⟩ := simultaneous sat (fun i => (p i).2) k n (by
    intro s
    obtain ⟨u,hu⟩ := finiteConstraints h x (fun i : s => p i) (fun i => hp i)
      (fun i => k i) (fun i => n i) (fun i => hy i)
    exact ⟨u, fun i hi => hu ⟨i,hi⟩⟩)
  refine ⟨u, ?_⟩
  intro q hq m y ey
  obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hq
  obtain ⟨l,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  change m • y = a.1 + l • x at ey
  change ∃ z : U, m • z = a.2 + l • u
  let i : I := ⟨(l,m),a,ha,y,ey⟩
  obtain ⟨y',ey'⟩ := hy i
  obtain ⟨z,ez⟩ := hu i
  change m • y' = (p i).1 + l • x at ey'
  change m • z = (p i).2 + l • u at ez
  -- Subtracting the representative cancels the new variable.
  obtain ⟨w,ew⟩ := h _ (S.sub_mem ha (hp i)) m (y - y') (by
    rw [smul_sub, ey, ey', add_sub_add_right_eq_sub]; rfl)
  change m • w = a.2 - (p i).2 at ew
  exact ⟨w + z, by rw [smul_add, ew, ez, ← add_assoc, sub_add_cancel]⟩

open private pureInt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PureEquations

private lemma initial (D : AddSubgroup G) (hd : Pure D) (f : D →+ U) :
    Good (D.subtype.prod f).range := by
  rintro _ ⟨d,rfl⟩ n y hy
  change n • y = (d : G) at hy
  obtain ⟨e,he⟩ := pureInt hd n y (by rw [hy]; exact d.property)
  have eq : n • e = d := Subtype.ext (he.trans hy)
  exact ⟨f e, by rw [← map_zsmul, eq]; rfl⟩

private lemma maximalGraph (S₀ : AddSubgroup (G × U)) (h₀ : Good S₀) :
    ∃ S, S₀ ≤ S ∧ Maximal Good S := by
  apply zorn_le_nonempty₀ {S : AddSubgroup (G × U) | Good S} _ S₀ h₀
  intro c hc chain a ha
  let : Nonempty c := ⟨⟨a,ha⟩⟩
  have dir : Directed (· ≤ ·) (fun i : c => i.val) := by
    intro i j
    obtain ⟨b,hb,hi,hj⟩ := chain.directedOn _ i.property _ j.property
    exact ⟨⟨b,hb⟩,hi,hj⟩
  refine ⟨⨆ i : c, i.val, ?_, fun b hb => le_iSup (fun i : c => i.val) ⟨b,hb⟩⟩
  intro p hp
  obtain ⟨i,hi⟩ := (AddSubgroup.mem_iSup_of_directed dir).mp hp
  exact (show Good i.val from hc i.property) p hi

end PureExtension

variable {G U : Type*} [AddCommGroup G] [AddCommGroup U]

open PureExtension in
theorem pureExtension (D : AddSubgroup G) (hd : Pure D)
    (sat : IsSaturated addGroupLanguage U (ℵ_ 1 : Cardinal.{0})) (f : D →+ U) :
    ∃ F : G →+ U, ∀ d : D, F d = f d := by
  obtain ⟨S,sub,maxS⟩ := maximalGraph _ (initial D hd f)
  have total (x : G) : ∃ u : U, (x,u) ∈ S := by
    obtain ⟨u,hu⟩ := step maxS.1 sat x
    have incl : AddSubgroup.zmultiples (x,u) ≤ S := le_sup_right.trans (maxS.2 hu le_sup_left)
    exact ⟨u, incl (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩)⟩
  choose g hg using total
  let F : G →+ U := {
    toFun := g
    map_zero' := unique maxS.1 (hg 0) S.zero_mem
    map_add' := fun x y => unique maxS.1 (hg _) (S.add_mem (hg x) (hg y)) }
  exact ⟨F, fun d => unique maxS.1 (hg d) (sub ⟨d,rfl⟩)⟩

end JointFoundations.FND03
