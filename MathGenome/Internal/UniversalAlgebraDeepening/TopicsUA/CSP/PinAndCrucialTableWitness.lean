import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PinAndCrucialTableWitness
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FailingStrongCaps
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Composition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.Images
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ExistenceOfDividingStep

namespace TopicsUA.CSP.PinAndCrucialTableWitness

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec
open FailingStrongCapsSpec
open PinAndCrucialTableWitnessSpec

set_option backward.isDefEq.respectTransparency false

universe u v

variable {V : Type v} {D : V → Type u} {n : ℕ}
variable {A : ∀ j, Algebra (signature n) (D j)}

private theorem update_op {J : Type v} [DecidableEq J] {X : J → Type u}
    (M : ∀ j, Algebra (signature n) (X j)) (c : J)
    (a : Fin n → ∀ j, X j) (b : Fin n → X c) :
    (Algebra.pi M).op () (fun i => Function.update (a i) c (b i)) =
      Function.update ((Algebra.pi M).op () a) c ((M c).op () b) := by
  funext j
  by_cases h : j = c
  · subst j
    simp [Algebra.pi]
  · simp [Algebra.pi, Function.update_of_ne h]

private theorem restrict_update [DecidableEq V] {p : Finset V}
    (x : p) (a : ∀ j, D j) (b : D x.val) :
    (fun i : p => Function.update a x.val b i.val) =
      Function.update (fun i : p => a i.val) x b := by
  funext i
  by_cases h : i = x
  · subst i
    simp
  · have hn : i.val ≠ x.val := fun e => h (Subtype.ext e)
    simp [Function.update_of_ne h, Function.update_of_ne hn]

variable {I : TableInstance D} {k : I.Index} {x : (I.table k).scope}
variable {ω : Congruence (A x.val)}

private theorem update_row [DecidableEq V] (hrect : (I.table k).RectangularAtSpec x)
    (hω : CrucialInstanceSpec.isRowCongruence (I.table k) A x ω)
    {r : ScopeTuple D (I.table k).scope} (hr : r ∈ (I.table k).rows)
    {b : D x.val} (hb : ω (r x) b) :
    Function.update r x b ∈ (I.table k).rows := by
  let col : ∀ j : {j : (I.table k).scope // j ≠ x}, D j.val.val := fun j => r j.val
  have hc : col ∈ (I.table k).rowSpec x (r x) := ⟨r, hr, rfl, fun _ => rfl⟩
  have he := hrect ((hω _ _).mp hb)
  obtain ⟨s, hs, hsx, hsc⟩ := he ▸ hc
  have hEq : s = Function.update r x b := by
    funext j
    by_cases e : j = x
    · subst j
      simpa using hsx
    · rw [Function.update_of_ne e]
      exact hsc ⟨j, e⟩
  rwa [← hEq]

private theorem related_of_update_rows [DecidableEq V]
    (hω : CrucialInstanceSpec.isRowCongruence (I.table k) A x ω)
    {r : ScopeTuple D (I.table k).scope} (hr : r ∈ (I.table k).rows)
    {b : D x.val} (hs : Function.update r x b ∈ (I.table k).rows) : ω (r x) b := by
  apply (hω _ _).mpr
  exact ⟨fun j => r j.val, ⟨r, hr, rfl, fun _ => rfl⟩,
    ⟨_, hs, Function.update_self .., fun j => Function.update_of_ne j.property ..⟩⟩

private theorem widen_selected_row (hc : (I.table k).CompatibleSpec A)
    (hs : (I.table k).SubdirectSpec)
    (hω : CrucialInstanceSpec.isRowCongruence (I.table k) A x ω)
    (hirr : Bridges.Spec.IsIrreducible ω) :
    letI := Classical.decEq V
    (I.table k).StrictWeakeningSpec A
      {r | ∃ b, (r x, b) ∈ leastExtension ω ∧
        Function.update r x b ∈ (I.table k).rows} := by
  classical
  have he : leastExtension ω ∈ Bridges.Spec.strictExtensions ω :=
    (Strong.leastExtension_isLeast hirr).1
  let R : Set (ScopeTuple D (I.table k).scope) := {r | ∃ b, (r x, b) ∈ leastExtension ω ∧
    Function.update r x b ∈ (I.table k).rows}
  refine ⟨Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩, ?_⟩
  · intro r hr
    exact ⟨r x, he.2.2.le (show (r x, r x) ∈ Bridges.Spec.congruenceGraph ω from ω.refl _),
      by simpa only [Function.update_eq_self] using hr⟩
  · intro hEq
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.exists_of_ssubset he.2.2
    have hb : b ∈ (I.table k).unarySpec x := (hs x).symm ▸ Set.mem_univ b
    obtain ⟨r, hr, hrx⟩ := hb
    have hr' : Function.update r x a ∈ R := by
      refine ⟨b, ?_, ?_⟩
      · simpa only [Function.update_self] using hab
      · simpa [Function.update_idem, ← hrx, Function.update_eq_self] using hr
    have hr'' : Function.update r x a ∈ (I.table k).rows := hEq.symm ▸ hr'
    apply hne
    change ω a b
    rw [← hrx]
    exact ω.symm (related_of_update_rows hω hr hr'')
  · intro f a ha
    cases f
    choose b hb hrow using ha
    refine ⟨(A x.val).op () b, he.1 () (fun i => (a i x, b i)) hb, ?_⟩
    erw [← update_op (fun j : (I.table k).scope => A j.val) x a b]
    exact hc () _ hrow

private def liftTheta (x : V) (a : ∀ j, D j) :
    ∀ j : Option V, D (duplicateParent x j)
  | none => a x
  | some j => a j

private def pairAssignments (x : V) (a : ∀ j : Option V, D (duplicateParent x j))
    (b : ∀ j, D j) : ∀ j : Option V ⊕ V, D (joinedParent x j)
  | .inl j => a j
  | .inr j => b j

private theorem liftTheta_mem (hirr : Bridges.Spec.IsIrreducible ω)
    {a : ∀ j, D j} (ha : a ∈ I.solutionsSpec) : liftTheta x.val a ∈ theta I k x ω := by
  classical
  refine ⟨fun l _ => ha l, ?_, ?_⟩
  · change (I.table k).holdsSpec (Function.update a x.val (a x.val))
    rw [Function.update_eq_self]
    exact ha k
  · exact (Strong.leastExtension_isLeast hirr).1.2.2.le
      (show (a x.val, a x.val) ∈ Bridges.Spec.congruenceGraph ω from ω.refl _)

private theorem liftJoined_mem (hirr : Bridges.Spec.IsIrreducible ω)
    {a : ∀ j, D j} (ha : a ∈ I.solutionsSpec) :
    pairAssignments x.val (liftTheta x.val a) a ∈ joined I k x ω :=
  ⟨liftTheta_mem hirr ha, ha, ω.refl _⟩

private theorem theta_subdirect (hirr : Bridges.Spec.IsIrreducible ω)
    (hI : I.SubdirectSolutionsSpec) : Subdirect (theta I k x ω) := by
  intro j b
  obtain ⟨a, ha, e⟩ := hI (duplicateParent x.val j) b
  exact ⟨liftTheta x.val a, liftTheta_mem hirr ha, by cases j <;> exact e⟩

private theorem joined_subdirect (hirr : Bridges.Spec.IsIrreducible ω)
    (hI : I.SubdirectSolutionsSpec) : Subdirect (joined I k x ω) := by
  intro j b
  obtain ⟨a, ha, e⟩ := hI (joinedParent x.val j) b
  refine ⟨pairAssignments x.val (liftTheta x.val a) a, liftJoined_mem hirr ha, ?_⟩
  rcases j with (j | j)
  · cases j <;> exact e
  · exact e

private theorem theta_meets [∀ j, Finite (D j)] (hc : I.CompatibleSpec A)
    (hs : I.SubdirectSolutionsSpec) (hω : CrucialInstanceSpec.isRowCongruence (I.table k) A x ω)
    (hirr : Bridges.Spec.IsIrreducible ω) {C : ∀ j, Set (D j)}
    (hcr : CrucialInstanceSpec.crucialTable I A C k) :
    Meets (theta I k x ω) (thetaCaps x.val C Set.univ) := by
  classical
  obtain ⟨a, ha, hac⟩ := ((I.replaceByWeakenings A k).cap_solvable_iff C).mp hcr.2.1
  obtain ⟨hother, hweak⟩ := (I.replaceByWeakenings_solutions_iff A k a).mp ha
  have hsub : (I.table k).SubdirectSpec := by
    intro i
    apply Set.eq_univ_of_forall
    intro b
    obtain ⟨s, hsI, hsb⟩ := hs i.val b
    exact ⟨fun j => s j.val, hsI k, hsb⟩
  obtain ⟨b, hb, hrow⟩ := hweak _ (widen_selected_row (hc k) hsub hω hirr)
  let a' : ∀ j : Option V, D (duplicateParent x.val j) := fun j =>
    match j with | none => b | some j => a j
  refine ⟨a', ⟨hother, ?_, hb⟩, ?_⟩
  · change (fun i : (I.table k).scope => Function.update a x.val b i.val) ∈ (I.table k).rows
    rwa [restrict_update]
  · intro j
    cases j with
    | none => exact Set.mem_univ _
    | some j => exact hac j

private theorem theta_compatible (hc : I.CompatibleSpec A)
    (hirr : Bridges.Spec.IsIrreducible ω) :
    IsSubuniverse (Algebra.pi (fun j : Option V => A (duplicateParent x.val j)))
      (theta I k x ω) := by
  classical
  intro f a ha
  cases f
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    exact hc l () (fun i j => a i (some j.val)) (fun i => (ha i).1 l hl)
  · change (I.table k).holdsSpec
      (Function.update ((Algebra.pi A).op () (fun i j => a i (some j))) x.val
        ((A x.val).op () (fun i => a i none)))
    erw [← update_op A x.val (fun i j => a i (some j)) (fun i => a i none)]
    exact hc k () _ (fun i => (ha i).2.1)
  · exact (Strong.leastExtension_isLeast hirr).1.1 ()
      (fun i => (a i (some x.val), a i none)) (fun i => (ha i).2.2)

private theorem joined_compatible (hc : I.CompatibleSpec A)
    (hirr : Bridges.Spec.IsIrreducible ω) :
    IsSubuniverse (Algebra.pi (fun j : Option V ⊕ V => A (joinedParent x.val j)))
      (joined I k x ω) := by
  intro f a ha
  refine ⟨theta_compatible hc hirr f (fun i j => a i (.inl j)) (fun i => (ha i).1), ?_, ?_⟩
  · intro l
    exact hc l f (fun i j => a i (.inr j.val)) (fun i => (ha i).2.1 l)
  · exact ω.compatible f _ _ (fun i => (ha i).2.2)


section Chains

variable {X : Type u} [Finite X] {M : Algebra (signature n) X}

private def chainLabel : StepType M → StepType M
  | .L σ | .PC σ => .D σ
  | T => T

private theorem chainLabel_step {T : StepType M} {C B : Set X}
    (h : isStep () T C B) : isStep () (chainLabel T) C B := by
  cases T with
  | L σ | PC σ => exact ⟨h.1, h.1.2.1, h.2.2⟩
  | _ => exact h

omit [Finite X] in
private theorem chainLabel_type {T : StepType M} (h : ∀ t, T ≠ .multiple t) :
    isChainType (chainLabel T) := by
  cases T with
  | multiple t => exact (h t rfl).elim
  | _ => trivial

private def appendStep {H B C : Set X} (c : Chain M () B H) (T : StepType M)
    (ht : isChainType T) (h : isStep () T C B) : Chain M () C H := by
  let domain : Fin (c.length + 2) → Set X := Fin.snoc c.domain C
  let label : Fin (c.length + 1) → StepType M := Fin.snoc c.label T
  have old (j : Fin (c.length + 1)) : domain j.castSucc = c.domain j := Fin.snoc_castSucc _ _ _
  have last : domain (Fin.last (c.length + 1)) = C := Fin.snoc_last _ _
  have oldLabel (j : Fin c.length) : label j.castSucc = c.label j := Fin.snoc_castSucc _ _ _
  have lastLabel : label (Fin.last c.length) = T := Fin.snoc_last _ _
  refine ⟨c.ambient, c.length + 1, domain, (old 0).trans c.first, last, ?_, label, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [last]
      exact (Strong.IsStep.properSubalgebra h).1
    · rw [old]
      exact c.subalgebra i
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [lastLabel]
      exact ht
    · rw [oldLabel]
      exact c.chainType i
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change isStep () (label (Fin.last c.length)) (domain (Fin.last (c.length + 1)))
        (domain (Fin.last c.length).castSucc)
      rw [lastLabel, last, old, c.last]
      exact h
    · rw [oldLabel, ← Fin.castSucc_succ, old, old]
      exact c.step i

private theorem upperCap_append_last {H B C : Set X} (c : Chain M () B H)
    (T : StepType M) (ht : isChainType T) (h : isStep () T C B) :
    (appendStep c T ht h).domain ⟨c.length, by change c.length < c.length + 2; omega⟩ = B := by
  let ds : Fin (c.length + 2) → Set X := Fin.snoc c.domain C
  change ds (Fin.last c.length).castSucc = B
  exact (show ds (Fin.last c.length).castSucc = c.domain (Fin.last c.length) from
    Fin.snoc_castSucc _ _ _).trans c.last

private theorem label_append_last {H B C : Set X} (c : Chain M () B H)
    (T : StepType M) (ht : isChainType T) (h : isStep () T C B)
    (hp : 0 < (appendStep c T ht h).length) :
    (appendStep c T ht h).label ⟨(appendStep c T ht h).length - 1, by omega⟩ = T := by
  let labels : Fin (c.length + 1) → StepType M := Fin.snoc c.label T
  let j : Fin (c.length + 1) := ⟨(c.length + 1) - 1, by omega⟩
  change labels j = T
  have e : j = Fin.last c.length := Fin.ext (Nat.succ_sub_one _)
  rw [e]
  exact Fin.snoc_last _ _

private theorem firstStep {U W : Set X} (h : isStrongIn M () U W) (hne : W ≠ U) :
    ∃ (G : Set X) (T : StepType M), isChainType T ∧ isStep () T G W ∧ isStrongIn M () U G := by
  obtain ⟨c⟩ := h
  have hp : 0 < c.length := by
    by_contra! hn
    have e : (0 : Fin (c.length + 1)) = Fin.last c.length := Fin.ext (by simp; omega)
    exact hne (c.first.symm.trans (e ▸ c.last))
  let i : Fin c.length := ⟨0, hp⟩
  refine ⟨c.domain i.succ, c.label i, c.chainType i, ?_, ?_⟩
  · have he : i.castSucc = 0 := Fin.ext rfl
    have hs := c.step i
    rw [he, c.first] at hs
    exact hs
  · let ds (j : Fin (c.length - 1 + 1)) : Fin (c.length + 1) :=
      ⟨j.val + 1, by have hj := j.isLt; omega⟩
    let ls (j : Fin (c.length - 1)) : Fin c.length :=
      ⟨j.val + 1, by have hj := j.isLt; omega⟩
    refine ⟨⟨c.ambient, c.length - 1, fun j => c.domain (ds j), rfl, ?_,
      fun j => c.subalgebra (ds j), fun j => c.label (ls j),
      fun j => c.chainType (ls j), fun j => c.step (ls j)⟩⟩
    have e : ds (Fin.last (c.length - 1)) = Fin.last c.length := Fin.ext (by simp [ds]; omega)
    exact (congrArg c.domain e).trans c.last

private theorem strong_singleton {F : Set X} (hF : isStrong M () F) :
    ∃ q ∈ F, isStrong M () ({q} : Set X) := by
  classical
  let P : Set (Set X) := {G | G ⊆ F ∧ isStrong M () G}
  obtain ⟨G, hG⟩ := (Set.toFinite P).exists_minimal ⟨F, Set.Subset.rfl, hF⟩
  have hGc : G ⊆ F ∧ isStrong M () G := hG.1
  have hne : G.Nonempty := hGc.2.some.last ▸ (hGc.2.some.subalgebra _).2
  obtain ⟨a, ha⟩ := hne
  by_cases e : G = {a}
  · exact ⟨a, hGc.1 ha, e ▸ hGc.2⟩
  · have hnt : Nontrivial G := by
      have hex : ∃ b ∈ G, b ≠ a := by
        by_contra! h
        exact e (Set.Subset.antisymm h (Set.singleton_subset_iff.mpr ha))
      obtain ⟨b, hb, hba⟩ := hex
      exact ⟨⟨⟨b, hb⟩, ⟨a, ha⟩, fun he => hba (congrArg Subtype.val he)⟩⟩
    obtain ⟨C, hC⟩ := Strong.exists_properStrongStep hGc.2 hnt
    have hstep : ∃ T : StepType M, isChainType T ∧ isStep () T C G := by
      rcases hC with hb | hc | ⟨σ, hp | hl⟩
      · exact ⟨.BA, trivial, hb⟩
      · exact ⟨.C, trivial, hc⟩
      · exact ⟨.D σ, trivial, chainLabel_step (T := .PC σ) hp⟩
      · exact ⟨.D σ, trivial, chainLabel_step (T := .L σ) hl⟩
    obtain ⟨T, ht, hs⟩ := hstep
    have hlt := (Strong.IsStep.properSubalgebra hs).2
    exact ((not_le_of_gt hlt) (hG.2 ⟨hlt.le.trans hGc.1,
      ⟨appendStep hGc.2.some T ht hs⟩⟩ hlt.le)).elim
    
private theorem strong_top {B : Set X} (h : isStrong M () B) :
    isStrong M () Set.univ := by
  have hs : nonemptySubalgebra M Set.univ := h.some.first ▸ h.some.subalgebra 0
  exact Strong.IsStrongIn.refl h.some.ambient hs

private theorem strong_nonempty {B : Set X} (h : isStrong M () B) : B.Nonempty :=
  h.some.last ▸ (h.some.subalgebra _).2

end Chains

private theorem minimalJoinedCaps [Finite V] [∀ j, Finite (D j)]
    {C U : ∀ j, Set (D j)} (hU : ∀ j, isStrong (A j) () (U j))
    (hθ : Meets (theta I k x ω) (thetaCaps x.val C Set.univ))
    (hs : I.SubdirectSolutionsSpec) :
    ∃ W : ∀ j, Set (D j),
      (∀ j, isStrong (A j) () (W j)) ∧
      (∀ j, isStrongIn (A j) () (U j) (W j)) ∧
      Meets (joined I k x ω) (joinedCaps x.val C W) ∧
      (∀ L : ∀ j, Set (D j),
        (∀ j, isStrong (A j) () (L j)) →
        (∀ j, isStrongIn (A j) () (U j) (L j)) → L ≤ W →
        Meets (joined I k x ω) (joinedCaps x.val C L) → L = W) := by
  classical
  let P : Set (∀ j, Set (D j)) := {W |
    (∀ j, isStrong (A j) () (W j)) ∧ (∀ j, isStrongIn (A j) () (U j) (W j)) ∧
    Meets (joined I k x ω) (joinedCaps x.val C W)}
  have hne : P.Nonempty := by
    obtain ⟨a, ha, hca⟩ := hθ
    obtain ⟨b, hb, hbx⟩ := hs x.val (a none)
    refine ⟨fun _ => Set.univ, ?_, hU, pairAssignments x.val a b, ⟨ha, hb, ?_⟩, ?_⟩
    · intro j
      exact strong_top (hU j)
    · change ω (b x.val) (a none)
      rw [← hbx]
    · rintro (j | j)
      · exact hca j
      · exact Set.mem_univ _
  obtain ⟨W, hW⟩ := (Set.toFinite P).exists_minimal hne
  have hWP : W ∈ P := hW.1
  refine ⟨W, hWP.1, hWP.2.1, hWP.2.2, ?_⟩
  intro L hLs hUL hle hL
  exact le_antisymm hle (hW.2 ⟨hLs, hUL, hL⟩ hle)


private def withFresh (x : V) (a : ∀ j : Option V, D (duplicateParent x j))
    (b : D x) : ∀ j : Option V, D (duplicateParent x j)
  | none => b
  | some j => a (some j)

private theorem theta_withFresh (hirr : Bridges.Spec.IsIrreducible ω)
    (hrect : (I.table k).RectangularAtSpec x)
    (hω : CrucialInstanceSpec.isRowCongruence (I.table k) A x ω)
    {a : ∀ j : Option V, D (duplicateParent x.val j)} (ha : a ∈ theta I k x ω)
    {b : D x.val} (hb : ω (a none) b) : withFresh x.val a b ∈ theta I k x ω := by
  classical
  refine ⟨ha.1, ?_, (Strong.leastExtension_isLeast hirr).1.2.1 (ω.refl _) hb ha.2.2⟩
  have hr := ha.2.1
  change (fun i : (I.table k).scope => Function.update (fun j => a (some j)) x.val (a none)
    i.val) ∈ (I.table k).rows at hr
  rw [restrict_update] at hr
  have hb' : ω (Function.update (fun i : (I.table k).scope => a (some i.val)) x (a none) x) b := by
    simpa only [Function.update_self] using hb
  have hr' := update_row hrect hω hr hb'
  rw [Function.update_idem] at hr'
  change (fun i : (I.table k).scope => Function.update (fun j => a (some j)) x.val b
    i.val) ∈ (I.table k).rows
  rwa [restrict_update]

private theorem theta_restore (hirr : Bridges.Spec.IsIrreducible ω)
    (hrect : (I.table k).RectangularAtSpec x)
    (hω : CrucialInstanceSpec.isRowCongruence (I.table k) A x ω)
    {a : ∀ j : Option V, D (duplicateParent x.val j)} (ha : a ∈ theta I k x ω)
    (h : ω (a (some x.val)) (a none)) : (fun j => a (some j)) ∈ I.solutionsSpec := by
  classical
  have hr := (theta_withFresh hirr hrect hω ha (ω.symm h)).2.1
  change (I.table k).holdsSpec (Function.update (fun j => a (some j)) x.val
    (a (some x.val))) at hr
  rw [Function.update_eq_self] at hr
  intro l
  by_cases e : l = k
  · subst l
    exact hr
  · exact ha.1 l e

private theorem strongJoinedValues [Finite V] [∀ j, Finite (D j)]
    (hc : I.CompatibleSpec A) (hs : I.SubdirectSolutionsSpec)
    (hirr : Bridges.Spec.IsIrreducible ω) (hrect : (I.table k).RectangularAtSpec x)
    (hω : CrucialInstanceSpec.isRowCongruence (I.table k) A x ω)
    {C W : ∀ j, Set (D j)} (hC : ∀ j, isStrong (A j) () (C j))
    (hW : ∀ j, isStrong (A j) () (W j))
    (hm : Meets (joined I k x ω) (joinedCaps x.val C W)) :
    (joinedValues I k x ω C W).Nonempty ∧
    isStrong (A x.val) () (joinedValues I k x ω C W) ∧
    isSaturated ω (joinedValues I k x ω C W) ∧
    ∃ q : Quotient ω.toSetoid, ω.quotientMap ⁻¹' {q} ⊆ joinedValues I k x ω C W ∧
      isStrong (A x.val) () (ω.quotientMap ⁻¹' {q}) := by
  let J := joined I k x ω
  let caps := joinedCaps x.val C W
  let F := joinedValues I k x ω C W
  let (j : Option V ⊕ V) : Finite (D (joinedParent x.val j)) :=
    inferInstanceAs (Finite (D (joinedParent x.val j)))
  have hJ := joined_compatible hc hirr
  have hsub := joined_subdirect hirr hs
  obtain ⟨a, ha, hca⟩ := hm
  have hFne : F.Nonempty := ⟨a (.inl none), a, ha, hca, rfl⟩
  have hCaps : ∀ j, isStrong (A (joinedParent x.val j)) () (caps j) := by
    rintro (j | j)
    · cases j with
      | none =>
        exact strong_top (hC x.val)
      | some j => exact hC j
    · exact hW j
  have hsurj : ∀ j, Function.Surjective (Strong.relationProjection hJ j) := by
    intro j b
    obtain ⟨r, hr, e⟩ := hsub j b
    exact ⟨⟨r, hr⟩, e⟩
  have hR : isStrong hJ.algebra () (Strong.SurjectivePreimagesSpec.relationRestriction
      (R := J) caps) :=
    Strong.isStrong_relationRestriction hJ caps (hC x.val).some.ambient.2.1.1
      hsurj hCaps ⟨⟨a, ha⟩, hca⟩
  let f := Strong.relationProjection hJ (.inl none)
  have hf : Function.Surjective f := hsurj (.inl none)
  have him : f '' Strong.SurjectivePreimagesSpec.relationRestriction (R := J) caps = F := by
    ext b
    exact ⟨fun ⟨r, hr, e⟩ => ⟨r.val, r.property, hr, e⟩,
      fun ⟨r, hr, hrc, e⟩ => ⟨⟨r, hr⟩, hrc, e⟩⟩
  have htop : f '' Set.univ = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ.mpr hf]
  have hF : isStrong (A x.val) () F := by
    have h := Strong.strong_chain_image f hf
      (B := Set.univ)
      (strong_top hR) hR
    change isStrongIn (A (joinedParent x.val (.inl none))) () F Set.univ
    simpa only [him, htop] using h
  have hsat : isSaturated ω F := by
    apply Set.Subset.antisymm _ (Set.subset_preimage_image _ _)
    intro b hb
    obtain ⟨c, hcF, hcb⟩ := (Strong.mem_saturation_iff ω F b).mp hb
    obtain ⟨r, hr, hcaps, he⟩ := hcF
    have hr' : ω (r (.inl none)) b := he.symm ▸ hcb
    refine ⟨pairAssignments x.val (withFresh x.val (fun j => r (.inl j)) b)
        (fun j => r (.inr j)), ⟨theta_withFresh hirr hrect hω hr.1 hr', hr.2.1,
        ω.trans hr.2.2 hr'⟩, ?_, rfl⟩
    rintro (j | j)
    · cases j with
      | none => exact Set.mem_univ _
      | some j => exact hcaps (.inl (some j))
    · exact hcaps (.inr j)
  refine ⟨hFne, hF, hsat, ?_⟩
  have hqtop : ω.quotientMap '' Set.univ = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ.mpr ω.quotientMap_surjective]
  have himq : isStrong ω.quotientAlgebra () (ω.quotientMap '' F) := by
    have h := Strong.strong_chain_image ω.quotientMap ω.quotientMap_surjective
      (B := Set.univ)
      (strong_top hF) hF
    change isStrongIn ω.quotientAlgebra () (ω.quotientMap '' F) Set.univ
    simpa only [hqtop] using h
  obtain ⟨q, hq, hsingleton⟩ := strong_singleton himq
  refine ⟨q, ?_, Strong.IsStrong.preimage ω.quotientMap ω.quotientMap_surjective
    hF.some.ambient hsingleton⟩
  have he : ω.quotientMap ⁻¹' (ω.quotientMap '' F) = F := hsat
  change ω.quotientMap ⁻¹' {q} ⊆ F
  exact he ▸ Set.preimage_mono (Set.singleton_subset_iff.mpr hq)

private theorem separatedWitnesses (hirr : Bridges.Spec.IsIrreducible ω)
    (hrect : (I.table k).RectangularAtSpec x)
    (hω : CrucialInstanceSpec.isRowCongruence (I.table k) A x ω)
    {C W L : ∀ j, Set (D j)} (hCL : C ≤ L)
    (hfail : ¬ Meets (joined I k x ω) (joinedCaps x.val C L))
    (q : Quotient ω.toSetoid)
    (hE : ω.quotientMap ⁻¹' {q} ⊆ joinedValues I k x ω C W)
    (hEn : (ω.quotientMap ⁻¹' {q}).Nonempty) :
    let E := ω.quotientMap ⁻¹' {q}
    (∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ W j) ∧ a (some x.val) ∈ E ∧ a none ∈ E) ∧
    Meets (theta I k x ω) (thetaCaps x.val L E) ∧
    ¬ (∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ L j) ∧ a (some x.val) ∈ E ∧ a none ∈ E) := by
  intro E
  have hmem : ∀ {a b : D x.val}, a ∈ E → ω a b → b ∈ E := by
    intro a b ha hab
    change ω.quotientMap a = q at ha
    change ω.quotientMap b = q
    exact ((ω.quotientMap_eq_iff _ _).mpr hab).symm.trans ha
  have hrel : ∀ {a b : D x.val}, a ∈ E → b ∈ E → ω a b := by
    intro a b ha hb
    change ω.quotientMap a = q at ha
    change ω.quotientMap b = q at hb
    exact (ω.quotientMap_eq_iff _ _).mp (ha.trans hb.symm)
  obtain ⟨b, hb⟩ := hEn
  obtain ⟨r, hr, hrc, he⟩ := hE hb
  have hu : r (.inl none) ∈ E := he.symm ▸ hb
  have hx : r (.inr x.val) ∈ E := hmem hu (ω.symm hr.2.2)
  refine ⟨⟨liftTheta x.val (fun j => r (.inr j)), liftTheta_mem hirr hr.2.1,
    fun j => hrc (.inr j), hx, hx⟩, ⟨fun j => r (.inl j), hr.1, ?_⟩, ?_⟩
  · intro j
    cases j with
    | none => exact hu
    | some j => exact hCL j (hrc (.inl (some j)))
  · rintro ⟨a, ha, hLa, hax, hau⟩
    apply hfail
    refine ⟨pairAssignments x.val (fun j => r (.inl j)) (fun j => a (some j)),
      ⟨hr.1, theta_restore hirr hrect hω ha (hrel hax hau), hrel hax hu⟩, ?_⟩
    rintro (j | j)
    · exact hrc (.inl j)
    · exact hLa j


private def pairBridge {J : Type v} {X : J → Type u}
    {M : ∀ j, Algebra (signature n) (X j)} (R : Set (∀ j, X j))
    {i j : J} (T : StepType (M i)) (L : StepType (M j)) : Prop :=
  ∀ ξ ν, dividingCongruence T = some ξ → dividingCongruence L = some ν →
    ∃ Q, Bridges.Spec.IsBridge ξ ν Q ∧
      binaryProjection R i j ⊆ Bridges.Spec.diagonal Q

section TwoCaps

variable {J : Type v} [Finite J] {X : J → Type u} [∀ j, Finite (X j)]
variable {M : ∀ j, Algebra (signature n) (X j)}
variable {R : Set (∀ j, X j)} {P C : ∀ j, Set (X j)}

private theorem twoCapsObstruction
    {i j : J} (hij : i ≠ j) {T : StepType (M i)} {L : StepType (M j)}
    (ht : isChainType T) (hl : isChainType L)
    (hs : isStep () T (C i) (P i)) (ht' : isStep () L (C j) (P j))
    (hP : ∀ k, isStrong (M k) () (P k))
    (hother : ∀ k, k ≠ i → k ≠ j → C k = P k)
    (hR : IsSubuniverse (Algebra.pi M) R) (hsub : Subdirect R)
    (hfail : ¬ Meets R C)
    (hi : Restores R C i (P i)) (hj : Restores R C j (P j)) :
    ∃ T' L', Resolves T T' ∧ Resolves L L' ∧
      isStep () T' (C i) (P i) ∧ isStep () L' (C j) (P j) ∧
      stepKind T' = stepKind L' ∧ pairBridge R T' L' := by
  classical
  let chain (k : J) : Chain (M k) () (C k) Set.univ :=
    if h : k = i then h.symm ▸ appendStep (hP i).some T ht hs
    else if h' : k = j then h'.symm ▸ appendStep (hP j).some L hl ht'
    else (hother k h h').symm ▸ (hP k).some
  have hci : chain i = appendStep (hP i).some T ht hs := by simp [chain]
  have hcj : chain j = appendStep (hP j).some L hl ht' := by simp [chain, hij.symm]
  let p : Stages chain := fun k => Fin.last (chain k).length
  let fixed : Set J := {i, j}
  have hi0 : p i ≠ 0 := by
    intro h
    have e := Fin.val_eq_of_eq h
    change (chain i).length = 0 at e
    rw [hci] at e
    exact Nat.succ_ne_zero _ e
  have hj0 : p j ≠ 0 := by
    intro h
    have e := Fin.val_eq_of_eq h
    change (chain j).length = 0 at e
    rw [hcj] at e
    exact Nat.succ_ne_zero _ e
  have hinitial : initialStages chain fixed p = p := by
    funext k
    simp [initialStages, p]
  have hcp : caps chain p = C := funext fun k => (chain k).last
  let beforeLast (l : J) (c : Chain (M l) () (C l) Set.univ) : Set (X l) :=
    c.domain ⟨c.length - 1, Nat.lt_succ_of_le (Nat.sub_le ..)⟩
  have upper_i : upperCap chain p i = P i := by
    change beforeLast i (chain i) = P i
    rw [hci]
    exact upperCap_append_last (hP i).some T ht hs
  have upper_j : upperCap chain p j = P j := by
    change beforeLast j (chain j) = P j
    rw [hcj]
    exact upperCap_append_last (hP j).some L hl ht'
  have hfix : ∀ k ∈ fixed, p k ≠ 0 := by
    intro k hk
    rcases (show k = i ∨ k = j from by simpa [fixed] using hk) with rfl | rfl
    · exact hi0
    · exact hj0
  have hir : ∀ k ∈ fixed, Restores R (caps chain (initialStages chain fixed p)) k
      (upperCap chain p k) := by
    rw [hinitial, hcp]
    intro k hk
    rcases (show k = i ∨ k = j from by simpa [fixed] using hk) with rfl | rfl
    · rwa [upper_i]
    · rwa [upper_j]
  have hmiss : ¬ Meets R (caps chain (initialStages chain fixed p)) := by
    rwa [hinitial, hcp]
  obtain ⟨stage, hfixed, hstage, _, hrestores⟩ :=
    FailingStrongCaps.maximalFailingStages R chain fixed p hfix hmiss hir
  have hiStage : stage i = p i := hfixed i (by simp [fixed])
  have hjStage : stage j = p j := hfixed j (by simp [fixed])
  let ia : Active chain stage := ⟨i, hiStage.symm ▸ hi0⟩
  let ja : Active chain stage := ⟨j, hjStage.symm ▸ hj0⟩
  let labelAtEnd (l : J) (c : Chain (M l) () (C l) Set.univ) (t : StepType (M l)) : Prop :=
    ∀ h : 0 < c.length, c.label ⟨c.length - 1, by omega⟩ = t
  have label_at (l : Active chain stage) (h : stage l.val = p l.val)
      (t : StepType (M l.val)) (he : labelAtEnd l.val (chain l.val) t) :
      activeLabel chain stage l = t := by
    have hval : (stage l.val).val = (chain l.val).length := congrArg Fin.val h
    have hpos : 0 < (chain l.val).length := by
      apply Nat.pos_of_ne_zero
      intro hf
      exact l.property (Fin.ext (hval.trans hf))
    have eqIndex (a b : Fin (chain l.val).length)
        (ha : a.val = (stage l.val).val - 1) (hb : b.val = (chain l.val).length - 1) :
        a = b := Fin.ext (ha.trans ((congrArg (· - 1) hval).trans hb.symm))
    unfold activeLabel
    rw [← he hpos]
    exact congrArg (chain l.val).label (eqIndex _ _ rfl rfl)
  have hli : activeLabel chain stage ia = T := by
    apply label_at ia hiStage
    change labelAtEnd i (chain i) T
    rw [hci]
    exact label_append_last (hP i).some T ht hs
  have hlj : activeLabel chain stage ja = L := by
    apply label_at ja hjStage
    change labelAtEnd j (chain j) L
    rw [hcj]
    exact label_append_last (hP j).some L hl ht'
  have hci' : caps chain stage i = C i := by
    change (chain i).domain (stage i) = C i
    exact (congrArg (chain i).domain hiStage).trans (chain i).last
  have hcj' : caps chain stage j = C j := by
    change (chain j).domain (stage j) = C j
    exact (congrArg (chain j).domain hjStage).trans (chain j).last
  have upper_eq (l : J) (h : stage l = p l) :
      upperCap chain stage l = upperCap chain p l := by
    unfold upperCap
    exact congrArg (chain l).domain (Fin.ext (congrArg (fun a : Fin ((chain l).length + 1) =>
      a.val - 1) h))
  have hui : upperCap chain stage i = P i := (upper_eq i hiStage).trans upper_i
  have huj : upperCap chain stage j = P j := (upper_eq j hjStage).trans upper_j
  obtain ⟨_, _, _, _, t, hresolve, hstep, hor⟩ :=
    FailingStrongCaps.activeStrongObstruction R chain stage hR hsub hstage hrestores
  refine ⟨t ia, t ja, hli ▸ hresolve ia, hlj ▸ hresolve ja, ?_, ?_, ?_⟩
  · exact hci' ▸ hui ▸ (hstep ia).2
  · exact hcj' ▸ huj ▸ (hstep ja).2
  · rcases hor with hBA | ⟨σ, hsσ, hb⟩ | ⟨_, hC⟩ | ⟨_, σ, hsσ, hb⟩
    · rw [hBA ia, hBA ja]
      exact ⟨rfl, fun _ _ h => nomatch h⟩
    · obtain ⟨Q, hQ, hdiag⟩ := hb ia ja
      rw [hsσ ia, hsσ ja]
      refine ⟨rfl, ?_⟩
      intro ξ ν hξ hν
      cases hξ
      cases hν
      exact ⟨Q, hQ, hdiag⟩
    · rw [hC ia, hC ja]
      exact ⟨rfl, fun _ _ h => nomatch h⟩
    · obtain ⟨e, _, hQ, hdiag⟩ := hb ia ja
      rw [hsσ ia, hsσ ja]
      refine ⟨rfl, ?_⟩
      intro ξ ν hξ hν
      cases hξ
      cases hν
      exact ⟨_, hQ, hdiag⟩

end TwoCaps


private theorem matchResolved {X Y : Type u} [Finite X] [Finite Y]
    {M : Algebra (signature n) X} {N : Algebra (signature n) Y}
    {B C : Set X} {H G : Set Y}
    {T T' : StepType M} {L' : StepType N}
    (hsingle : ∀ t, T ≠ .multiple t)
    (hT : isStep () T C B) (hT' : isStep () T' C B)
    (hL' : isStep () L' G H) (hr : Resolves (chainLabel T) T')
    (hk : stepKind T' = stepKind L') :
    ∃ L, isStep () L G H ∧ stepKind T = stepKind L ∧
      dividingCongruence T = dividingCongruence T' ∧
      dividingCongruence L = dividingCongruence L' := by
  cases T with
  | BA | C | S =>
    cases hr
    exact ⟨L', hL', hk, rfl, rfl⟩
  | D ξ =>
    rcases (show T' = .L ξ ∨ T' = .PC ξ from hr) with rfl | rfl
    · cases L' <;> simp [stepKind] at hk
      exact ⟨_, chainLabel_step hL', rfl, rfl, rfl⟩
    · cases L' <;> simp [stepKind] at hk
      exact ⟨_, chainLabel_step hL', rfl, rfl, rfl⟩
  | L ξ =>
    rcases (show T' = .L ξ ∨ T' = .PC ξ from hr) with rfl | rfl
    · exact ⟨L', hL', hk, rfl, rfl⟩
    · exact (hT'.2.1.2 hT.2.1.2).elim
  | PC ξ =>
    rcases (show T' = .L ξ ∨ T' = .PC ξ from hr) with rfl | rfl
    · exact (hT.2.1.2 hT'.2.1.2).elim
    · exact ⟨L', hL', hk, rfl, rfl⟩
  | multiple t =>
    exact (hsingle t rfl).elim

@[simp] private theorem lower_self (U : ∀ j, Set (D j)) (z : V) (B : Set (D z)) :
    lower U z B z = B := by
  classical
  exact Function.update_self ..

private theorem lower_of_ne (U : ∀ j, Set (D j)) {z j : V} (B : Set (D z))
    (h : j ≠ z) : lower U z B j = U j := by
  classical
  exact Function.update_of_ne h ..

private theorem lower_le [∀ j, Finite (D j)] {U : ∀ j, Set (D j)}
    {z : V} {B : Set (D z)} {T : StepType (A z)} (h : isStep () T B (U z)) :
    lower U z B ≤ U := by
  intro j
  by_cases e : j = z
  · subst j
    rw [lower_self]
    exact (Strong.IsStep.properSubalgebra h).2.le
  · rw [lower_of_ne U B e]

private theorem strong_lower [∀ j, Finite (D j)] {U : ∀ j, Set (D j)}
    {z : V} {B : Set (D z)} {T : StepType (A z)}
    (hU : ∀ j, isStrong (A j) () (U j))
    (ht : ∀ t, T ≠ .multiple t) (h : isStep () T B (U z)) :
    ∀ j, isStrong (A j) () (lower U z B j) := by
  intro j
  by_cases e : j = z
  · subst j
    rw [lower_self]
    exact ⟨appendStep (hU z).some (chainLabel T) (chainLabel_type ht) (chainLabel_step h)⟩
  · rw [lower_of_ne U B e]
    exact hU j

private theorem selfPinBridge [∀ j, Finite (D j)]
    {z : V} {B U : Set (D z)} {T : StepType (A z)} (h : isStep () T B U) :
    HasPinBridge I T T := by
  intro ξ ν hξ hν
  have e : ξ = ν := Option.some.inj (hξ.symm.trans hν)
  subst ν
  have hirr : Bridges.Spec.IsIrreducible ξ := by
    cases T <;> simp only [dividingCongruence, reduceCtorEq, Option.some.injEq] at hξ
    all_goals subst ξ; exact h.1.2.1
  obtain ⟨hQ, hdiag⟩ :=
    Bridges.IsLeastExtension.reflexiveSelfBridge (Strong.leastExtension_isLeast hirr)
  refine ⟨_, hQ, ?_⟩
  rintro _ ⟨a, _, rfl⟩
  exact hdiag (show (a z, a z) ∈ Set.diagonal (D z) from rfl)

private theorem chooseLowering [Finite V] [∀ j, Finite (D j)]
    (hc : I.CompatibleSpec A) (hs : I.SubdirectSolutionsSpec) (hirr : Bridges.Spec.IsIrreducible ω)
    {U W : ∀ j, Set (D j)} {z : V} {B : Set (D z)} {T : StepType (A z)}
    (hU : ∀ j, isStrong (A j) () (U j)) (hUm : Meets I.solutionsSpec U)
    (hsingle : ∀ t, T ≠ .multiple t) (hT : isStep () T B (U z))
    (hfail : ¬ Meets I.solutionsSpec (lower U z B))
    (hW : ∀ j, isStrong (A j) () (W j))
    (hUW : ∀ j, isStrongIn (A j) () (U j) (W j))
    (hWm : Meets (joined I k x ω) (joinedCaps x.val (lower U z B) W))
    (hmin : ∀ L : ∀ j, Set (D j),
      (∀ j, isStrong (A j) () (L j)) →
      (∀ j, isStrongIn (A j) () (U j) (L j)) → L ≤ W →
      Meets (joined I k x ω) (joinedCaps x.val (lower U z B) L) → L = W) :
    ∃ (y : V) (G : Set (D y)) (L : StepType (A y)),
      isStep () L G (W y) ∧ (W ≠ U → W y ≠ U y ∧ isStrongIn (A y) () (U y) G) ∧
      (W = U → y = z ∧ HEq G B ∧ HEq L T) ∧
      (∀ j, isStrong (A j) () (lower W y G j)) ∧
      (∀ j, lower U z B j ⊆ lower W y G j) ∧
      ¬ Meets (joined I k x ω) (joinedCaps x.val (lower U z B) (lower W y G)) ∧
      stepKind T = stepKind L ∧ HasPinBridge I T L := by
  classical
  by_cases e : W = U
  · subst W
    refine ⟨z, B, T, hT, fun h => (h rfl).elim, fun _ => ⟨rfl, HEq.rfl, HEq.rfl⟩,
      strong_lower hU hsingle hT, fun _ => Set.Subset.rfl, ?_, rfl, selfPinBridge hT⟩
    rintro ⟨r, hr, hrc⟩
    exact hfail ⟨fun j => r (.inr j), hr.2.1, fun j => hrc (.inr j)⟩
  · have hchanged : ∃ y, W y ≠ U y := by
      by_contra! h
      exact e (funext h)
    obtain ⟨y, hy⟩ := hchanged
    obtain ⟨G, L, hLkind, hL, hUG⟩ := firstStep (hUW y) hy
    have hLowerNe : ∀ t, L ≠ .multiple t := by
      intro t e
      subst L
      exact hLkind
    have hLs := strong_lower hW hLowerNe hL
    have hUL : ∀ j, isStrongIn (A j) () (U j) (lower W y G j) := by
      intro j
      by_cases ej : j = y
      · subst j
        rwa [lower_self]
      · rw [lower_of_ne W G ej]
        exact hUW j
    have hmiss : ¬ Meets (joined I k x ω) (joinedCaps x.val (lower U z B) (lower W y G)) := by
      intro h
      have he := congrFun (hmin _ hLs hUL (lower_le hL) h) y
      rw [lower_self] at he
      exact (ne_of_lt (Strong.IsStep.properSubalgebra hL).2) he
    have hle : lower U z B ≤ lower W y G :=
      (lower_le hT).trans (fun j => Strong.IsStrongIn.subset (hUL j))
    let P := joinedCaps x.val U W
    let C := joinedCaps x.val (lower U z B) (lower W y G)
    let i : Option V ⊕ V := .inl (some z)
    let j : Option V ⊕ V := .inr y
    let (l : Option V ⊕ V) : Finite (D (joinedParent x.val l)) :=
      inferInstanceAs (Finite (D (joinedParent x.val l)))
    have hiStep : isStep () (chainLabel T) (C i) (P i) := by
      change isStep () (chainLabel T) (lower U z B z) (U z)
      rw [lower_self]
      exact chainLabel_step hT
    have hjStep : isStep () L (C j) (P j) := by
      change isStep () L (lower W y G y) (W y)
      rwa [lower_self]
    have hP : ∀ l, isStrong (A (joinedParent x.val l)) () (P l) := by
      rintro (l | l)
      · cases l with
        | none => exact strong_top (hU x.val)
        | some l => exact hU l
      · exact hW l
    have hother : ∀ l, l ≠ i → l ≠ j → C l = P l := by
      rintro (l | l) hi hj
      · cases l with
        | none => rfl
        | some l =>
          exact lower_of_ne U B (fun he => hi (congrArg (fun l => (Sum.inl (some l) : Option V ⊕ V)) he))
      · exact lower_of_ne W G (fun he => hj (congrArg (fun l => (Sum.inr l : Option V ⊕ V)) he))
    have hi : Restores (joined I k x ω) C i (P i) := by
      obtain ⟨a, ha, hac⟩ := hUm
      refine ⟨pairAssignments x.val (liftTheta x.val a) a, liftJoined_mem hirr ha, hac z, ?_⟩
      rintro (l | l) hi
      · cases l with
        | none => exact Set.mem_univ _
        | some l =>
          change a l ∈ lower U z B l
          rw [lower_of_ne U B (fun he => hi (congrArg (fun l => (Sum.inl (some l) : Option V ⊕ V)) he))]
          exact hac l
      · exact Strong.IsStrongIn.subset (hUL l) (hac l)
    have hj : Restores (joined I k x ω) C j (P j) := by
      obtain ⟨a, ha, hac⟩ := hWm
      refine ⟨a, ha, hac j, ?_⟩
      rintro (l | l) hj
      · exact hac (.inl l)
      · change a (.inr l) ∈ lower W y G l
        rw [lower_of_ne W G (fun he => hj (congrArg (fun l => (Sum.inr l : Option V ⊕ V)) he))]
        exact hac (.inr l)
    obtain ⟨T', L', hr, _, hsT', hsL', hk, hb⟩ :=
      twoCapsObstruction (show i ≠ j from Sum.inl_ne_inr)
        (chainLabel_type hsingle) hLkind hiStep hjStep hP hother
        (joined_compatible hc hirr) (joined_subdirect hirr hs) hmiss hi hj
    have hsT'' : isStep () T' B (U z) := by
      change isStep () T' (lower U z B z) (U z) at hsT'
      simpa only [lower_self] using hsT'
    have hsL'' : isStep () L' G (W y) := by
      change isStep () L' (lower W y G y) (W y) at hsL'
      simpa only [lower_self] using hsL'
    obtain ⟨Lout, hsout, hkind, hξ, hν⟩ := matchResolved hsingle hT hsT'' hsL'' hr hk
    refine ⟨y, G, Lout, hsout, fun _ => ⟨hy, hUG⟩, fun he => (e he).elim,
      hLs, hle, hmiss, hkind, ?_⟩
    intro ξ ν hξ' hν'
    obtain ⟨Q, hQ, hdiag⟩ := hb ξ ν (hξ.symm.trans hξ') (hν.symm.trans hν')
    refine ⟨Q, hQ, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hdiag ⟨pairAssignments x.val (liftTheta x.val a) a, liftJoined_mem hirr ha, rfl⟩

theorem pinAndCrucialTableWitness :
    PinAndCrucialTableWitnessSpec.pinAndCrucialTableWitness := by
  intro V _ D _ _ n I A k U z B T hc hs hU hUm hsingle hT Vcap hcr _ hrect hirr x ω hω
  have hωirr : Bridges.Spec.IsIrreducible ω := by
    obtain ⟨σ, hσ, hσirr⟩ := hirr x
    have e : σ = ω := by
      apply Congruence.ext
      intro a b
      exact (hσ a b).trans (hω a b).symm
    exact e ▸ hσirr
  have hθ := theta_meets hc hs hω hωirr hcr
  refine ⟨hθ, theta_subdirect hωirr hs, joined_subdirect hωirr hs, ?_⟩
  obtain ⟨W, hW, hUW, hWm, hmin⟩ := minimalJoinedCaps hU hθ hs
  have hfail : ¬ Meets I.solutionsSpec Vcap := fun h => hcr.1 ((I.cap_solvable_iff Vcap).mpr h)
  obtain ⟨y, G, L, hsL, hfirst, heq, hWminus, hle, hf, hk, hb⟩ :=
    chooseLowering hc hs hωirr hU hUm hsingle hT hfail hW hUW hWm hmin
  obtain ⟨hne, hF, hsat, q, hE, hEs⟩ :=
    strongJoinedValues hc hs hωirr (hrect x) hω (strong_lower hU hsingle hT) hW hWm
  obtain ⟨hfirstW, hminusW, hnoW⟩ :=
    separatedWitnesses hωirr (hrect x) hω hle hf q hE (strong_nonempty hEs)
  exact ⟨W, y, G, L, q, hW, hUW, hWm, hmin, hsL, hfirst, heq, hWminus, hle,
    hf, hk, hb, hne, hF, hsat, hE, hEs, hfirstW, hminusW, hnoW⟩

end TopicsUA.CSP.PinAndCrucialTableWitness
