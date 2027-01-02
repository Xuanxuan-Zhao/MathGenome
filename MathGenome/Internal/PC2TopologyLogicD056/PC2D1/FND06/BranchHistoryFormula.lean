import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchHistoryFormula

open JointFoundations.FND02 FirstOrder.Language
namespace PC2D1.FND06.BranchTables.Internal
open Core BranchLimit
universe u

namespace FixedSyntax

variable {α : Type}

-- A single formula, chosen before the carrier or interpretation.
private def Fixed (α : Type) (P : ∀ U : Type u, (U → U → Prop) → (α → U) → Prop) :=
  ∃ p : Form α, ∀ (U : Type u) [Nonempty U] (E : U → U → Prop) (s : α → U),
    Core.satisfies E p s ↔ P U E s

variable {P Q : ∀ U : Type u, (U → U → Prop) → (α → U) → Prop}


private theorem bothF (h : Fixed α P) (k : Fixed α Q) :
    Fixed α (fun U E s => P U E s ∧ Q U E s) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  refine ⟨p ⊓ q, ?_⟩
  intro U _ E s
  let _ := Core.interpret E
  dsimp only
  rw [← hp U E s, ← hq U E s]
  exact Formula.realize_inf

private theorem eitherF (h : Fixed α P) (k : Fixed α Q) :
    Fixed α (fun U E s => P U E s ∨ Q U E s) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  refine ⟨p ⊔ q, ?_⟩
  intro U _ E s
  let _ := Core.interpret E
  dsimp only
  rw [← hp U E s, ← hq U E s]
  exact Formula.realize_sup

private theorem implF (h : Fixed α P) (k : Fixed α Q) :
    Fixed α (fun U E s => P U E s → Q U E s) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  refine ⟨p.imp q, ?_⟩
  intro U _ E s
  let _ := Core.interpret E
  dsimp only
  rw [← hp U E s, ← hq U E s]
  exact Formula.realize_imp

private theorem equivF (h : Fixed α P) (k : Fixed α Q) :
    Fixed α (fun U E s => P U E s ↔ Q U E s) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  refine ⟨p.iff q, ?_⟩
  intro U _ E s
  let _ := Core.interpret E
  dsimp only
  rw [← hp U E s, ← hq U E s]
  exact Formula.realize_iff

private theorem negF (h : Fixed α P) : Fixed α (fun U E s => ¬ P U E s) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.not, ?_⟩
  intro U _ E s
  let _ := Core.interpret E
  dsimp only
  rw [← hp U E s]
  exact Formula.realize_not

private theorem allF
    {R : ∀ U : Type u, (U → U → Prop) → (Option α → U) → Prop}
    (h : Fixed (Option α) R) :
    Fixed α (fun U E s => ∀ x, R U E (fun i => i.elim x s)) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨Core.univ p, ?_⟩
  intro U _ E s
  let _ := Core.interpret E
  exact (univClause s p).trans (forall_congr' fun x => hp U E _)

private theorem exF
    {R : ∀ U : Type u, (U → U → Prop) → (Option α → U) → Prop}
    (h : Fixed (Option α) R) :
    Fixed α (fun U E s => ∃ x, R U E (fun i => i.elim x s)) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨Core.exist p, ?_⟩
  intro U _ E s
  let _ := Core.interpret E
  exact (existClause s p).trans (exists_congr fun x => hp U E _)

private theorem memF (a b : α) :
    Fixed.{u} α (fun _ E s => E (s a) (s b)) :=
  ⟨Core.mem a b, fun _ _ _ _ => Iff.rfl⟩

private theorem eqF (a b : α) :
    Fixed.{u} α (fun _ _ s => Eq (s a) (s b)) :=
  ⟨Core.eq a b, fun _ _ _ _ => Iff.rfl⟩

private theorem pairF (a b c : α) :
    Fixed.{u} α (fun _ E s => kuratowski E (s a) (s b) (s c)) :=
  ⟨Core.pair a b c, fun _ _ E s => (graphFormulas E s a b c).1⟩

private theorem valF (a b c : α) :
    Fixed.{u} α (fun _ E s => graphValue E (s a) (s b) (s c)) :=
  ⟨Core.eval a b c, fun _ _ E s => (graphFormulas E s a b c).2.1⟩

private theorem onF (a b : α) :
    Fixed.{u} α (fun _ E s => graphOn E (s a) (s b)) :=
  ⟨Core.functionGraph a b, fun _ _ E s => (graphFormulas E s a b a).2.2.1⟩


-- The extra argument is the slot occupied by a candidate member.
private structure Family (α : Type) (A : ∀ U : Type u, (U → U → Prop) → (α → U) → Set U) : Prop where
  member : ∀ {β : Type} (r : α → β) (x : β), Fixed β (fun U E v => v x ∈ A U E (v ∘ r))

private theorem liftFamily {A : ∀ U : Type u, (U → U → Prop) → (α → U) → Set U}
    (h : Family α A) : Family (Option α) (fun U E v => A U E (v ∘ some)) :=
  ⟨fun r x => h.member (r ∘ some) x⟩

-- ↑ₙ shifts an existing slot past n newly bound variables.
local notation:max "↑₁" x:max => some x
local notation:max "↑₂" x:max => some (↑₁ x)
local notation:max "↑₃" x:max => some (↑₂ x)
local notation:max "↑₄" x:max => some (↑₃ x)
local notation:max "↑₅" x:max => some (↑₄ x)
local notation:max "↑₆" x:max => some (↑₅ x)
local notation:max "↑₇" x:max => some (↑₆ x)
local notation:max "↑₈" x:max => some (↑₇ x)
local notation:max "↑₉" x:max => some (↑₈ x)

private theorem voidF (z : α) :
    Fixed.{u} α (fun _ E v => Omega.voidSet E (v z)) := by
  exact allF (
          negF (memF none ↑₁z))

private theorem nextF (x y : α) :
    Fixed.{u} α (fun _ E v => Omega.nextSet E (v x) (v y)) := by
  exact allF (
          equivF (memF none ↑₁y)
            (eitherF (memF none ↑₁x)
              (eqF none ↑₁x)))

private theorem indF (a : α) :
    Fixed.{u} α (fun _ E v => Omega.inductiveSet E (v a)) := by
  exact bothF (exF (
            bothF (memF none ↑₁a)
              (voidF none)))
          (allF (
            implF (memF none ↑₁a)
              (exF (
                bothF (memF none ↑₂a)
                  (nextF ↑₁none none)))))

private theorem omegaF (o : α) :
    Fixed.{u} α (fun _ E v => Omega.leastInductive E (v o)) := by
  exact bothF (indF o)
          (allF (
            implF (indF none)
              (allF (
                implF (memF none ↑₂o)
                  (memF none ↑₁none)))))

private theorem transF (a : α) :
    Fixed.{u} α (fun _ E v => Core.transSet E (v a)) := by
  exact allF (
          implF (memF none ↑₁a)
            (allF (
              implF (memF none ↑₁none)
                (memF none ↑₂a))))

private theorem entryF (g i d x : α) :
    Fixed.{u} α (fun _ E v => Entry E (v g) (v i) (v d) (v x)) := by
  exact exF (
          bothF (pairF ↑₁i ↑₁d none)
            (valF ↑₁g none ↑₁x))

private theorem earlierF (e f a g b : α) :
    Fixed.{u} α (fun _ E v => Earlier E (v e) (v f) (v a) (v g) (v b)) := by
  exact exF (exF (
          bothF (pairF ↑₂a ↑₂b none)
            (bothF (valF ↑₂e ↑₁none none)
              (allF (
                equivF (memF none ↑₂none)
                  (exF (exF (exF (exF (
                    bothF (valF ↑₇f ↑₃none ↑₁none)
                      (bothF (valF ↑₇g ↑₂none none)
                        (bothF (memF ↑₁none none)
                          (pairF ↑₃none ↑₂none ↑₄none)))))))))))))

private theorem rawF {A : ∀ U : Type u, (U → U → Prop) → (α → U) → Set U}
    (h : Family α A) (k l p : α) :
    Fixed.{u} α (fun U E v => Raw E (A U E v) (v k) (v l) (v p)) := by
  exact exF (exF (
          bothF (pairF ↑₁none none ↑₂p)
            (bothF ((liftFamily (liftFamily h)).member id ↑₁none)
              (bothF (onF ↑₁none ↑₂k)
                (memF none ↑₂l)))))

private theorem ltF (e p q : α) :
    Fixed.{u} α (fun _ E v => RawLt E (v e) (v p) (v q)) := by
  exact exF (exF (exF (exF (
          bothF (pairF ↑₃none ↑₂none ↑₄p)
            (bothF (pairF ↑₁none none ↑₄q)
              (earlierF ↑₄e ↑₃none ↑₂none ↑₁none none))))))

private theorem sameF {A : ∀ U : Type u, (U → U → Prop) → (α → U) → Set U}
    (h : Family α A) (k l e p q : α) :
    Fixed.{u} α (fun U E v => Same E (A U E v) (v k) (v l) (v e) (v p) (v q)) := by
  exact allF (
          implF (rawF (liftFamily h) ↑₁k ↑₁l none)
            (equivF (ltF ↑₁e none ↑₁p)
              (ltF ↑₁e none ↑₁q)))

private theorem calcF {A : ∀ U : Type u, (U → U → Prop) → (α → U) → Set U}
    (h : Family α A) (k l e d g : α) :
    Fixed.{u} α (fun U E v => Calculation E (A U E v) (v k) (v l) (v e) (v d) (v g)) := by
  exact bothF (transF d)
          (bothF (onF g d)
            (allF (allF (
              implF (valF ↑₂g ↑₁none none)
                (bothF (rawF (liftFamily (liftFamily h)) ↑₂k ↑₂l none)
                  (allF (
                    implF (rawF (liftFamily (liftFamily (liftFamily h))) ↑₃k ↑₃l none)
                      (equivF (ltF ↑₃e none ↑₁none)
                        (exF (exF (
                          bothF (memF ↑₁none ↑₄none)
                            (bothF (valF ↑₅g ↑₁none none)
                              (sameF (liftFamily (liftFamily (liftFamily (liftFamily (liftFamily h))))) ↑₅k ↑₅l ↑₅e ↑₂none none)))))))))))))

private theorem evalNameF {A : ∀ U : Type u, (U → U → Prop) → (α → U) → Set U}
    (h : Family α A) (k l e p x : α) :
    Fixed.{u} α (fun U E v => Eval E (A U E v) (v k) (v l) (v e) (v p) (v x)) := by
  exact bothF (rawF h k l p)
          (exF (exF (exF (
            bothF (calcF (liftFamily (liftFamily (liftFamily h))) ↑₃k ↑₃l ↑₃e ↑₂none ↑₁none)
              (bothF (valF ↑₁none ↑₃x none)
                (sameF (liftFamily (liftFamily (liftFamily h))) ↑₃k ↑₃l ↑₃e ↑₃p none))))))

private theorem constantF {A : ∀ U : Type u, (U → U → Prop) → (α → U) → Set U}
    (h : Family α A) (k l e x y : α) :
    Fixed.{u} α (fun U E v => ConstantImage E (A U E v) (v k) (v l) (v e) (v x) (v y)) := by
  exact exF (exF (
          bothF (pairF ↑₁none ↑₂k none)
            (bothF (allF (
                implF (memF none ↑₃k)
                  (valF ↑₂none none ↑₃x)))
              (evalNameF (liftFamily (liftFamily h)) ↑₂k ↑₂l ↑₂e none ↑₂y))))

private theorem shieldF (T S : α) :
    Fixed.{u} α (fun _ E v => Shield E (v T) (v S)) := by
  exact allF (
          implF (allF (
              implF (memF none ↑₁none)
                (allF (
                  implF (memF none ↑₁none)
                    (allF (
                      implF (memF none ↑₁none)
                        (memF none ↑₄T)))))))
            (memF none ↑₁S))

private theorem windowF (t s : α) : Family.{u} α (fun _ E v => Window E (v t) (v s)) := by
  constructor
  intro β r f
  exact bothF (memF f (r s))
    (allF (allF (implF (valF ↑₂f ↑₁none none) (memF none ↑₂(r t)))))

-- C, L and A are the lists of cuts, supports and actions.
private theorem advanceF (C L A b g i j d y : α) :
    Fixed.{u} α (fun _ E v => Advance E (v C) (v L) (v A) (v b) (v g) (v i) (v j) (v d) (v y)) := by
  exact exF (exF (
          bothF (valF ↑₂b ↑₂j ↑₁none)
            (bothF (entryF ↑₂g ↑₂i ↑₂d none)
              (eitherF (bothF (negF (exF (
                      valF ↑₃A ↑₂none none)))
                  (eqF none ↑₂y))
                (exF (exF (exF (exF (exF (exF (exF (
                  bothF (valF ↑₉C ↑₈none ↑₆none)
                    (bothF (valF ↑₉L ↑₈none ↑₅none)
                      (bothF (valF ↑₉A ↑₈none ↑₄none)
                        (bothF (entryF ↑₉g ↑₉i ↑₃none ↑₁none)
                          (bothF (entryF ↑₉g ↑₉i ↑₂none none)
                            (bothF (transF ↑₃none)
                              (bothF (memF ↑₉d ↑₃none)
                                (bothF (shieldF ↑₃none ↑₂none)
                                  (bothF (memF ↑₆none ↑₁none)
                                    (constantF (windowF ↑₁none none) ↑₆none ↑₅none ↑₄none ↑₇none ↑₉y)))))))))))))))))))))

private theorem historyF (o C L A b g : α) :
    Fixed.{u} α (fun _ E v => History E (v o) (v C) (v L) (v A) (v b) (v g)) := by
  exact allF (allF (allF (
          implF (entryF ↑₃g ↑₂none ↑₁none none)
            (bothF (memF ↑₂none ↑₃o)
              (eitherF (bothF (voidF ↑₂none)
                  (eqF ↑₁none none))
                (exF (
                  bothF (memF none ↑₄o)
                    (bothF (nextF none ↑₃none)
                      (advanceF ↑₄C ↑₄L ↑₄A ↑₄b ↑₄g none ↑₃none ↑₂none ↑₁none)))))))))

private theorem hitF (o C L A b i d y : α) :
    Fixed.{u} α (fun _ E v => Hit E (v o) (v C) (v L) (v A) (v b) (v i) (v d) (v y)) := by
  exact exF (
          bothF (historyF ↑₁o ↑₁C ↑₁L ↑₁A ↑₁b none)
            (entryF none ↑₁i ↑₁d ↑₁y))

private theorem recoverF (o C L A b i x : α) :
    Fixed.{u} α (fun _ E v => v x ∈ Recovered E (v o) (v C) (v L) (v A) (v b) (v i)) := by
  exact exF (exF (
          bothF (hitF ↑₂o ↑₂C ↑₂L ↑₂A ↑₂b ↑₂i ↑₁none none)
            (memF ↑₂x none)))

private theorem recoveredFamily (o C L A b i : α) :
    Family.{u} α (fun _ E v => Recovered E (v o) (v C) (v L) (v A) (v b) (v i)) :=
  ⟨fun r x => recoverF (r o) (r C) (r L) (r A) (r b) (r i) x⟩

private theorem edgeF (o C L A b i j x y : α) :
    Fixed.{u} α (fun _ E v =>
      Edge E (Recovered E (v o) (v C) (v L) (v A)) (v C) (v L) (v A) (v b) (v i) (v j) (v x) (v y)) := by
  exact exF (
          bothF (valF ↑₁b ↑₁j none)
            (eitherF (bothF (negF (exF (
                    valF ↑₂A ↑₁none none)))
                (eqF ↑₁x ↑₁y))
              (exF (exF (exF (
                bothF (valF ↑₄C ↑₃none ↑₂none)
                  (bothF (valF ↑₄L ↑₃none ↑₁none)
                    (bothF (valF ↑₄A ↑₃none none)
                      (constantF (recoveredFamily ↑₄o ↑₄C ↑₄L ↑₄A ↑₄b ↑₄i) ↑₂none ↑₁none none ↑₄x ↑₄y)))))))))

private theorem alongF (o C L A b i j x y : α) :
    Fixed.{u} α (fun _ E v =>
      Along E (v o) (Recovered E (v o) (v C) (v L) (v A))
        (Edge E (Recovered E (v o) (v C) (v L) (v A)) (v C) (v L) (v A)) (v b) (v i) (v j) (v x) (v y)) := by
  exact bothF (recoverF o C L A b i x)
          (exF (
            bothF (onF none ↑₁o)
              (bothF (valF none ↑₁i ↑₁x)
                (bothF (valF none ↑₁j ↑₁y)
                  (allF (allF (allF (allF (
                    implF (valF ↑₄none ↑₃none ↑₁none)
                      (implF (valF ↑₄none ↑₂none none)
                        (implF (nextF ↑₃none ↑₂none)
                          (implF (eitherF (eqF ↑₅i ↑₃none)
                              (memF ↑₅i ↑₃none))
                            (edgeF ↑₅o ↑₅C ↑₅L ↑₅A ↑₅b ↑₃none ↑₂none ↑₁none none)))))))))))))


end FixedSyntax
open FixedSyntax

/-- The history test works in any membership structure. For transport we
bind omega internally and identify it with the clock by extensionality. -/
theorem historyFormulas : syntaxExpected.{u} := by
  constructor
  · obtain ⟨ψ, hψ⟩ := hitF.{u} (α := Fin 8) 0 1 2 3 4 5 6 7
    refine ⟨ψ, ?_⟩
    intro U _ E o k l e b i d y
    exact hψ U E ![o,k,l,e,b,i,d,y]
  · obtain ⟨φ, hφ⟩ := exF.{u} (α := Fin 8) (bothF (omegaF none)
      (alongF none (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7)))
    refine ⟨φ, ?_⟩
    intro U _ E H W k l e b i j x y
    refine (hφ U E ![k,l,e,b,i,j,x,y]).trans ?_
    constructor
    · rintro ⟨o, ho, h⟩
      change Omega.leastInductive E o at ho
      have he : o = W.o :=
        (extensionalitySemantics E).mp (H _ ((memZF _).mpr (.inl rfl))) o W.o
          fun t => ⟨ho.2 W.o W.omega.1 t, W.omega.2 o ho.1 t⟩
      subst o
      exact h
    · exact fun h => ⟨W.o, W.omega, h⟩

end PC2D1.FND06.BranchTables.Internal
