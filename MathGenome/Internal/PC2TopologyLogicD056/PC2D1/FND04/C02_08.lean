import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PolyChurch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PolyCheck
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C02_07

namespace PC2D1.FND04.Poly.C02_08
open Relation
universe u
variable {O : Type u} {s t : Fragment} {d e : Delta} {g f : Gamma O}
  {a b : Tm O} {A B : Ty O}

theorem checking : Expected.checking.{u} :=
  ⟨@PolyCheck.checking, @PolyCheck.unique⟩

theorem develops (a : Tm O) : Many a (develop a) :=
  (Parallel.refl a).triangle.many

theorem roundsMany (k : Nat) (a : Tm O) : Many a (rounds k a) := by
  induction k generalizing a with
  | zero => exact .refl
  | succ k ih => exact (develops a).trans (ih _)

private theorem reachesFixed (acc : Acc (fun y x : Tm O => Step x y) a) :
    ∀ b, Many a b → Stops b := by
  induction acc with
  | intro a _ ih =>
    intro b ab
    rcases ab.cases_head with rfl | ⟨c, ac, cb⟩
    · rcases (develops a).cases_head with eq | ⟨c, ac, cd⟩
      · exact ⟨0, eq.symm⟩
      · obtain ⟨k, h⟩ := ih c ac _ cd
        exact ⟨k+1, h⟩
    · exact ih c ac _ cb

theorem termination (ha : HasType s d g a A) : Stops a :=
  reachesFixed (CandidateOps.snAcc (C02_07.strongNormalization ha)) a .refl

private theorem acyclic (acc : Acc (fun y x : Tm O => Step x y) a) :
    ∀ b, Step a b → ¬ Many b a := by
  induction acc with
  | intro a _ ih =>
    intro b ab ba
    rcases ba.cases_head with rfl | ⟨c, bc, ca⟩
    · exact ih _ ab _ ab .refl
    · exact ih _ ab c bc (ca.tail ab)

theorem normalResult [DecidableEq O] (ha : HasType s d g a A) (h : Stops a) :
    Many a (normalize a h) ∧ Normal (normalize a h) := by
  have r : Many a (normalize a h) := roundsMany _ _
  have fix : develop (normalize a h) = normalize a h :=
    Nat.find_spec (show ∃ k, develop (rounds k a) = rounds k a from h)
  refine ⟨r, fun c step => ?_⟩
  have back := step.parallel.triangle.many
  rw [fix] at back
  exact acyclic (CandidateOps.snAcc (C02_07.strongNormalization
    (C02_07.preservationMany ha r))) c step back

private theorem simpleType {n : Nat} {T : TypeTree O n} (h : T.Formed .simple d) :
    T.Simple := by
  induction T with
  | atom | var => trivial
  | arr _ _ i j => exact ⟨i h.1, j h.2⟩
  | all => cases h.1

theorem simpleTerm (h : HasType s d g a A) (hs : s = .simple) : a.Simple := by
  induction h with
  | lookup => trivial
  | lam _ _ hf _ ih =>
    subst s
    exact ⟨simpleType hf, TermTree.simpleRename ih _ _⟩
  | app _ _ i j => exact ⟨i, j⟩
  | tabs hp | tapp hp => cases hs.symm.trans hp

theorem normalization : Expected.normalization.{u} := by
  intro O inst s d g a A ha h
  obtain ⟨r, n⟩ := normalResult ha h
  refine ⟨r, C02_07.preservationMany ha r, n, ?_, ?_⟩
  · intro c rc nc
    exact Church.normalUnique (.trans _ a _ (.symm _ _
      (EqvGen.reflTransGen_le_eqvGen Step _ _ rc))
      (EqvGen.reflTransGen_le_eqvGen Step _ _ r)) nc n
  · intro hs
    have rs := (simpleMany r (simpleTerm ha hs)).2
    refine ⟨rs, fun c rc nc => Church.simple_normalUnique ?_ nc (fun z hz => n z hz.2.2)⟩
    exact .trans _ a _ (.symm _ _ (EqvGen.reflTransGen_le_eqvGen SimpleStep _ _ rc))
      (EqvGen.reflTransGen_le_eqvGen SimpleStep _ _ rs)

theorem decision : Expected.decision.{u} := by
  intro O inst s t d e g f a b A B ha hb h k
  obtain ⟨r, n⟩ := normalResult ha h
  obtain ⟨q, m⟩ := normalResult hb k
  have full : compareNF a b h k = true ↔ EqvGen Step a b := by
    rw [compareNF, decide_eq_true_iff]
    constructor
    · intro eq
      rw [eq] at r
      exact Church.churchRosser.mpr ⟨_, r, q⟩
    · intro eq
      have ar := EqvGen.reflTransGen_le_eqvGen Step _ _ r
      have bq := EqvGen.reflTransGen_le_eqvGen Step _ _ q
      exact Church.normalUnique (.trans _ a _ (.symm _ _ ar) (.trans _ b _ eq bq)) n m
  refine ⟨full, fun hs ht => ⟨?_, ?_⟩⟩
  · intro eq
    rw [compareNF, decide_eq_true_iff] at eq
    rw [eq] at r
    exact Church.simple_churchRosser.mpr ⟨_, (simpleMany r (simpleTerm ha hs)).2,
      (simpleMany q (simpleTerm hb ht)).2⟩
  · intro eq
    exact full.mpr (EqvGen.mono (fun _ _ x => x.2.2) _ _ eq)

def decideBeta [DecidableEq O] (ha : HasType s d g a A) (hb : HasType t e f b B) :
    Decidable (EqvGen Step a b) :=
  decidable_of_iff _ (decision ha hb (termination ha) (termination hb)).1

def decideSimpleBeta [DecidableEq O] (ha : HasType .simple d g a A)
    (hb : HasType .simple e f b B) : Decidable (EqvGen SimpleStep a b) :=
  decidable_of_iff _ ((decision ha hb (termination ha) (termination hb)).2 rfl rfl)

theorem typedJoin : Expected.typedJoin.{u} := by
  intro O s d g a b A ha hb eq
  obtain ⟨c, r, q⟩ := Church.churchRosser.mp eq
  exact ⟨c, r, q, C02_07.preservationMany ha r, fun hs =>
    ⟨(simpleMany r (simpleTerm ha hs)).2, (simpleMany q (simpleTerm hb hs)).2⟩⟩

theorem closedShape (ha : HasType s d g a A) (empty : g = []) (n : Normal a) :
    (∃ x T M B, a = Tm.abs x T M ∧ A = .arr T B) ∨
    (∃ X M B, a = Tm.typeAbs X M ∧ A = Ty.forallTy X B ∧
      HasType s (X::d) [] M B ∧ Normal M) := by
  induction ha with
  | lookup _ mem => simp [empty] at mem
  | lam => exact .inl ⟨_, _, _, _, rfl, rfl⟩
  | @tabs d g X M B _ _ _ body _ =>
    subst g
    exact .inr ⟨X, M, B, rfl, rfl, body, fun _ st => n _ (.tabs X st)⟩
  | @app d g M N T B _ _ ih _ =>
    rcases ih empty (fun _ st => n _ (.left N st)) with
      ⟨x, U, P, C, rfl, _⟩ | ⟨X, P, C, _, eq, _⟩
    · exact (n _ (.beta x U P N)).elim
    · cases eq
  | @tapp d g X M T B _ _ _ _ ih =>
    rcases ih empty (fun _ st => n _ (.tapp B st)) with
      ⟨x, U, P, C, _, eq⟩ | ⟨Y, P, C, rfl, _⟩
    · cases eq
    · exact (n _ (.typeBeta Y P B)).elim

theorem consistency : Expected.consistency.{u} := by
  classical
  intro O d a ha
  obtain ⟨r, n⟩ := normalResult ha (termination ha)
  rcases closedShape (C02_07.preservationMany ha r) rfl n with
    ⟨_, _, _, _, _, eq⟩ | ⟨X, M, B, _, eq, body, nm⟩
  · cases eq
  · rcases closedShape body rfl nm with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl, _⟩ <;> cases eq

end PC2D1.FND04.Poly.C02_08
