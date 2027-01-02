import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D04_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ModalCompact
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ModalInvariant

namespace PC2D1.FND04.D04_08
open Modal ModalFO ModalCompact
universe u
variable {S : Set Atom}

private theorem translateAt (X : Type u) [Nonempty X] [(lang S).Structure X]
    (x : X) {A : Formula} (h : A.over S) :
    (st S () A).Realize (fun _ => x) ↔ (readModel S X).Sat x A :=
  truthStructure S X Unit () (fun _ => x) A h

private theorem combine (Δ : Finset ((lang S).Formula Unit))
    (h : ∀ φ ∈ Δ, ∃ A : Formula, A.over S ∧ st S () A = φ) :
    ∃ B : Formula, B.over S ∧
      ∀ (X : Type u) [Nonempty X] [_I : (lang S).Structure X] (x : X),
        (readModel S X).Sat x B ↔ ∀ φ ∈ Δ, φ.Realize (fun _ => x) := by
  classical
  induction Δ using Finset.induction_on with
  | empty =>
    exact ⟨.top, by simp [Formula.over, Formula.atoms], by simp [Model.Sat]⟩
  | @insert φ Δ _ ih =>
    obtain ⟨A,hA,rfl⟩ := h φ (Finset.mem_insert_self _ _)
    obtain ⟨B,hB,hb⟩ := ih fun ψ hψ => h ψ (Finset.mem_insert_of_mem hψ)
    refine ⟨.conj A B, ?_, ?_⟩
    · intro p hp
      rw [Formula.atoms, Finset.mem_union] at hp
      exact hp.elim (hA p) (hB p)
    intro X ne I x
    simp only [Model.Sat, Finset.forall_mem_insert, translateAt X x hA, hb X x]

private theorem extractModal (Γ : Set Formula) (over : ∀ A ∈ Γ, A.over S)
    (ψ : (lang S).Formula Unit)
    (ent : Entails.{0,0,u} (lang S) (st S () '' Γ) ψ) :
    ∃ B : Formula, B.over S ∧
      ∀ (X : Type u) [Nonempty X] [_I : (lang S).Structure X] (x : X),
        ((∀ A ∈ Γ, (readModel S X).Sat x A) → (readModel S X).Sat x B) ∧
        ((readModel S X).Sat x B → ψ.Realize (fun _ => x)) := by
  obtain ⟨Δ,sub,e⟩ := (finiteConjunction.{0,0,u} _ _ _).mp ent
  have h (φ) (hφ : φ ∈ Δ) : ∃ A : Formula, A.over S ∧ st S () A = φ := by
    obtain ⟨A,hA,rfl⟩ := sub hφ
    exact ⟨A,over A hA,rfl⟩
  obtain ⟨B,hB,hb⟩ := combine.{u} Δ h
  refine ⟨B,hB,?_⟩
  intro X ne I x
  constructor
  · intro all
    apply (hb X x).mpr
    intro φ hφ
    obtain ⟨A,hA,rfl⟩ := sub hφ
    exact (translateAt X x (over A hA)).mpr (all A hA)
  · intro sat
    apply e X x
    intro φ hφ
    rw [Set.mem_singleton_iff] at hφ
    subst φ
    exact FirstOrder.Language.Formula.realize_iInf.mpr fun f =>
      (hb X x).mp sat f.val f.property

private theorem transfer {α : (lang S).Formula Unit} (inv : Invariant.{u} S α)
    (X Y : Type u) [Nonempty X] [Nonempty Y]
    [(lang S).Structure X] [(lang S).Structure Y] (x : X) (y : Y)
    (agree : Model.Agree S (readModel S X) (readModel S Y) x y) :
    α.Realize (fun _ => x) ↔ α.Realize (fun _ => y) := by
  obtain ⟨U,I,nu,⟨f⟩,su⟩ := D04_07.extension S X
  obtain ⟨V,J,nv,⟨g⟩,sv⟩ := D04_07.extension S Y
  have bis := D04_07.matching S S S (Set.Subset.rfl) (Set.Subset.rfl) U V su sv
  refine (f.map_formula α (fun _ => x)).symm.trans
    ((inv U V _ bis (f x) (g y) ?_).trans (g.map_formula α (fun _ => y)))
  intro A hA
  exact (translateAt U (f x) hA).symm.trans
    ((f.map_formula (st S () A) (fun _ => x)).trans
    ((translateAt X x hA).trans ((agree A hA).trans
    ((translateAt Y y hA).symm.trans
    ((g.map_formula (st S () A) (fun _ => y)).symm.trans (translateAt V (g y) hA))))))

private theorem negOver {A : Formula} (h : A.over S) : A.neg.over S := by
  simpa only [Formula.over, Formula.atoms] using h

theorem characterization : Expected.characterization.{u} := by
  intro S α
  constructor
  · intro inv
    let C : Set Formula := {A | A.over S ∧
      ∀ (Y : Type u) [Nonempty Y] [_J : (lang S).Structure Y] (y : Y),
        α.Realize (fun _ => y) → (readModel S Y).Sat y A}
    have ent : Entails.{0,0,u} (lang S) (st S () '' C) α := by
      intro X ne I x hx
      by_contra fail
      -- The complete modal theory of a counterexample entails ¬α.
      let T : Set Formula := {A | A.over S ∧ (readModel S X).Sat x A}
      have refute : Entails.{0,0,u} (lang S) (st S () '' T) α.not := by
        intro Y ny J y hy
        have preserve (A : Formula) (hA : A.over S) (ha : (readModel S X).Sat x A) :
            (readModel S Y).Sat y A :=
          (translateAt Y y hA).mp (hy _ ⟨A,⟨hA,ha⟩,rfl⟩)
        have agree : Model.Agree S (readModel S X) (readModel S Y) x y := by
          intro A hA
          refine ⟨preserve A hA, ?_⟩
          intro ha
          by_contra hn
          have hneg := preserve A.neg (negOver hA) (by simpa only [Model.Sat] using hn)
          simp only [Model.Sat] at hneg
          exact hneg ha
        exact FirstOrder.Language.Formula.realize_not.mpr
          (fun ha => fail ((transfer inv X Y x y agree).mpr ha))
      -- Compactness gives a finite test whose negation belongs to C.
      obtain ⟨B,hB,hb⟩ := extractModal T (fun _ h => h.1) α.not refute
      have member : B.neg ∈ C := by
        refine ⟨negOver hB, ?_⟩
        intro Y ny J y ha
        simp only [Model.Sat]
        exact fun h => FirstOrder.Language.Formula.realize_not.mp ((hb Y y).2 h) ha
      have hn := (translateAt X x (negOver hB)).mp (hx _ ⟨B.neg,member,rfl⟩)
      simp only [Model.Sat] at hn
      exact hn ((hb X x).1 fun _ h => h.2)
    obtain ⟨A,hA,ha⟩ := extractModal C (fun _ h => h.1) α ent
    refine ⟨A,hA,?_⟩
    intro X ne I x
    rw [translateAt X x hA]
    exact ⟨fun h => (ha X x).1 fun _ hc => hc.2 X x h, (ha X x).2⟩
  · rintro ⟨A,hA,e⟩ X Y nx ny I J Z bis x y hxy
    exact (e X x).trans ((translateAt X x hA).trans
      ((bis.agree hxy A hA).trans ((translateAt Y y hA).symm.trans (e Y y).symm)))

end PC2D1.FND04.D04_08
