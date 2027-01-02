import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.NoComputableModel
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CertificateSearch

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.NoComputableModel
open EffectiveSyntax Enumeration Presentation CertificateSearch Computable
noncomputable section

def lang : Language.{0,0} where
  Functions n := PLift (n = 0)
  Relations n := { _i : ℕ // n = 1 }

def sig : Signature lang where
  fn := {
    num := fun _ => 0
    inj := by rintro n ⟨h⟩ ⟨k⟩ _; rfl
    test := fun c => bif c == 0 then 1 else 0
    comp := cond (Primrec.beq.to_comp.comp .id (.const 0)) (.const 1) (.const 0)
    exactArity := by
      intro c n
      change _ ↔ ∃ _ : PLift (n = 0), 0 = c
      cases c <;> cases n <;> simp }
  rel := {
    num := fun r => r.val
    inj := fun _ => Subtype.val_injective
    test := fun _ => 2
    comp := .const _
    exactArity := by
      intro c n
      constructor
      · intro h
        exact ⟨⟨c, by omega⟩, rfl⟩
      · rintro ⟨r,_⟩
        rw [r.property] }

def d : lang.Functions 0 := ⟨rfl⟩
def predSym (i : ℕ) : lang.Relations 1 := ⟨i,rfl⟩
def atom (i : ℕ) : lang.Sentence :=
  .rel (predSym i) (fun _ => .func d Fin.elim0)

def axioms : lang.Theory := atom '' A₀ ∪ (fun i => (atom i).not) '' A₁

@[instance_reducible] def point : lang.Structure Unit where
  funMap := fun _ _ => ()
  RelMap := fun r _ => r.val ∈ A₀

theorem sat : letI := point; Unit ⊨ axioms := by
  let := point
  constructor
  rintro s (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
  · exact hi
  · exact fun h => Set.disjoint_left.mp C02_06.diagonal.2.2 (show i ∈ A₀ from h) hi

private theorem ceImage {A : Set ℕ} (ha : CE A) {f : ℕ → ℕ} (hf : Computable f) :
    CE (f '' A) := by
  obtain ⟨e,rfl⟩ := ha
  obtain ⟨d,hd⟩ := C01_06.acceptable.1 _ hf.partrec
  obtain ⟨_,u,_,_,hu⟩ := C02_01.operations.1
  exact ⟨u d e,(hu d e f (fun x => congrFun hd x)).2⟩

private theorem ceUnion {A B : Set ℕ} (ha : CE A) (hb : CE B) : CE (A ∪ B) := by
  obtain ⟨f,hf,rfl⟩ := (C02_01.presentations A).2.2.1.mp ha
  obtain ⟨g,hg,rfl⟩ := (C02_01.presentations B).2.2.1.mp hb
  apply (C02_01.presentations _).2.2.1.mpr
  unfold OutputStream at hf hg
  refine ⟨fun n => bif n.unpair.1 == 0 then f n.unpair.2 else g n.unpair.2,
    cond (Primrec.beq.to_comp.comp (fst.comp unpair) (const 0))
      (hf.comp (snd.comp unpair)) (hg.comp (snd.comp unpair)), ?_⟩
  ext x
  constructor
  · rintro ⟨n,hn⟩
    simp only [Bool.cond_eq_ite] at hn
    split at hn
    · exact Or.inl ⟨_,hn⟩
    · exact Or.inr ⟨_,hn⟩
  · rintro (⟨n,hn⟩ | ⟨n,hn⟩)
    · exact ⟨Nat.pair 0 n, by simp [hn]⟩
    · exact ⟨Nat.pair 1 n, by simp [hn]⟩

theorem enumerable : CE (sent sig '' axioms) := by
  have hp : Computable (fun i => sent sig (atom i)) := by
    change Computable (fun i => node 6 i (pack [node 3 0 (pack [])]))
    exact node_pr.to_comp.comp ((const 6).pair (Computable.id.pair (const _)))
  have hn : Computable (fun i => sent sig (atom i).not) := by
    change Computable (fun i => node 7 (sent sig (atom i)) (node 4 0 0))
    exact node_pr.to_comp.comp ((const 7).pair (hp.pair (const _)))
  rw [axioms, Set.image_union, Set.image_image, Set.image_image]
  exact ceUnion (ceImage C02_06.diagonal.1 hp) (ceImage C02_06.diagonal.2.1 hn)

open C04_01 in
theorem impossible (B : Presentation.Model lang) (hc : isComputable sig B) :
    letI := B.interp; ¬ B.domain ⊨ axioms := by
  let := B.interp
  intro h
  obtain ⟨f,r,_,hr,ho⟩ :=
    (diagrams sig (fun _ : Unit => ∅) (fun _ => B) ((ordinary _).mpr hc.1)).mp
      ((ordinary _).mpr hc.2)
  have cr : Computable (r ()) := (ordinary _).mp hr
  let a : Fin 1 → B.domain := fun _ =>
    (Term.func d Fin.elim0 : lang.Term (Empty ⊕ Fin 0)).realize (Sum.elim default default)
  let l := args Subtype.val a
  have test (i : ℕ) : r () (i,l) = true ↔ B.domain ⊨ atom i :=
    (ho ()).2 (predSym i) a
  let C : Set ℕ := {i | B.domain ⊨ atom i}
  have sep : Separator A₀ A₁ C := by
    constructor
    · intro i hi
      exact h.realize_of_mem _ (Or.inl ⟨i,hi,rfl⟩)
    · apply Set.disjoint_left.mpr
      intro i hp hi
      have hn : B.domain ⊨ (atom i).not := h.realize_of_mem _ (Or.inr ⟨i,hi,rfl⟩)
      exact hn hp
  apply C02_06.inseparable C sep
  apply (EnumConversions.decisionBridgeProof C).mpr
  apply ComputablePred.of_eq (p := fun i => r () (i,l) = true) _ test
  exact (Primrec.eq.decide.to_comp.comp (cr.comp (Computable.id.pair (const l)))
    (const true)).computablePred

theorem exampleTheory : Spec.exampleTheory :=
  ⟨lang, sig, axioms, enumerable, CertificateSearch.search sig axioms enumerable,
    ⟨point, sat⟩, impossible⟩

end
end PC2D1.FND05.NoComputableModel
