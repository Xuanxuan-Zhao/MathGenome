import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RelativeEnumeration
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DegreeOrder

namespace PC2D1.FND05.C03_02
open Oracle OracleBlocks RelativeEnumeration FND04 PairData Pair

theorem diagonalIndex : ∃ u, ∀ X x, phi u X x = phi x X x := by
  obtain ⟨u,hu⟩ := ((Generated.pr _ (pairT_pr.comp Primrec.id Primrec.id)).bind
    generatedInterpreter).uniform
  exact ⟨u, fun X x => by simp [hu]⟩

theorem jumpEnumerable (X : Set ℕ) : enumerable (jump X) X := by
  obtain ⟨u,hu⟩ := diagonalIndex
  apply (presentations _ _).1.mpr
  refine ⟨u, ?_⟩
  ext x
  change (phi u X x).Dom ↔ (phi x X x).Dom
  rw [hu]

/-- Ignore the eventual input, retaining the simulated input in the padding tag. -/
theorem freezeInput : ∃ f : ℕ → ℕ → ℕ, Primrec₂ f ∧
    (∀ e, Function.Injective (f e)) ∧ ∀ e x X z, phi (f e x) X z = phi e X x := by
  obtain ⟨k,hk,h⟩ := ((Generated.pr _ fstT_pr).bind generatedInterpreter).uniform.parameters
  obtain ⟨hp,_,hi,he⟩ := OraclePrograms.padding
  refine ⟨fun e x => C01_06.padding (k (pairT e x)) x,
    hp.comp (hk.comp (pairT_pr.comp .fst .snd)) .snd, ?_, ?_⟩
  · intro e x y eq
    have hxy : (k (pairT e x), x) = (k (pairT e y), y) := hi eq
    exact congrArg Prod.snd hxy
  · intro e x X z
    rw [he]
    simp [h]

theorem uniformCompleteness : Expected.uniformCompleteness := by
  obtain ⟨f,hf,hi,h⟩ := freezeInput
  obtain ⟨k,hk,hd⟩ := conversions.1
  refine ⟨fun i x => f (k i) x, hf.to_comp.comp (hk.comp .fst) .snd, ?_⟩
  intro i X A ha
  refine ⟨⟨hf.to_comp.comp (.const _) .id, ?_⟩, hi _⟩
  intro x
  rw [← hd i X A ha]
  change (phi (k i) X x).Dom ↔ (phi (f (k i) x) X (f (k i) x)).Dom
  rw [h]

theorem uniformMonotonicity : Expected.uniformMonotonicity := by
  obtain ⟨u,hu⟩ := diagonalIndex
  obtain ⟨f,hf,_,h⟩ := freezeInput
  obtain ⟨s,hs,he⟩ := OraclePrograms.substitution
  refine ⟨fun d x => f (s d u) x, (hf.comp (hs.comp .fst (.const u)) .snd).to_comp, ?_⟩
  intro d A B hd
  refine ⟨(hf.comp (.const _) .id).to_comp, ?_⟩
  intro x
  change (phi x A x).Dom ↔ (phi (f (s d u) x) B (f (s d u) x)).Dom
  rw [h, he d u B A hd, hu]

theorem belowJump (X : Set ℕ) : turingLE X (jump X) := by
  obtain ⟨f,hf,_,h⟩ := freezeInput
  obtain ⟨e,he⟩ := (presentations X X).1.mp
    (((decisions.2.2 X X).mp (turingLE.refl X)).1)
  obtain ⟨q,hq⟩ := basic.2
  obtain ⟨i,hi⟩ := basic.1 _ (hf.comp (.const e) Primrec.id)
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  refine ⟨c i q, fun x => ?_⟩
  have hx : f e x ∈ jump X ↔ x ∈ X := by
    refine Iff.trans ?_ (Set.ext_iff.mp he x)
    change (phi (f e x) X (f e x)).Dom ↔ (phi e X x).Dom
    rw [h]
  rw [hc,hi,Part.bind_some,hq]
  by_cases hy : x ∈ X
  · simp [characteristic, bit, hy, hx.mpr hy]
  · simp [characteristic, bit, hy, mt hx.mp hy]

theorem jumpNotBelow (X : Set ℕ) : ¬ turingLE (jump X) X := by
  intro h
  obtain ⟨e,he⟩ := (presentations _ _).1.mp (((decisions.2.2 _ _).mp h).2)
  have bad : e ∈ jump X ↔ e ∉ jump X := Set.ext_iff.mp he e
  have hn : e ∉ jump X := fun hmem => bad.mp hmem hmem
  exact hn (bad.mpr hn)

theorem jumpResults : Expected.jumpResults := by
  obtain ⟨f,_,hf⟩ := uniformCompleteness
  obtain ⟨g,_,hg⟩ := uniformMonotonicity
  constructor
  · intro X
    refine ⟨jumpEnumerable X, ?_, belowJump X, jumpNotBelow X⟩
    rintro A ⟨i,hi⟩
    exact ⟨f i,hf i X A hi⟩
  · rintro A B ⟨d,hd⟩
    exact ⟨g d,hg d A B hd⟩

theorem relativeEnumerationDegreesJump : Expected.relativeEnumerationDegreesJump :=
  ⟨conversions, presentations, decisions, diagonal, SetDegree.semilattice,
   uniformCompleteness, uniformMonotonicity, jumpResults⟩

end PC2D1.FND05.C03_02
