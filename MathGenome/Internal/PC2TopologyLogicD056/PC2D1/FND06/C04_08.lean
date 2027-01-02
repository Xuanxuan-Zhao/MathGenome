import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TailEmbedding
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Automorphism
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.MarkerCuts
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_03

namespace PC2D1.FND06.C04_08
open C04_01 C04_03 PC2D1.FND05.SequenceTrees
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}

omit [StandardBorelSpace X] in
theorem hypersmooth_of_reducible (h : BorelReducible E E0) : IsHypersmooth E := by
  obtain ⟨f, mf, red⟩ := h
  let g (n : ℕ) (x : X) : Cantor := fun i => f x (n+i)
  have mg (n) : Measurable (g n) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (n+i)).comp mf
  let R (n) := Setoid.ker (g n)
  have eq (n) (x y : X) : (R n).r x y ↔ (tailEq n).r (f x) (f y) := by
    change g n x = g n y ↔ ∀ i ≥ n, f x i = f y i
    constructor
    · intro a i hi
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      exact congrFun a j
    · exact fun a => funext fun i => a (n+i) (Nat.le_add_right _ _)
  refine ⟨R, ?_, fun n => measurableSet_eq_fun ((mg n).comp measurable_fst)
    ((mg n).comp measurable_snd), fun n => ⟨Cantor, inferInstance, inferInstance,
      g n, mg n, fun _ _ => Iff.rfl⟩, ?_⟩
  · intro n m hnm
    apply Setoid.le_def.mpr
    intro x y a
    exact (eq m x y).mpr fun i hi => (eq n x y).mp a i (hnm.trans hi)
  · intro x y
    exact (red x y).trans (exists_congr fun n => (eq n x y).symm)

private theorem witnesses (h : Hyperfinite E) :
    GeneratedByOne E ∧ ∃ f : X → Cantor, BorelEmbedding E E0 f := by
  obtain ⟨F, mb, fin, inc, cover⟩ := h
  let G : ℕ → Setoid X := fun n => Nat.casesOn n (Setoid.ker (@id X)) F
  have zero (x y) : (G 0).r x y ↔ x = y := Iff.rfl
  have b (n) : MeasurableSet {p : X × X | (G n).r p.1 p.2} := by
    cases n with
    | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
    | succ n => exact mb n
  have c (n) (x) : Set.Finite {y | (G n).r x y} := by
    cases n with
    | zero => exact (Set.finite_singleton x).subset fun y hy => ((zero x y).mp hy).symm
    | succ n => exact fin n x
  have mono (n m) (hn : n ≤ m) (x y) (a : (G n).r x y) : (G m).r x y := by
    cases n with
    | zero =>
      rw [(zero x y).mp a]
    | succ n =>
      cases m with
      | zero => omega
      | succ m => exact inc n m (Nat.le_of_succ_le_succ hn) x y a
  have union (x y) : E.r x y ↔ ∃ n, (G n).r x y := by
    constructor
    · intro a
      obtain ⟨n,r⟩ := (cover x y).mp a
      exact ⟨n+1,r⟩
    · rintro ⟨_|n,r⟩
      · rw [(zero x y).mp r]
      · exact (cover x y).mpr ⟨n,r⟩
  obtain ⟨T,mt,mi,o⟩ := Automorphism.generator G zero mono b c
  exact ⟨⟨T,mt,mi,fun x y => (union x y).trans (o x y)⟩,
    TailEmbedding.embedding E G zero b c mono union⟩

theorem cuttingOrbits : Expected.cuttingOrbits.{u} := by
  intro X _ _ E hb hc
  have reduce : (∃ f : X → Cantor, BorelEmbedding E E0 f) → BorelReducible E E0 :=
    fun ⟨f,r,_⟩ => ⟨f,r⟩
  have forward (h : Hyperfinite E) := reduce (witnesses h).2
  have back (h : IsHypersmooth E) : Hyperfinite E := by
    obtain ⟨F,m,b,c,r⟩ := Hypersmooth.hyperfinite_of_hypersmooth E hb hc h
    exact ⟨F,b,c,fun _ _ hn _ _ => Setoid.le_def.mp (m hn),r⟩
  have ofRed (h : BorelReducible E E0) := back (hypersmooth_of_reducible h)
  refine ⟨⟨fun h => hypersmooth_of_reducible (forward h),back⟩,
    ⟨fun h => (witnesses h).1,?_⟩, ⟨forward,ofRed⟩,
    ⟨fun h => (witnesses h).2, fun h => ofRed (reduce h)⟩⟩
  rintro ⟨T,mt,mi,o⟩
  obtain ⟨F,m,b,c,r⟩ := MarkerCuts.hyperfinite_of_automorphism E hb hc T mt mi o
  exact ⟨F,b,c,fun _ _ hn _ _ => Setoid.le_def.mp (m hn),r⟩

end PC2D1.FND06.C04_08
