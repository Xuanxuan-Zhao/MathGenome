import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PerfectGame
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CategoryGame
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02

namespace PC2D1.FND06.C06_07
open FND05.SequenceTrees GameRules Set TopologicalSpace
universe u

theorem splitting : Expected.splitting.{u} := by
  intro X m c B b F G g d
  obtain ⟨p,S,h⟩ := d
  cases p with
  | I => exact Or.inr (PerfectGame.winI B b g h)
  | II => exact Or.inl (PerfectGame.winII B b g h).2.2

theorem category : Expected.category.{u} := by
  intro X m p B b F G g d
  have e : Prod.fst '' F = Spaces.dom F := by
    ext x
    constructor
    · rintro ⟨⟨x,z⟩,h,rfl⟩
      exact ⟨z,h⟩
    · rintro ⟨z,h⟩
      exact ⟨(x,z),h,rfl⟩
  rw [e]
  exact CategoryGame.bp b g d

section
variable {M : Type} [TopologicalSpace M] [DiscreteTopology M] (G : Game M)

private theorem closedBody : IsClosed (body G.tree) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨n,hn⟩ := not_forall.mp (show ¬ ∀ n, initial x n ∈ G.tree.val from hx)
  refine ⟨cylinder (initial x n), ?_, ?_, by simp [cylinder]⟩
  · intro y hy h
    have he : initial y n = initial x n := by simpa [cylinder] using hy
    exact hn (he ▸ h n)
  · rw [cylinder_initial]
    exact PiNat.isOpen_cylinder _ _ _

private theorem solveClosed (h : IsClosed G.payoff) : IsClosed G.payoff ∧ Determined G := by
  refine ⟨h, OpenGame.determined G (Or.inr ?_)⟩
  intro x _ hx
  obtain ⟨v,⟨y,n,rfl⟩,hv,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => M)).exists_subset_of_mem_open
      (show x ∈ G.payoffᶜ from hx) h.isOpen_compl
  refine ⟨initial y n, ?_, ?_⟩
  · rwa [cylinder_initial]
  · intro z _ hz
    rw [cylinder_initial] at hz
    exact sub hz
end

private theorem closedLive (G : Game ℕ) : IsClosed (PerfectGame.Live G) := by
  have e : PerfectGame.Live G =
      body G.tree ∩ ⋂ n : ℕ, {r : Baire | r (2*n) ≠ 0} := by
    ext r
    simp [PerfectGame.Live]
  rw [e]
  exact (closedBody G).inter (isClosed_iInter fun n =>
    (isClosed_discrete ({0}ᶜ : Set ℕ)).preimage (show Continuous (fun r : Baire => r (2*n)) from continuous_apply _))

private theorem closedRead {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {D P : Set Y} {F : Set Z} {f : D → Z} (d : IsClosed D) (h : IsClosed F)
    (c : Continuous f) (sub : P ⊆ D) (read : ∀ r : D, r.val ∈ P ↔ f r ∈ F) :
    IsClosed P := by
  have e : P = Subtype.val '' (f ⁻¹' F) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x,sub hx⟩,(read _).mp hx,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      exact (read r).mpr hr
  rw [e]
  exact d.isClosedMap_subtype_val _ (h.preimage c)

theorem closedGames : Expected.closedGames.{u} := by
  intro X m c B b F h
  have cat : ∀ {E : Set (X × Baire)}, IsClosed E →
      ∀ G, CategoryGame.Rules B E G → IsClosed G.payoff ∧ Determined G := by
    intro E he G g
    obtain ⟨f,cf,hf⟩ := CategoryGame.limit g
    exact solveClosed G (closedRead (closedBody G) he cf G.legal fun r => (hf r).2.2.2)
  refine ⟨?_, cat h, cat ?_⟩
  · intro G g
    obtain ⟨f,cf,hf⟩ := PerfectGame.reading B b g
    apply solveClosed G
    refine closedRead (closedLive G) h cf (fun r hr => ((g.2 r).mp hr).1) ?_
    intro r
    rw [g.2]
    constructor
    · rintro ⟨_,p,hp,hr⟩
      rwa [← (hf r p).mp hr]
    · intro hr
      exact ⟨r.property,f r,hr,(hf r _).mpr rfl⟩
  · have ho : IsOpen (CategoryGame.domainOpen (Spaces.dom F)) :=
      isOpen_sUnion fun _ hu => hu.1
    exact h.inter (ho.isClosed_compl.prod isClosed_univ)

theorem analytic : Expected.analytic.{u} := by
  intro X t p A ha
  obtain ⟨F,h,rfl⟩ := (C02_01.analytic_iff_closed A).mp ha
  cases isEmpty_or_nonempty X with
  | inl he =>
    rw [Set.eq_empty_of_isEmpty (Prod.fst '' F)]
    exact ⟨Or.inl countable_empty, isOpen_empty.baireMeasurableSet⟩
  | inr hn =>
    let := upgradeIsCompletelyMetrizable X
    obtain ⟨B,b⟩ := CategoryGame.existsBasis X
    obtain ⟨G,g⟩ := PerfectGame.exists_game B F
    obtain ⟨H,k⟩ := CategoryGame.existsGame b (CategoryGame.localized F)
    obtain ⟨d,_,e⟩ := closedGames b h
    exact ⟨splitting b g (d G g).2, category b k (e H k).2⟩

end PC2D1.FND06.C06_07
