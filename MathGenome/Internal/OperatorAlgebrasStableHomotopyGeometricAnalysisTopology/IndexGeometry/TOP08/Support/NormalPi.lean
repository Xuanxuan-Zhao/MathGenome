import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalPi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiSource
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiHandle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiJoin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiAdd
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiKill
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations

noncomputable section
namespace IndexGeometry.TOP08.NormalPi
open NormalPiSpec P202.Cellular

theorem finiteCW : cwType := by
  intro T _ _ hc hf t
  have cells (k : ℕ) : Finite (Cell T k) :=
    Finite.of_injective (fun a : Cell T k => (⟨k,a⟩ : Σ n, Cell T n))
      (by intro a b h; simpa using h)
  obtain ⟨D,e,_⟩ := P202.Topology.finiteCWPresentation hc t
  have := (Set.finite_range D.relator).to_subtype
  exact Group.IsFinitelyPresented.equiv e

private theorem liftThrough {G H : Type} [Group G] [Group H]
    {α : Type} (f : G →* H) (hf : Function.Surjective f)
    (g : FreeGroup α →* H) : ∃ a : FreeGroup α →* G, f.comp a = g := by
  choose a ha using fun i => hf (g (FreeGroup.of i))
  exact ⟨FreeGroup.lift a, FreeGroup.ext_hom _ _ (by intro i; simp [ha])⟩

theorem kernel : kernelType := by
  intro G H _ _ hG hH f hf
  obtain ⟨n,g,hg,_⟩ := hG.out
  obtain ⟨m,h,hh,S,hS,hker⟩ := hH.out
  obtain ⟨a,ha⟩ := liftThrough f hf h
  obtain ⟨b,hb⟩ := liftThrough h hh (f.comp g)
  let d (i : Fin n) := g (FreeGroup.of i) / a (b (FreeGroup.of i))
  let T := a '' S ∪ Set.range d
  refine ⟨T, (hS.image _).union (Set.finite_range _), le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro y (⟨w, hw, rfl⟩ | ⟨i,rfl⟩)
    · change (f.comp a) w = 1
      rw [ha]
      exact (show w ∈ h.ker from hker ▸ Subgroup.subset_normalClosure hw)
    · change f (g _ / a _) = 1
      rw [map_div, div_eq_one]
      exact (DFunLike.congr_fun hb (FreeGroup.of i)).symm.trans
        (DFunLike.congr_fun ha (b (FreeGroup.of i))).symm
  · let N := Subgroup.normalClosure T
    let q := QuotientGroup.mk' N
    have eq : q.comp g = (q.comp a).comp b := by
      apply FreeGroup.ext_hom
      intro i
      have hd : d i ∈ N := Subgroup.subset_normalClosure (Set.mem_union_right _ ⟨i,rfl⟩)
      have e : q (d i) = 1 := (QuotientGroup.eq_one_iff _).mpr hd
      rw [show d i = _ / _ from rfl, map_div, div_eq_one] at e
      exact e
    have le : h.ker ≤ (q.comp a).ker := by
      rw [← hker]
      apply Subgroup.normalClosure_le_normal
      intro w hw
      exact (QuotientGroup.eq_one_iff (N := N) (a w)).mpr
        (Subgroup.subset_normalClosure (Set.mem_union_left _ ⟨w,hw,rfl⟩))
    intro y hy
    obtain ⟨w,rfl⟩ := hg y
    have hw : b w ∈ h.ker := by
      change (h.comp b) w = 1
      rw [hb]
      exact hy
    exact (QuotientGroup.eq_one_iff (N := N) (g w)).mp
      ((DFunLike.congr_fun eq w).trans (show (q.comp a) (b w) = 1 from le hw))

open PDSpec NormalSpec P202Specs.Topology
variable {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X} {x : X}

/-- The new free generator has the prescribed image at the fixed target basepoint. -/
theorem addLoop : addType := Support.NormalPiAdd.addLoop

/-- The two-handle quotients by precisely the normal closure of the chosen loop. -/
theorem killLoop : killType := Support.NormalPiKill.killLoop

theorem makeSurjective (add : addType) (hn : 5 ≤ n)
    (hp : Group.IsFinitelyPresented (Pi1 X x)) (B : Based z ξ x) :
    ∃ K, Runs 0 B K ∧ Function.Surjective (induced K) := by
  obtain ⟨m,g,hg,_⟩ := hp.out
  have aux (s : Set (Pi1 X x)) (hs : s.Finite) :
      ∃ K, Runs 0 B K ∧ s ⊆ (induced K).range := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨B,.refl,Set.empty_subset _⟩
    | @insert t s _ _ ih =>
      obtain ⟨L,hr,hL⟩ := ih
      obtain ⟨K,u,a,h,_,ha⟩ := add hn L t
      refine ⟨K,hr.tail ⟨u,h⟩,Set.insert_subset ⟨a,ha⟩ ?_⟩
      intro b hb
      obtain ⟨c,rfl⟩ := hL hb
      exact ⟨u c,DFunLike.congr_fun h.1 c⟩
  obtain ⟨K,hr,hK⟩ := aux _ (Set.finite_range (fun i : Fin m => g (FreeGroup.of i)))
  refine ⟨K,hr,?_⟩
  have le : g.range ≤ (induced K).range := by
    have e : g = FreeGroup.lift (fun i => g (FreeGroup.of i)) :=
      FreeGroup.ext_hom _ _ (by simp)
    rw [e]
    exact FreeGroup.range_lift_le hK
  exact fun b => le (show b ∈ g.range from hg b)

theorem killFinite (kill : killType) (hn : 5 ≤ n) (B : Based z ξ x)
    (hs : Function.Surjective (induced B)) (s : List (fundamental B))
    (he : Subgroup.normalClosure {a | a ∈ s} = (induced B).ker) :
    ∃ K, Runs 1 B K ∧ Function.Bijective (induced K) := by
  generalize hl : s.length = l
  induction l using Nat.strong_induction_on generalizing B with
  | h l ih =>
    cases s with
    | nil =>
      refine ⟨B,.refl,(MonoidHom.ker_eq_bot_iff _).mp ?_,hs⟩
      rw [← he]
      exact le_bot_iff.mp (Subgroup.normalClosure_le_normal (by simp))
    | cons a s =>
      have ha : induced B a = 1 := by
        change a ∈ (induced B).ker
        rw [← he]
        exact Subgroup.subset_normalClosure (by simp)
      obtain ⟨K,u,h,hu,hker⟩ := kill hn B a ha
      have hsur : Function.Surjective (induced K) := by
        intro b
        obtain ⟨c,rfl⟩ := hs b
        exact ⟨u c,DFunLike.congr_fun h.1 c⟩
      have eq : Subgroup.normalClosure {b | b ∈ s.map u} = (induced K).ker := by
        have f : {b | b ∈ s.map u} = u '' {b | b ∈ s} := by ext; simp
        rw [f, ← Subgroup.map_normalClosure _ _ hu]
        have g : {b | b ∈ a :: s} = {a} ∪ {b | b ∈ s} := by ext; simp
        rw [g, Subgroup.normalClosure_union, ← hker, ← h.1, ← MonoidHom.comap_ker] at he
        have e := congrArg (Subgroup.map u) he
        rwa [Subgroup.map_sup, Subgroup.map_ker_self, bot_sup_eq,
          Subgroup.map_comap_eq_self_of_surjective hu] at e
      obtain ⟨D,hD,hb⟩ := ih s.length (by rw [← hl]; simp) K hsur (s.map u) eq (by simp)
      exact ⟨D,.head ⟨u,h⟩ hD,hb⟩

theorem reductionOfMoves (add : addType) (kill : killType)
    (source : sourceType) (join : NormalPiJoinSpec.joinType) : reductionType := by
  classical
  intro X _ _ A n z hn hA R x
  obtain ⟨B,hB⟩ := join A hn hA R x
  have hp := finiteCW X hA.1 x
  obtain ⟨C',hr,hs⟩ := makeSurjective add hn hp B
  have hc := source C'
  have hk := kernel (induced C') hs
  obtain ⟨s,hf,he⟩ := hk
  have eq : {a | a ∈ hf.toFinset.toList} = s := by ext; simp
  obtain ⟨D,hD,hb⟩ := killFinite kill hn C' hs hf.toFinset.toList (by rw [eq,he])
  exact ⟨B,C',D,hB,hr,hs,hc,⟨s,hf,he⟩,hD,hb⟩

/-- Join components, make the induced map surjective, then kill its kernel.
Each step preserves the degree and the product on the old boundary. -/
theorem reduction : reductionType :=
  reductionOfMoves addLoop killLoop source NormalPiJoin.joinComponents

open NormalMapSpec in
/-- Concatenate all three stages in the fixed-bundle bordism relation.
The collars match at the shared representative of each intermediate level. -/
theorem stationaryBordism {L : Level z ξ} {B C' D : Based z ξ x}
    (joined : Relation.ReflTransGen (fun U V => Nonempty (Move 0 U V)) L B.L)
    (added : Runs 0 B C') (killed : Runs 1 C' D) :
    Nonempty (Gluing (stationaryModels n ξ).piece L.R D.L.R) := by
  have unbased {p : ℕ} {S T : Based z ξ x} (h : Runs p S T) :
      Relation.ReflTransGen (fun U V => Nonempty (Move p U V)) S.L T.L := by
    induction h with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨_,_,m,_⟩ := step
      exact ih.tail ⟨m⟩
  have glue {p : ℕ} {S T : Level z ξ}
      (h : Relation.ReflTransGen (fun U V => Nonempty (Move p U V)) S T) :
      Nonempty (Gluing (stationaryModels n ξ).piece S.R T.R) := by
    induction h with
    | refl => exact ⟨.product _⟩
    | tail _ step ih =>
      obtain ⟨w⟩ := ih
      obtain ⟨m⟩ := step
      exact ⟨.glue w (.single ⟨m.w,m.realized.1⟩)⟩
  obtain ⟨first⟩ := glue (joined.trans (unbased added))
  obtain ⟨last⟩ := glue (unbased killed)
  exact ⟨.glue first last⟩

end IndexGeometry.TOP08.NormalPi
