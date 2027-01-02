import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleCellStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionPrisms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization

noncomputable section
namespace IndexGeometry.TOP08.HandleSimple
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec SimpleMaps
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open scoped MonoidAlgebra
open Subdivision.Prisms GeometryRows
set_option backward.isDefEq.respectTransparency false

variable {X Z : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Z]
  {p : C(X,Z)} {b : Z} {A : Subcomplex X} {ω : ∀ n, DiskOrientation.{0} n}
  {l : Choices p b A} [CWStructure (DeckSpec.Space p b)] {t : ℕ}
  {L : Frame p b A ω l} {C : Chains (Pi1 Z b)} (S : CellStages A t) (E : Enumeration L C)

private def supported (k : ℕ) (n : ℕ) : Submodule ℤ[Pi1 Z b] (C.V n) where
  carrier := {x | ∀ i, (E.index n i).val ∉ (S.stage k).cells n → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {x y} hx hy := by
    intro i hi
    rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' r x hx := by
    intro i hi
    rw [Pi.smul_apply,hx i hi,smul_zero]

private def parts : Stages C
  | k, .ofNat n => supported S E k n
  | _, .negSucc _ => ⊤

private theorem closedUnderBoundary
    (frames : ∀ k (h : ∀ n, A.cells n ⊆ (S.stage k).cells n),
      Nonempty (Frame p b (S.stage k) ω (fun n c => l n ⟨c.val,fun hc => c.property (h n hc)⟩)))
    (k n : ℕ) (x : C.V (↑n+1)) (hx : x ∈ supported S E k (n+1)) :
    C.d n x ∈ supported S E k n := by
  classical
  have h : A.carrier ⊆ (S.stage k).carrier := by
    calc
      A.carrier = (S.stage 0).carrier := congrArg _ S.start.symm
      _ ⊆ _ := S.mono (Nat.zero_le k)
  obtain ⟨R⟩ := frames k (DeckChains.nested_cells A _ h)
  intro j hj
  rw [pi_eq_sum_univ' x,map_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : (E.index (n+1) i).val ∈ (S.stage k).cells (n+1)
  · have z := dropBoundary L h R n (Finsupp.single (E.index (n+1) i) 1)
      ⟨(E.index n j).val,hj⟩
    rw [dropGenerator,dite_eq_left hi,map_zero,Finsupp.zero_apply] at z
    rw [map_smul,Pi.smul_apply,E.diff]
    exact (congrArg (fun y : ℤ[Pi1 Z b] => x i • y) z).trans (smul_zero _)
  · rw [hx i hi,zero_smul,map_zero,Pi.zero_apply]

private def filtrationOfCells
    (frames : ∀ k (h : ∀ n, A.cells n ⊆ (S.stage k).cells n),
      Nonempty (Frame p b (S.stage k) ω (fun n c => l n ⟨c.val,fun hc => c.property (h n hc)⟩))) :
    Filtration C where
  part := parts S E
  mono := by
    rintro k m h (n|n)
    · intro x hx i hi
      exact hx i (fun he => hi (DeckChains.nested_cells _ _ (S.mono h) n he))
    · exact le_rfl
  stable := by
    rintro k (n|n) x hx
    · exact closedUnderBoundary S E frames k n x hx
    · exact Submodule.mem_top

variable {S} {k : ℕ} {P : Piece (Pi1 Z b)} (a : CellPiece S L k P)

private def insertCells : Columns C P.r
  | .ofNat n => (readRows (E.index n)).toLinearMap.comp (Subdivision.Prisms.write (a.j n))
  | .negSucc _ => 0

private theorem inserted (n : ℕ) (i : Fin (P.r n)) :
    insertCells E a n (Pi.single i 1) = Pi.single ((E.index n).symm (a.j n i)) 1 := by
  change readRows (b := b) (E.index n) (Subdivision.Prisms.write (a.j n) (Pi.single i 1)) = _
  rw [Subdivision.Prisms.writeSingle]
  simpa using readRows_single (b := b) (E.index n) ((E.index n).symm (a.j n i))

private theorem outside (n : ℕ) (x : Integral.Vec (Pi1 Z b) (P.r n)) (i : Fin (C.r n))
    (hi : E.index n i ∉ Set.range (a.j n)) : insertCells E a n x i = 0 :=
  Finsupp.mapDomain_of_notMem_range (Finsupp.equivFunOnFinite.symm x) _ hi

private theorem inside (n : ℕ) (x : Integral.Vec (Pi1 Z b) (P.r n)) (i : Fin (C.r n))
    (j : Fin (P.r n)) (h : a.j n j = E.index n i) : insertCells E a n x i = x j := by
  change Subdivision.Prisms.write (a.j n) x (E.index n i) = _
  rw [← h,writeAt (a.inj n)]

variable {F : Filtration C}
private theorem placement
    (hf : ∀ m (n : ℕ) x, x ∈ F.part m n ↔
      ∀ i, (E.index n i).val ∉ (S.stage m).cells n → x i = 0) :
    Placed F k (insertCells E a) where
  mem := by
    rintro (n|n) x
    · apply (hf _ n _).mpr
      intro i hi
      exact outside E a n x i fun h => hi (((a.fresh n _).mp h).1)
    · change (0 : C.V (.negSucc n)) ∈ _
      exact Submodule.zero_mem _
  cols := by
    rintro (n|n)
    · refine ⟨⟨fun i => (E.index n).symm (a.j n i),
        (E.index n).symm.injective.comp (a.inj n)⟩,inserted E a n,?_⟩
      intro x hx j
      apply (hf _ n x).mp hx
      change (E.index n ((E.index n).symm (a.j n j))).val ∉ _
      rw [Equiv.apply_symm_apply]
      exact ((a.fresh n _).mp (Set.mem_range_self j)).2
    · have : IsEmpty (Fin (P.r (.negSucc n))) := by
        rw [a.negative _ (by omega)]
        infer_instance
      exact ⟨⟨isEmptyElim,fun i => isEmptyElim i⟩,fun j => isEmptyElim j,
        fun _ _ j => isEmptyElim j⟩

private theorem raw
    (hf : ∀ m (n : ℕ) x, x ∈ F.part m n ↔
      ∀ i, (E.index n i).val ∉ (S.stage m).cells n → x i = 0)
    (i : ℤ) (x : Integral.Vec (Pi1 Z b) (P.r (i+1))) :
    C.d i (insertCells E a (i+1) x) - insertCells E a i (P.d i x) ∈ F.part k i := by
  classical
  cases i with
  | negSucc n =>
    have : IsEmpty (Fin (C.r (.negSucc n))) := by
      rw [E.negative _ (by omega)]
      infer_instance
    rw [Subsingleton.elim (_ - _) (0 : C.V (.negSucc n))]
    exact Submodule.zero_mem _
  | ofNat n =>
    apply (hf _ n _).mpr
    intro i hi
    rw [Pi.sub_apply,sub_eq_zero]
    by_cases h : (E.index n i).val ∈ (S.stage (k+1)).cells n
    · obtain ⟨j,hj⟩ := (a.fresh n _).mpr ⟨h,hi⟩
      refine Eq.trans ?_ (inside E a n (P.d n x) i j hj).symm
      rw [pi_eq_sum_univ' x]
      simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply]
      apply Finset.sum_congr rfl
      intro q _
      change x q • C.d n (insertCells E a (↑(n+1 : ℕ)) (Pi.single q 1)) i =
        x q • P.d n (Pi.single q 1) j
      rw [inserted,E.diff,Equiv.apply_symm_apply,a.entry,hj]
    · have z := F.stable (k+1) n _ ((placement E a hf).mem (↑(n+1 : ℕ)) x)
      exact ((hf _ n _).mp z i h).trans (outside E a n _ i
        (fun he => h ((a.fresh _ _).mp he).1)).symm

include E in
private theorem ranks (P : ℕ → Piece (Pi1 Z b)) (a : ∀ k, k < t → CellPiece S L k (P k))
    (i : ℤ) : C.r i = ∑ k ∈ Finset.range t, (P k).r i := by
  classical
  cases i with
  | negSucc n =>
    rw [E.negative _ (by omega)]
    exact (Finset.sum_eq_zero fun k hk =>
      (a k (Finset.mem_range.mp hk)).negative _ (by omega)).symm
  | ofNat n =>
    let I := Σ k : Fin t, Fin ((P k).r n)
    let f : I → RelCell A n := fun u => (a u.1 u.1.isLt).j n u.2
    have fresh (u : I) : (f u).val ∈ (S.stage (u.1.val+1)).cells n ∧
        (f u).val ∉ (S.stage u.1.val).cells n :=
      ((a u.1 u.1.isLt).fresh n _).mp (Set.mem_range_self _)
    have le (u v : I) (h : f u = f v) : u.1.val ≤ v.1.val := by
      by_contra! hlt
      apply (fresh u).2
      rw [h]
      exact DeckChains.nested_cells _ _ (S.mono hlt) n (fresh v).1
    have inj : Function.Injective f := by
      rintro ⟨k,j⟩ ⟨m,q⟩ h
      have eq : k = m := Fin.ext (le_antisymm (le _ _ h) (le _ _ h.symm))
      subst m
      exact congrArg (Sigma.mk k) ((a k k.isLt).inj n h)
    have sur : Function.Surjective f := by
      intro c
      have ht : c.val ∈ (S.stage t).cells n := by
        apply (DeckChains.cell_mem _ _ ⟨0,by simp⟩).mpr
        rw [S.finish]
        exact Set.mem_univ _
      have ex : ∃ m, c.val ∈ (S.stage m).cells n := ⟨t,ht⟩
      have hm := Nat.find_spec ex
      have bound := Nat.find_min' ex ht
      cases he : Nat.find ex with
      | zero =>
        rw [he,S.start] at hm
        exact (c.property hm).elim
      | succ k =>
        rw [he] at hm bound
        have hk : k < t := bound
        have hn : c.val ∉ (S.stage k).cells n := Nat.find_min ex (by omega)
        obtain ⟨j,hj⟩ := ((a k hk).fresh n c).mpr ⟨hm,hn⟩
        exact ⟨⟨⟨k,hk⟩,j⟩,hj⟩
    let e : I ≃ Fin (C.r n) := (Equiv.ofBijective f ⟨inj,sur⟩).trans (E.index n).symm
    have count := Fintype.card_congr e
    simp only [I,Fintype.card_sigma,Fintype.card_fin] at count
    rw [← Fin.sum_univ_eq_sum_range]
    exact count.symm

theorem cellularBlocks : cellularBlocksSpec := by
  intro X Z _ _ _ _ p b A ω l _ t S L frames P a
  obtain ⟨C,⟨E⟩⟩ := GeometryRows.enumerate L
  let F := filtrationOfCells S E frames
  let u : ∀ k, Columns C (P k).r := fun k =>
    if hk : k < t then insertCells E (a k hk) else fun _ => 0
  have hf : ∀ m (n : ℕ) x, x ∈ F.part m n ↔
      ∀ i, (E.index n i).val ∉ (S.stage m).cells n → x i = 0 := fun _ _ _ => Iff.rfl
  refine ⟨C,E,F,u,hf,?_,?_,?_,ranks E P a⟩
  · intro k hk n x i
    dsimp only [u]
    rw [dite_eq_left hk]
    rfl
  · intro k hk
    dsimp only [u]
    rw [dite_eq_left hk]
    exact placement E _ hf
  · intro k hk
    dsimp only [u]
    rw [dite_eq_left hk]
    exact raw E _ hf

end IndexGeometry.TOP08.HandleSimple
