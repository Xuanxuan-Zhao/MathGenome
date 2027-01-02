import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProjectiveCellCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineSpaces

noncomputable section
namespace IndexGeometry.TOP05.ProjectiveCellCharts
open JointTopology.Bundles Projective Grass Schubert P202.Cellular P202Specs.CellularChains
open IncidenceSpec FinitePowersSpec IndexGeometry.TOP05.Multiplicative ComplexProjectiveSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {r : ℕ} {n m : Exp r} {X Y : FinCW.{0}}

private lemma stageEmbedding (d : ℕ) : Topology.IsEmbedding (stage d) := by
  obtain ⟨S,_⟩ := LineSpaces.complexCells
  obtain ⟨_,_,_,h,_⟩ := S.stages (d+1)
  exact h

private lemma range_iff {w : LineSpaces.Infinite ℂ} {k : ℕ} (h : Pivot w k) (d : ℕ) :
    w ∈ Set.range (stage d) ↔ k ≤ d := by
  obtain ⟨a,ha,rfl⟩ := h
  refine (stage_iff w (d+1)).trans ((bounded_iff ha _).symm.trans ?_)
  exact ⟨fun e => Nat.le_of_lt_succ (e 0),fun e j => by fin_cases j; exact Nat.lt_succ_of_le e⟩

private lemma unique {w : LineSpaces.Infinite ℂ} {k t : ℕ} (h : Pivot w k) (g : Pivot w t) :
    k = t := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  rw [(unique_pivots w).unique ha hb]

private lemma inhabitedCell {T : Type} [TopologicalSpace T] [CellStructure T]
    (s : ℕ) (i : Cell T s) : (openCell T s i).Nonempty :=
  ⟨_, ⟨⟨0, by simp⟩, rfl⟩⟩

theorem construct : Spec.construct := by
  intro r n X e l hd hm
  let c : Fin r → C(X.X, LineSpaces.Infinite ℂ) := fun j =>
    ⟨fun z => stage (n j) (e z j), (stage _).continuous.comp ((continuous_apply j).comp e.continuous)⟩
  refine ⟨⟨c,l,?_,hd,?_,hm,e,fun _ _ => rfl⟩,rfl,rfl⟩
  · intro s i j
    obtain ⟨z,hz⟩ := inhabitedCell s i
    exact (range_iff ((hm s i z).mp hz j) _).mp ⟨_,rfl⟩
  · intro s i k h
    obtain ⟨z,hz⟩ := inhabitedCell s i
    have hk : z ∈ openCell X.X s k := (hm s k z).mpr (h ▸ (hm s i z).mp hz)
    have eq : (⟨s,i⟩ : Σ t, Cell X.X t) = ⟨s,k⟩ :=
      CWStructure.disjoint_interiors.elim_set (Set.mem_univ _) (Set.mem_univ _) z hz hk
    exact eq_of_heq (Sigma.mk.inj eq).2

private lemma labelAt (A : Chart n X) (s : ℕ) (a : Exp r) (ha : weight a = s)
    (z : X.X) (hz : ∀ j, Pivot (A.c j z) (a j)) : ∃ i : Cell X.X s, A.l s i = a := by
  have hc : z ∈ ⋃ t, ⋃ i, openCell X.X t i := by rw [CWStructure.cover]; trivial
  obtain ⟨t,i,hi⟩ := Set.mem_iUnion₂.mp hc
  have h : A.l t i = a := funext fun j => unique ((A.mem t i z).mp hi j) (hz j)
  have ht : t = s := Int.ofNat_inj.mp ((A.degree t i).symm.trans ((congrArg weight h).trans ha))
  subst t
  exact ⟨i,h⟩

private lemma realize (A : Chart n X) (w : Fin r → LineSpaces.Infinite ℂ)
    (h : ∀ j, w j ∈ Set.range (stage (n j))) : ∃ z, ∀ j, A.c j z = w j := by
  choose v hv using h
  refine ⟨A.e.symm v,fun j => ?_⟩
  rw [A.coord,A.e.apply_symm_apply]
  exact hv j

private lemma separate (A : Chart n X) (x y : X.X) (h : ∀ j, A.c j x = A.c j y) : x = y := by
  apply A.e.injective
  funext j
  apply (stageEmbedding _).injective
  rw [← A.coord,← A.coord,h]

private lemma pivotExists (d : ℕ) : ∃ w, Pivot w d := by
  obtain ⟨S,H⟩ := LineSpaces.complexCells
  let := S.cw
  let := (H d).1.some
  let u : Cell (LineSpaces.Infinite ℂ) (2*d) := default
  obtain ⟨w,hw⟩ := inhabitedCell _ u
  rw [S.strata] at hw
  refine ⟨w,S.label ⟨_,u⟩,hw,?_⟩
  have hd : 2*S.label ⟨_,u⟩ 0 = 2*d := by
    simpa [Schubert.dim,Complex.finrank_real_complex] using S.dimension _ u
  omega

theorem topCell : Spec.topCell := by
  intro r n X A s ha
  choose w hw using fun j => pivotExists (n j)
  obtain ⟨z,hz⟩ := realize A w fun j => (range_iff (hw j) _).mpr le_rfl
  exact labelAt A s n ha z fun j => by rw [hz]; exact hw j

theorem equalStage : Spec.equalStage := by
  intro r N X A
  exact ⟨A.e,A.coord⟩

theorem inclusion : Spec.inclusion := by
  intro r n m X Y A B h
  have cont (j : Fin r) : Continuous (Projective.inclusion (K := ℂ) (h j)) :=
    (stageEmbedding (m j)).continuous_iff.mpr (stage (n j)).continuous
  let f : C(X.X,Y.X) :=
    ⟨fun z => B.e.symm (fun j => Projective.inclusion (h j) (A.e z j)),
      B.e.symm.continuous.comp (continuous_pi fun j =>
        (cont j).comp ((continuous_apply j).comp A.e.continuous))⟩
  have coord (j) (z) : B.c j (f z) = A.c j z := by
    rw [B.coord,A.coord]
    dsimp only [f,ContinuousMap.coe_mk]
    rw [B.e.apply_symm_apply]
    rfl
  have cells (s) (i : Cell X.X s) : ∃ k : Cell Y.X s, B.l s k = A.l s i ∧
      Set.BijOn f (openCell X.X s i) (openCell Y.X s k) := by
    obtain ⟨z,hz⟩ := inhabitedCell s i
    obtain ⟨k,hk⟩ := labelAt B s _ (A.degree s i) (f z) fun j => by
      rw [coord]
      exact (A.mem s i z).mp hz j
    refine ⟨k,hk,?_,?_,?_⟩
    · intro x hx
      apply (B.mem s k _).mpr
      intro j
      rw [hk,coord]
      exact (A.mem s i x).mp hx j
    · intro x _ y _ he
      apply separate A
      intro j
      rw [← coord,← coord,he]
    · intro y hy
      have py : ∀ j, Pivot (B.c j y) (A.l s i j) := by
        rw [← hk]
        exact (B.mem s k y).mp hy
      obtain ⟨x,hx⟩ := realize A (fun j => B.c j y)
        (fun j => (range_iff (py j) _).mpr (A.bound s i j))
      refine ⟨x,(A.mem s i x).mpr fun j => ?_,separate B _ _ fun j => (coord j x).trans (hx j)⟩
      rw [hx]
      exact py j
  refine ⟨⟨f,?_⟩,coord,cells⟩
  intro d x hx
  simp only [skeletonLT,Set.mem_iUnion] at hx ⊢
  obtain ⟨s,hs,i,hi⟩ := hx
  obtain ⟨k,_,bij⟩ := cells s i
  exact ⟨s,hs,k,bij.mapsTo hi⟩

private lemma appendWeight (a b : Exp r) :
    weight (Fin.append a b) = weight a + weight b := by
  simp only [weight,Fin.sum_univ_add,Fin.append_left,Fin.append_right,mul_add]

private lemma reindex (A : Chart n X) (d : Exp r) (h : d = n) :
    ∃ e : X.X ≃ₜ ((j : Fin r) → Lines ℂ (d j)), ∀ j z, A.c j z = stage (d j) (e z j) := by
  subst d
  exact ⟨A.e,A.coord⟩

private lemma pairLeft (A : Chart n X) (δ : Diagonal X) (i : Fin r) (z : δ.W.X) :
    pairCoord A δ (Fin.castAdd r i) z = A.c i (δ.e z).1 := by
  unfold pairCoord
  rw [Fin.append_left]
  rfl

private lemma pairRight (A : Chart n X) (δ : Diagonal X) (i : Fin r) (z : δ.W.X) :
    pairCoord A δ (Fin.natAdd r i) z = A.c i (δ.e z).2 := by
  unfold pairCoord
  rw [Fin.append_right]
  rfl

private lemma pairHomeo (A : Chart n X) (δ : Diagonal X) :
    ∃ e : δ.W.X ≃ₜ ((j : Fin (r+r)) → Lines ℂ (Fin.append n n j)),
      ∀ j z, pairCoord A δ j z = stage (Fin.append n n j) (e z j) := by
  let F := fun j : Fin (r+r) => Lines ℂ (Fin.append n n j)
  let u : Fin r ⊕ Fin r ≃ Fin (r+r) := finSumFinEquiv
  obtain ⟨L,hL⟩ := reindex A (fun j => Fin.append n n (u (.inl j))) (funext (Fin.append_left n n))
  obtain ⟨R,hR⟩ := reindex A (fun j => Fin.append n n (u (.inr j))) (funext (Fin.append_right n n))
  let g := (δ.e.trans (L.prodCongr R)).trans
    (Homeomorph.sumPiEquivProdPi (Fin r) (Fin r) (fun j => F (u j))).symm
  refine ⟨g.trans (Homeomorph.piCongrLeft (Y := F) u),?_⟩
  intro j z
  obtain ⟨i,rfl⟩ := u.surjective j
  rw [Homeomorph.trans_apply,Homeomorph.piCongrLeft_apply_apply]
  cases i with
  | inl i =>
    exact (pairLeft A δ i z).trans (hL i (δ.e z).1)
  | inr i =>
    exact (pairRight A δ i z).trans (hR i (δ.e z).2)

private lemma pairMem (A : Chart n X) (δ : Diagonal X) {p q : ℕ}
    (i : Cell X.X p) (j : Cell X.X q) (z : δ.W.X) :
    z ∈ region δ i j ↔ ∀ t, Pivot (pairCoord A δ t z) (Fin.append (A.l p i) (A.l q j) t) := by
  constructor
  · rintro ⟨hx,hy⟩ t
    refine Fin.addCases ?_ ?_ t
    · intro a
      rw [pairLeft,Fin.append_left]
      exact (A.mem p i _).mp hx a
    · intro a
      rw [pairRight,Fin.append_right]
      exact (A.mem q j _).mp hy a
  · intro h
    refine ⟨(A.mem p i _).mpr fun a => ?_,(A.mem q j _).mpr fun a => ?_⟩
    · simpa only [pairLeft,Fin.append_left] using h (Fin.castAdd r a)
    · simpa only [pairRight,Fin.append_right] using h (Fin.natAdd r a)

theorem rectangles : Spec.rectangles := by
  intro r n X A δ H
  obtain ⟨e,he⟩ := pairHomeo A δ
  have labels (s : ℕ) (k : Cell δ.W.X s) : ∃ a : Exp (r+r), weight a = s ∧
      ∀ z, z ∈ openCell δ.W.X s k ↔ ∀ t, Pivot (stage (Fin.append n n t) (e z t)) (a t) := by
    obtain ⟨p,q,i,j,hs,hk⟩ := H s k
    refine ⟨Fin.append (A.l p i) (A.l q j),?_,?_⟩
    · rw [appendWeight,A.degree,A.degree,hs,Nat.cast_add]
    · intro z
      rw [hk,pairMem]
      apply forall_congr'
      intro t
      rw [he]
  choose l hd hm using labels
  obtain ⟨B,hB,_⟩ := construct e l hd hm
  have hc : B.c = pairCoord A δ := by
    funext t
    apply ContinuousMap.ext
    intro z
    rw [B.coord,hB,he]
  refine ⟨B,hc,?_⟩
  intro s k p q i j h
  obtain ⟨z,hz⟩ := inhabitedCell s k
  have hb := (B.mem s k z).mp hz
  rw [hc] at hb
  have ha := (pairMem A δ i j z).mp (h ▸ hz)
  exact funext fun t => unique (hb t) (ha t)

end IndexGeometry.TOP05.ProjectiveCellCharts
