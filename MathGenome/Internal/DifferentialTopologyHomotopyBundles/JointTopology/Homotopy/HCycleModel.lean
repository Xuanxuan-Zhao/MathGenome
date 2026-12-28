import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCycleModel
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains

open CategoryTheory P202.Cellular P202.Topology P202Specs.SingularChains
open P202Specs.RelativeSingularChains P202.SingularChains Set
open scoped Simplicial
noncomputable section
namespace JointTopology.CycleModel
universe u
variable {X : TopCat.{u}} {k m n : ℕ}
abbrev Emb (m n : ℕ) := Fin (m+1) ↪o Fin (n+1)

def restrict (a : Emb m n) (s : Simplex X n) : Simplex X m :=
  (simplexEquiv X m).symm ((simplexEquiv X n s).comp
    ⟨orderedAffineFace a, Convexity.StdSimplex.continuous_map ℝ a⟩)

@[simp] lemma evalRestrict (a : Emb m n) (s : Simplex X n) (t : StandardSimplex m) :
    simplexEquiv X m (restrict a s) t = simplexEquiv X n s (orderedAffineFace a t) := by
  simp [restrict]
  rfl

@[simp] lemma restrict_id (s : Simplex X n) : restrict (OrderEmbedding.id _) s = s := by
  apply (simplexEquiv X n).injective
  ext t
  rw [evalRestrict]
  exact congrArg (simplexEquiv X n s) (Convexity.StdSimplex.map_id t)

lemma restrict_comp (a : Emb k m) (b : Emb m n) (s : Simplex X n) :
    restrict a (restrict b s) = restrict (a.comp b) s := by
  apply (simplexEquiv X k).injective
  ext t
  rw [evalRestrict, evalRestrict, evalRestrict]
  exact congrArg (simplexEquiv X n s) (Convexity.StdSimplex.map_map t a b)

variable (c : Chains ℤ X k)

def Used (s : Simplex X n) := ∃ t ∈ c.support, ∃ a : Emb n k, restrict a t = s

lemma topUsed (s : Simplex X k) (h : s ∈ c.support) : Used c s :=
  ⟨s,h,OrderEmbedding.id _,restrict_id s⟩

lemma usedFace {s : Simplex X n} (hs : Used c s) (a : Emb m n) :
    Used c (restrict a s) := by
  obtain ⟨t,ht,b,rfl⟩ := hs
  exact ⟨t,ht,a.comp b,(restrict_comp a b t).symm⟩

def model : DeltaComplex.{u} where
  Simplex n := {s : Simplex X n // Used c s}
  face a s := ⟨restrict a s.val, usedFace c s.property a⟩
  face_id _ s := Subtype.ext (restrict_id s.val)
  face_comp a b s := Subtype.ext (restrict_comp a b s.val)

lemma finiteModel : Finite (Σ n, (model c).Simplex n) := by
  classical
  let A := Σ i : Fin (k+1), c.support × Emb i.val k
  let f : A → Σ n, (model c).Simplex n := fun ⟨i,t,a⟩ =>
    ⟨i.val, ⟨restrict a t.val,t.val,t.property,a,rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨n,⟨s,t,ht,a,rfl⟩⟩
  have h := Fintype.card_le_of_injective a a.injective
  simp only [Fintype.card_fin] at h
  exact ⟨⟨⟨n, h⟩,⟨t,ht⟩,a⟩,rfl⟩

abbrev space := TopCat.of (model c).Realization

def evaluate : space c ⟶ X := by
  let g : (model c).SimplexSum → X := fun p => simplexEquiv X p.1 p.2.1.val p.2.2
  have h : ∀ p q, (model c).faceSetoid.r p q → g p = g q := by
    intro p q hp
    change Relation.EqvGen _ p q at hp
    induction hp with
    | rel x y e =>
      cases e with
      | face a s t => exact evalRestrict a s.val t
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  refine TopCat.ofHom ⟨Quotient.lift g h, ?_⟩
  exact (deltaProjectionQuotient (model c)).continuous_iff.mpr
    (continuous_sigma_iff.mpr fun n => continuous_sigma_iff.mpr fun s =>
      (simplexEquiv X n s.val).continuous)

def chart (s : (model c).Simplex n) : Simplex (space c) n :=
  (simplexEquiv (space c) n).symm
    ⟨(model c).simplexChart n s, deltaChartContinuous _ _ _⟩

lemma chart_apply (s : (model c).Simplex n) (t : StandardSimplex n) :
    simplexEquiv (space c) n (chart c s) t = (model c).simplexChart n s t := by
  rw [chart, Equiv.apply_symm_apply]
  rfl

lemma chart_face (s : (model c).Simplex (n+1)) (i : Fin (n+2)) :
    face i (chart c s) = chart c ((model c).face i.succAboveOrderEmb s) := by
  apply (simplexEquiv _ _).injective
  rw [simplexEquiv_face]
  ext t
  rw [ContinuousMap.comp_apply, chart_apply, chart_apply, deltaFaceCompatibility]
  rfl

def liftChain (n : ℕ) : Chains ℤ X n →ₗ[ℤ] Chains ℤ (space c) n := by
  classical
  exact Finsupp.lsum ℤ fun s =>
    if h : Used c s then Finsupp.lsingle (chart c ⟨s,h⟩) else 0

lemma lift_single (s : Simplex X n) (h : Used c s) (r : ℤ) :
    liftChain c n (Finsupp.single s r) = Finsupp.single (chart c ⟨s,h⟩) r := by
  simp [liftChain, h]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
lemma lift_image (b : Chains ℤ X k) (hb : ∀ s ∈ b.support, Used c s) : ((chainMap ℤ ℤ (evaluate c)).f k).hom (liftChain c k b) = b := by
  rw [← Finsupp.sum_single b, Finsupp.sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s h
  rw [lift_single c s (hb s h), chainMap_single]
  congr 1

lemma lift_boundary (b : Chains ℤ X (n+1)) (hb : ∀ s ∈ b.support, Used c s) :
    boundary ℤ ℤ (space c) n (liftChain c _ b) =
      liftChain c n (boundary ℤ ℤ X n b) := by
  rw [← Finsupp.sum_single b, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [lift_single c s (hb s hs), boundary_single, boundary_single, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, chart_face]
  have hi : restrict i.succAboveOrderEmb s = face i s := by
    apply (simplexEquiv X n).injective
    rw [simplexEquiv_face]
    ext t
    rw [evalRestrict]
    rfl
  rw [← hi, lift_single c _ (usedFace c (hb s hs) i.succAboveOrderEmb)]
  rfl

lemma lift_supported (b : Chains ℤ X n) (A : Set (space c))
    (h : ∀ s ∈ b.support, ∀ hs : Used c s, ∀ t,
      (model c).simplexChart n ⟨s,hs⟩ t ∈ A) :
    ∀ s ∈ (liftChain c n b).support, ∀ t, simplexEquiv (space c) n s t ∈ A := by
  classical
  intro s hs t
  by_contra he
  apply Finsupp.mem_support_iff.mp hs
  rw [← Finsupp.sum_single b, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases hu : Used c a
  · rw [lift_single c a hu, Finsupp.single_eq_of_ne]
    rintro rfl
    rw [chart_apply] at he
    exact he (h a ha hu t)
  · simp [liftChain, hu]

/-- A face-closed family gives a CW subcomplex, including when different
ordered face embeddings have the same label. -/
lemma subcomplexOfFaces (D : DeltaComplex.{u}) [CWStructure D.Realization]
    (e : ∀ n, Cell D.Realization n ≃ D.Simplex n)
    (he : ∀ n (a : Cell D.Realization n),
      openCell D.Realization n a = D.simplexChart n (e n a) '' standardSimplexInterior n ∧
      ∃ p : Disk n ≃ₜ StandardSimplex n,
        (characteristic D.Realization n a : Disk n → D.Realization) =
          D.simplexChart n (e n a) ∘ p)
    (S : ∀ n, D.Simplex n → Prop)
    (hf : ∀ {m n} (a : Emb m n) (s : D.Simplex n), S n s → S m (D.face a s)) :
    ∃ L : Subcomplex D.Realization,
      (∀ n a, a ∈ L.cells n ↔ S n (e n a)) ∧
      ∀ n s, S n s → ∀ t, D.simplexChart n s t ∈ L.carrier := by
  let cells : ∀ n, Set (Cell D.Realization n) := fun n => {a | S n (e n a)}
  have cover (n) (s : D.Simplex n) (hs : S n s) (t : StandardSimplex n) :
      D.simplexChart n s t ∈ ⋃ m, ⋃ d : cells m, openCell D.Realization m d.val := by
    obtain ⟨m,_,a,u,hu,rfl⟩ := DeltaSupport.exists_interior_face t
    let d := (e m).symm (D.face a s)
    have hd : e m d = D.face a s := (e m).apply_symm_apply _
    have hsel : d ∈ cells m := by
      change S m (e m d)
      rw [hd]
      exact hf a s hs
    refine mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨⟨d,hsel⟩,?_⟩⟩
    rw [(he m d).1,hd]
    exact ⟨u,hu,deltaFaceCompatibility D a s u⟩
  refine ⟨⟨cells,?_⟩, fun _ _ => Iff.rfl, cover⟩
  intro n a ha
  rw [closureOpenCell]
  rintro _ ⟨z,rfl⟩
  obtain ⟨p,hp⟩ := (he n a).2
  rw [hp]
  exact cover n _ ha (p z)

variable {P : Pair.{u}}

/-- Select all ordered subfaces of the codimension-one labels landing in U. -/
def Selected (b : Chains ℤ P.space k) (n : ℕ) (s : (model b).Simplex n) : Prop :=
  ∃ m, k = m + 1 ∧ ∃ t : (model b).Simplex m, InSubspace P m t.val ∧
    ∃ a : Emb n m, (model b).face a t = s

lemma selectedFace (b : Chains ℤ P.space k) (a : Emb m n)
    (s : (model b).Simplex n) (h : Selected (P := P) b n s) :
    Selected (P := P) b m ((model b).face a s) := by
  obtain ⟨i,hi,t,ht,d,rfl⟩ := h
  exact ⟨i,hi,t,ht,a.comp d,((model b).face_comp a d t).symm⟩

lemma selected_image (b : Chains ℤ P.space k) (s : (model b).Simplex n)
    (h : Selected (P := P) b n s) (z : StandardSimplex n) :
    evaluate b ((model b).simplexChart n s z) ∈ P.subspace := by
  obtain ⟨i,_,t,ht,d,rfl⟩ := h
  rw [deltaFaceCompatibility]
  exact ht _

lemma cycle_lifts (b : Chains ℤ P.space k) (hb : RelativeCycle P k b)
    (A : Set (space b))
    (hA : ∀ n s, Selected (P := P) b n s → ∀ t, (model b).simplexChart n s t ∈ A) :
    RelativeCycle ⟨space b,A⟩ k (liftChain b k b) := by
  cases k with
  | zero => trivial
  | succ n =>
    change ∀ s ∈ (boundary ℤ ℤ (space b) n (liftChain b _ b)).support, _
    rw [lift_boundary b b (topUsed b)]
    apply lift_supported
    intro s hs hu
    exact hA n ⟨s,hu⟩ ⟨n,rfl,⟨s,hu⟩,hb s hs,OrderEmbedding.id _,(model b).face_id _ _⟩

/-- Finite fat realization of the support and all its ordered faces.
Coefficients retain signed multiplicities. Identifying all equal ordered
faces at once makes the alternating sum commute with the lift. -/
theorem represent : representation.{u} := by
  intro P k b hb
  obtain ⟨C,e,he⟩ := deltaRealizationCW (model b)
  let : CWStructure (model b).Realization := C
  obtain ⟨L,hL,hcover⟩ := subcomplexOfFaces (model b) e he
    (Selected (P := P) b) (selectedFace b)
  let Q : Pair := ⟨space b,L.carrier⟩
  have hm : MapsTo (evaluate b) L.carrier P.subspace := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hn
    rw [(he n a.val).1] at ha
    obtain ⟨t,_,rfl⟩ := ha
    exact selected_image b _ ((hL n a.val).mp a.property) t
  let f : Q ⟶ P := ⟨evaluate b,hm⟩
  refine ⟨Q,C,L,f,liftChain b k b,?_,rfl,?_,cycle_lifts b hb _ hcover,
    lift_image b b (topUsed b)⟩
  · let := finiteModel b
    exact Finite.of_equiv _ (Equiv.sigmaCongrRight e).symm
  · refine ⟨fun n a => chart b (e n a),?_,?_,?_⟩
    · intro n a
      obtain ⟨p,hp⟩ := (he n a).2
      refine ⟨p,fun z => ?_⟩
      exact (congrFun hp z).trans (chart_apply b (e n a) (p z)).symm
    · intro n a i
      refine ⟨(e n).symm ((model b).face i.succAboveOrderEmb (e (n+1) a)),?_⟩
      simp only [Equiv.apply_symm_apply]
      exact chart_face b _ i
    · intro n a ha t
      rw [chart_apply]
      exact hcover n _ ((hL n a).mp ha) t

/-- The support condition is exactly the cycle condition in the cokernel. -/
lemma relativeCycle_iff (b : Chains ℤ P.space k) :
    RelativeCycle P k b ↔
      (nonnegative ℤ ℤ P).d k (k-1) ((projection (chainFunctor ℤ ℤ) P).f k b) = 0 := by
  cases k with
  | zero =>
    rw [HomologicalComplex.shape _ 0 (0-1) (by simp)]
    simp [RelativeCycle]
  | succ n =>
    rw [Nat.succ_sub_one]
    let π := projection (chainFunctor ℤ ℤ) P
    have h := congrArg (fun f => f b) (π.comm (n+1) n)
    change (nonnegative ℤ ℤ P).d (n+1) n (π.f (n+1) b) =
      π.f n (boundary ℤ ℤ P.space n b) at h
    obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ P n
    rw [h, ← e.map_eq_zero_iff, he]
    constructor
    · intro hb
      ext s
      let d : Chains ℤ P.space n := boundary ℤ ℤ P.space n b
      change d s.val = 0
      by_contra hn
      exact s.property (hb s.val (Finsupp.mem_support_iff.mpr hn))
    · intro hz s hs
      by_contra hn
      exact Finsupp.mem_support_iff.mp hs
        (congrArg (fun f : Outside P n →₀ ℤ => f ⟨s,hn⟩) hz)

lemma cycle_representative (x : (nonnegative ℤ ℤ P).X k)
    (hx : (nonnegative ℤ ℤ P).d k (k-1) x = 0) :
    ∃ b : Chains ℤ P.space k, RelativeCycle P k b ∧
      (projection (chainFunctor ℤ ℤ) P).f k b = x := by
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((projection (chainFunctor ℤ ℤ) P).f k)).mp inferInstance x
  exact ⟨b,(relativeCycle_iff b).mpr hx,rfl⟩

end JointTopology.CycleModel
