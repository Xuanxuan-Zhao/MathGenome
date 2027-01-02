import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CapDualBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapFlagFactor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FilteredSimpleMap

noncomputable section
namespace IndexGeometry.TOP08.CapDualBlocks
open Classical Set CategoryTheory CategoryTheory.Limits HomologicalComplex
open DualCells Structures FlagComparison FlagCap SmoothCapTorsion
open SmoothManifolds.ModelData P202Specs.RelativeSingularChains
open P202Specs.LocalOrientation P202.LocalOrientation
open P202Specs.SingularChains
set_option backward.isDefEq.respectTransparency false

theorem vanish_of_motion {X : Type} [TopologicalSpace X] {C : Set X}
    (H : Motion C) (hH : ∀ x, H.finish x ∈ C) (n : ℕ) :
    IsZero (relativeHomology ℤ ℤ (subPair C) (n : ℤ)) := by
  apply ((HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
    (relativeExtensionIso ℤ (subPair C))).isZero_iff.mpr
  apply ((relK C).extendHomologyIso (degreeEmbedding 0) (j := n) (j' := (n : ℤ))
    (by change 0 + (n : ℤ) = _; simp)).isZero_iff.mpr
  rw [← exactAt_iff_isZero_homology,exactAt_iff' _ (n+1) n (n-1)
    (by simp) (by cases n <;> simp),ShortComplex.moduleCat_exact_iff]
  intro y hy
  obtain ⟨x,rfl⟩ := proj_surj C n y
  have hx : relCycle C x := by
    cases n with
    | zero => trivial
    | succ k =>
      change (relK C).d (k+1) k ((projK C).f (k+1) x) = 0 at hy
      rw [proj_boundary] at hy
      exact (proj_zero C _).mp hy
  obtain ⟨w,hw⟩ := absolute_motion H hH hx
  refine ⟨(projK C).f (n+1) w,?_⟩
  have he := (proj_zero C _).mpr hw
  change (projK C).f n ((show ZChain X n from x) - integralD X n w) = 0 at he
  rw [map_sub,← proj_boundary] at he
  exact (sub_eq_zero.mp he).symm

theorem model_boundary_zero {n : ℕ} {a : SmoothManifolds.ModelKind}
    (x : ModelSpace n a) (hx : x.val ∉ interior (modelSet n a)) (k : ℕ) :
    IsZero (LocalGroup ℤ (ModelSpace n a) x k) := by
  cases a with
  | euclidean => simp [modelSet] at hx
  | halfSpace =>
    cases n with
    | zero => simp [modelSet,halfSpaceSet] at hx
    | succ n =>
      let i := Fin.last n
      have h0 : x.val i = 0 := by
        apply le_antisymm _ x.property
        by_contra! h
        apply hx
        exact mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds h)
            (fun y h => (show (0 : ℝ) < y i from h).le))
      let f : C(unitInterval × HalfSpace (n+1),HalfSpace (n+1)) :=
        ⟨fun p => ⟨fun j => p.2.val j + p.1.val,add_nonneg p.2.property p.1.property.1⟩,
          by apply Continuous.subtype_mk; apply continuous_pi; intro j; exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).add (continuous_subtype_val.comp continuous_fst)⟩
      have init (z) : f (0,z) = z := Subtype.ext (funext fun j => add_zero _)
      have pos (t : unitInterval) (ht : 0 < t.val) (z : HalfSpace (n+1)) :
          f (t,z) ≠ x := by
        intro e
        have he : z.val i + t.val = 0 :=
          (congrArg (fun u : HalfSpace (n+1) => u.val i) e).trans h0
        exact (add_pos_of_nonneg_of_pos z.property ht).ne' he
      let H : Motion ({x}ᶜ : Set (HalfSpace (n+1))) :=
        ⟨f,init,by
          intro t z hz
          rcases t.property.1.eq_or_lt with ht|ht
          · have : t = 0 := Subtype.ext ht.symm
            rwa [this,init]
          exact pos t ht z⟩
      exact vanish_of_motion H (pos 1 zero_lt_one) k

theorem chart_interior (M : Geometry.Space) (x : M) :
    (chartAt (ModelSpace M.dim M.kind) x x).val ∈ interior (modelSet M.dim M.kind) ↔
      x ∉ M.model.boundary M := by
  have hr : range M.model = modelSet M.dim M.kind := by
    ext y
    exact ⟨by rintro ⟨z,rfl⟩; rw [M.inclusion]; exact z.property,
      fun h => ⟨⟨y,h⟩,M.inclusion _⟩⟩
  change _ ↔ ¬M.model.IsBoundaryPoint x
  rw [← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ModelWithCorners.IsInteriorPoint,hr]
  change _ ↔ M.model (chartAt _ x x) ∈ _
  rw [M.inclusion]

theorem local_zero (M : Geometry.Space) (x : M) (k : ℕ)
    (hk : k < M.dim ∨ x ∈ M.model.boundary M) : IsZero (LocalGroup ℤ M x k) := by
  let c := chartAt (ModelSpace M.dim M.kind) x
  have h : x ∈ c.source := mem_chart_source _ _
  by_cases hi : (c x).val ∈ interior (modelSet M.dim M.kind)
  · have hl := hk.resolve_right ((chart_interior M x).mp hi)
    let d := c.trans (ambientInterior _ (c x))
    let e : Euclidean M.dim ≃ₜ Coordinate M.dim :=
      (Homeomorph.Set.univ (Euclidean M.dim)).symm
    let f := d.trans e.toOpenPartialHomeomorph
    have hm : x ∈ f.source := ⟨⟨h,hi⟩,mem_univ _⟩
    apply (partialHomeomorphLocalHomologyIso ℤ f ⟨x,hm⟩ k).isZero_iff.mpr
    apply ((relativeHomologyFunctor ℤ ℤ (k : ℤ)).mapIso
      (localPairIsoOfHomeomorph (coordinateTranslation M.dim (f x)) (f x))).isZero_iff.mpr
    change IsZero (LocalGroup ℤ (Coordinate M.dim) (coordinateTranslation M.dim (f x) (f x)) k)
    rw [coordinateTranslation_center]
    generalize M.dim = m at hl ⊢
    cases m with
    | zero => omega
    | succ m => exact (localEuclideanPositive ℤ m k).2 hl.ne
  exact (partialHomeomorphLocalHomologyIso ℤ c ⟨x,h⟩ k).isZero_iff.mpr
    (model_boundary_zero (c x) hi k)

section Smooth
variable (M : Geometry.Space) [CompactSpace M]
  (P : SimpleSpec.SmoothPair M (M.model.boundary M))
  {z w : ZChain M M.dim}

theorem smooth_local (hz : fundamental (M.model.boundary M) z)
    (hc : relCycle (M.model.boundary M) w) (hr : relZero (M.model.boundary M) (w-z))
    {p : ℕ} (u : S M p) (hu : flag P.h u) :
    integralLocal (antistar P.h (lastFace P.h u) ∪ ∅) (¬inside (M.model.boundary M) u) w := by
  let F := lastFace P.h u
  let x := eval u (.single (Fin.last p))
  let C := antistar P.h F ∪ ∅
  have hn : F.Nonempty := Finset.card_pos.mp (by unfold F; rw [flag_card hu]; omega)
  have hx : (P.h.symm x).val = bary F := last_coords (of_flag hu)
  have hC : x ∉ C := by
    rintro (⟨v,hv,h0⟩|he)
    · rw [hx] at h0
      exact (bary_pos hv).ne' h0
    exact he
  have hd : Detect C x := detect_of_localize (localize_antistar hn (lastFace_mem (of_flag hu))
    hx (fun _ he => he.elim))
  have h1 : C ⊆ {x}ᶜ := fun y hy e => hC ((show y = x from e) ▸ hy)
  have kill (k) (hk : k < M.dim ∨ x ∈ M.model.boundary M)
      (y : ZChain M k) (hy : relCycle C y) : relZero C y :=
    detect_relZero hd hy (relZero_of_vanish _ (local_zero M x k hk) y (relCycle_le h1 hy))
  refine ⟨fun k hk => kill k (.inl hk),?_⟩
  intro y hy
  by_cases hb : x ∈ M.model.boundary M
  · exact .inl (kill _ (.inr hb) y hy)
  have hsub : M.model.boundary M ⊆ C := by
    intro r hr'
    left
    by_contra he
    apply hb
    apply face_closed M P r hr' x
    intro v hv
    rw [hx]
    exact (bary_mem hn).2.1 v (fun hF => he ⟨v,hF,hv⟩)
  obtain ⟨m,hm,_⟩ := hz.2 x hb y (relCycle_le h1 hy)
  exact .inr ⟨fun hi => hb (hi (.single (Fin.last p))),m,
    detect_relZero hd (relCycle_sub_mul hy (relCycle_le hsub hc) m)
      (relZero_decompose (hsub.trans h1) hr m hm)⟩

open LocalSpec P202Specs.AlexanderWhitney P202.AlexanderWhitney
universe v

/-- Only support on full flags is needed for evaluation. In particular no
coefficients in other components have to be prescribed. -/
theorem smooth_star (hz : fundamental (M.model.boundary M) z)
    (hw : ∀ s ∈ w.support, flag P.h s)
    (hc : relCycle (M.model.boundary M) w) (hr : relZero (M.model.boundary M) (w-z)) :
    starTest.{v} P.h (M.model.boundary M) ∅ w := by
  intro Z _ p u hu k hk a ha hδ htop
  let C := antistar P.h (lastFace P.h u) ∪ ∅
  have H := smooth_local M P hz hc hr u hu
  have hB : faceClosed P.h ∅ := fun _ he => he.elim
  have hC : faceClosed P.h C := antistar_closed_faces _ _ hB
  have hac : flagCocycle P.h (trivialSystem M Z) C a := by
    refine ⟨?_,hδ⟩
    intro t ht hi
    exact Classical.byContradiction fun hn => ((inside_star_iff hB ht).mpr (ha _ ht hn)) hi
  obtain ⟨c,hc',hca⟩ := lift_cocycle (coFilling_of_faceClosed hC _) _ hac
  have hv (j) (hj : j ≤ k) := H.1 j (by omega)
  have he (x : ZChain M (k+1)) (hx : relCycle C x) : value c x = 0 := by
    rcases hk.lt_or_eq with hlt|e
    · exact value_boundary hc' (H.1 _ hlt x hx)
    have heval : ∀ (n : ℕ) (y : ZChain M n), k+1=n →
        (∀ s ∈ y.support, flag P.h s) →
        (∀ e : k+1=n, ¬inside (M.model.boundary M) u →
          (∑ s ∈ y.support, y s • (show Z from a (interval s 0 (k+1) (by omega)))) = 0) →
        integralLocal C (¬inside (M.model.boundary M) u) y → value c x = 0 := by
      rintro _ y rfl hy ht H'
      refine evaluate_local H' hc' ?_ x hx
      intro hi
      refine Eq.trans ?_ (ht rfl hi)
      change (∑ s ∈ y.support, y s • (show Z from c s)) = _
      apply Finset.sum_congr rfl
      intro s hs
      rw [interval_self,hca _ (of_flag (hy _ hs))]
    exact heval _ w e hw htop H
  obtain ⟨b,hb,hdb⟩ := primitive_of_evaluation k hv hc' he
  refine ⟨b,fun s hs hn => (inside_star_iff hB hs).mp (fun hi => hn (hb _ hi)),?_⟩
  intro s hs
  rw [hdb,hca _ hs]

end Smooth

open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open JointTopology.Homotopy FilteredSimpleMap
open scoped MonoidAlgebra

section Filtration
variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X} {V : Type} {K : Structures.Complex V}
    {h : Triangulation K X} (L : FlagBasis h b) (n : ℕ)

def firstLevel : Levels L.chains
  | .ofNat q, k => n+1 - (common h (L.enum q k).val).card
  | .negSucc _, _ => 0

def firstWeight : Weights L.chains
  | .ofNat q, k => L.weight base q k
  | .negSucc _, _ => (1,1)

def degree {G : Type} [Group G] (U : Chains G) : Levels U := fun i _ => i.toNat

theorem graded_boundary (hdim : ∀ {F}, F ∈ K.faces → F.card ≤ n+1)
    (i : ℤ) (j : Fin (L.chains.r (i+1))) (k : Fin (L.chains.r i))
    (hne : L.chains.d i (Pi.single j 1) k ≠ 0) :
    firstLevel L n i k ≤ firstLevel L n (i+1) j ∧
    (firstLevel L n (i+1) j = firstLevel L n i k →
      Integral (firstWeight L (i+1) j) (firstWeight L i k)
        (L.chains.d i (Pi.single j 1) k)) := by
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, (q : ℤ) = i := by
    have hk : k.val < L.rank i := k.isLt
    exact ⟨i.toNat,by by_contra! e; have := L.neg i (by omega); omega⟩
  have hs := (L.incidence_order q j k hne).1
  have hb := hdim (common_mem (L.enum q k).property.1)
  have hc := Finset.card_le_card hs
  change n+1 - (common h (L.enum q k).val).card ≤
    n+1 - (common h (L.enum (q+1) j).val).card ∧
    (n+1 - (common h (L.enum (q+1) j).val).card =
       n+1 - (common h (L.enum q k).val).card → _)
  exact ⟨by omega,fun _ => L.first_integral q j k (Finset.eq_of_subset_of_card_le hs (by omega))⟩

variable {R : Subcomplex X} {C U : Chains (Pi1 X b)}
    (P : Model R b C) (E : Dual n C U)
include P E in
theorem upper (i : ℤ) (j : Fin (U.r i)) : i ≤ n := by
  by_contra! hi
  let _ := P.cw
  have h := P.enum.negative ((n : ℤ)-i) (by omega)
  have := ((E.index ((n : ℤ)-i) i (by omega)).symm j).isLt
  omega

include P E in
theorem lower (J : Subdivision.Tri X) (hdim : ∀ {F}, F ∈ J.K.faces → F.card ≤ n+1)
    (i : ℤ) (j : Fin (U.r i)) : 0 ≤ i := by
  by_contra! hi
  obtain ⟨p,hp⟩ : ∃ p : ℕ, (p : ℤ)+i=n := ⟨((n : ℤ)-i).toNat,by omega⟩
  let _ := P.cw
  let k := (E.index p i hp).symm j
  have hf := (J.cells p (P.enum.index p k).val).property
  have := hdim hf.1
  omega

theorem exact_level {T : Set X} (hT : faceClosed h T) (ha : T ⊆ R.carrier)
    (l : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n)
    (hl : ∀ s u, post (down b) (l s u) = s)
    (y : ZChain X n) (hy : ∀ s ∈ y.support, flag h s)
    (a : SimpleMaps.Map U L.chains) (hm : L.IsBlockMap P l y E a)
    (i : ℤ) (j : Fin (U.r i)) (k : Fin (L.chains.r i))
    (hn : a.app i (Pi.single j 1) k ≠ 0) :
    degree U i j = firstLevel L n i k := by
  have hi := upper n P E i j
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, (q : ℤ) = i := by
    have hk : k.val < L.rank i := k.isLt
    exact ⟨i.toNat,by by_contra! e; have := L.neg i (by omega); omega⟩
  obtain ⟨p,e⟩ : ∃ p : ℕ, p+q=n := ⟨n-q,by omega⟩
  obtain ⟨r,rfl⟩ := (E.index p q (by omega)).surjective j
  have hc := (L.block_entry P l y E a hm hT ha hl hy e r k hn).1
  change q = n+1 - (common h (L.enum q k).val).card
  omega
end Filtration

section Assembly
variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X} {V : Type} {K : Structures.Complex V}
    {h : Triangulation K X} (L : FlagBasis h b) (n : ℕ)

omit [CWStructure X] in
theorem rank_le (hdim : ∀ {F}, F ∈ K.faces → F.card ≤ n+1)
    {q : ℕ} {s : S X q} (hs : simplex h s) :
    (common h s).card + q ≤ n+1 := by
    obtain ⟨f,hf,hK,he⟩ := hs
    rw [common_eq_first hf (fun t => funext (he t))]
    have H : ∀ i : Fin (q+1), (f 0).card + i.val ≤ (f i).card := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have hh := Finset.card_lt_card (hf (Fin.castSucc_lt_succ (i := i)))
        simp only [Fin.val_castSucc,Fin.val_succ] at *
        omega
    exact (H (Fin.last q)).trans (hdim (hK _).1)

theorem level_bound (hdim : ∀ {F}, F ∈ K.faces → F.card ≤ n+1)
    (i : ℤ) (j : Fin (L.chains.r i)) : i.toNat ≤ firstLevel L n i j := by
  cases i with
  | negSucc i => exact Nat.zero_le _
  | ofNat q =>
    change q ≤ n+1 - (common h (L.enum q j).val).card
    suffices (common h (L.enum q j).val).card + q ≤ n+1 by omega
    exact rank_le n hdim (L.enum q j).property.1

variable (J : Subdivision.Tri X) {R : Subcomplex X} {C U : Chains (Pi1 X b)}
    (P : Model R b C) (E : Dual n C U)

include P E in
theorem faithful_of_injective (L : FlagBasis J.h b)
    (hdim : ∀ {F}, F ∈ J.K.faces → F.card ≤ n+1)
    (a : SimpleMaps.Map U L.chains)
    (hinj : ∀ i, Function.Injective (a.app i))
    (i : ℤ) (j : ℕ) (c : U.V i) (w : L.chains.V (i+1))
    (_hc : Low (degree U i) (j+1) c)
    (hw : Low (firstLevel L n (i+1)) (j+1) w)
    (hd : Low (firstLevel L n i) j (a.app i c - L.chains.d i w)) :
    Low (degree U i) j c := by
  intro k hk
  have hi := lower n P E J hdim i k
  change j ≤ i.toNat at hk
  have h0 : w = 0 := by
    funext r
    apply hw
    exact le_trans (by omega : j+1 ≤ (i+1).toNat) (level_bound L n hdim _ r)
  rw [h0,map_zero,sub_zero] at hd
  have hc0 : c = 0 := by
    apply hinj i
    rw [map_zero]
    exact funext fun r => hd r (hk.trans (level_bound L n hdim _ r))
  rw [hc0]
  rfl

include E in
theorem comparison_of_layers (L : FlagBasis J.h b)
    (hdim : ∀ {F}, F ∈ J.K.faces → F.card ≤ n+1)
    {T : Set X} (hT : faceClosed J.h T) (ha : T ⊆ R.carrier)
    (l : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n)
    (hl : ∀ s u, post (down b) (l s u) = s)
    (y : ZChain X n) (hy : ∀ s ∈ y.support, flag J.h s)
    (a : SimpleMaps.Map U L.chains) (hm : L.IsBlockMap P l y E a)
    (u : Weights U)
    (hint : ∀ i j k, Integral (u i j) (firstWeight L i k) (a.app i (Pi.single j 1) k))
    (hinj : ∀ i, Function.Injective (a.app i))
    (honto : ∀ (i : ℤ) (j : ℕ) (x : L.chains.V (i+1)),
      Low (firstLevel L n (i+1)) (j+1) x → Low (firstLevel L n i) j (L.chains.d i x) →
      ∃ (c : U.V (i+1)) (w : L.chains.V (i+1+1)), Low (degree U (i+1)) (j+1) c ∧
        Low (firstLevel L n (i+1+1)) (j+1) w ∧
        Low (firstLevel L n (i+1)) j (x - a.app (i+1) c - L.chains.d (i+1) w)) :
    SimpleMaps.torsion a 0 := by
  apply FilteredSimpleMap.comparison a (l := degree U) (m := firstLevel L n)
    (u := u) (v := firstWeight L)
  refine ⟨⟨n+1,?_,?_⟩,?_,?_,?_,?_,fun i j k _ => hint i j k,honto,
    faithful_of_injective n J P E L hdim a hinj⟩
  · intro i k
    have := upper n P E i k
    unfold degree
    omega
  · intro i k
    cases i with
    | negSucc i => exact Nat.zero_le _
    | ofNat q => exact Nat.sub_le _ _
  · intro i j k hle
    have := lower n P E J hdim i k
    unfold degree at hle
    omega
  · intro i j k hlt
    exact Classical.byContradiction fun hn => hlt.not_ge (graded_boundary L n hdim i j k hn).1
  · intro i j k hlt
    exact Classical.byContradiction fun hn => hlt.ne (exact_level L n P E hT ha l hl y hy a hm i j k hn)
  · intro i j k he
    by_cases hn : L.chains.d i (Pi.single j 1) k = 0
    · rw [hn]
      exact ⟨0,by simp⟩
    exact (graded_boundary L n hdim i j k hn).2 he

end Assembly

section Orientation
open scoped ContDiff
variable (M : Geometry.Space) (P : SimpleSpec.SmoothPair M (M.model.boundary M))
    {z y : ZChain M M.dim}

theorem dense_interior : Dense (M.model.boundary M)ᶜ := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  let c := chartAt (ModelSpace M.dim M.kind) x
  have hx' : x ∈ c.source := mem_chart_source _ _
  have ho := c.isOpen_inter_preimage_symm hU
  have hne : (c.target ∩ c.symm ⁻¹' U).Nonempty :=
    ⟨c x,c.map_source hx',by simpa only [mem_preimage,c.left_inv hx'] using hx⟩
  obtain ⟨u,hu,hi⟩ := (model_interior_dense M.dim M.kind).inter_open_nonempty _ ho hne
  refine ⟨c.symm u,hu.2,?_⟩
  change ¬ M.model.IsBoundaryPoint (c.symm u)
  rw [← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  have ht := c.map_target hu.1
  apply (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ x) ht).mpr
  refine c.mem_interior_extend_target (I := M.model) (c.map_source ht) ?_
  have hr : range M.model = modelSet M.dim M.kind := by
    ext v
    exact ⟨by rintro ⟨w,rfl⟩; rw [M.inclusion]; exact w.property,
      fun h => ⟨⟨v,h⟩,M.inclusion _⟩⟩
  change M.model (c (c.symm u)) ∈ interior (range M.model)
  rw [hr,M.inclusion,c.right_inv hu.1]
  exact hi

theorem smooth_covers (hz : fundamental (M.model.boundary M) z)
    (hr : relZero (M.model.boundary M) (y-z)) (x : M) :
    ∃ s ∈ y.support, ¬inside (M.model.boundary M) s ∧ x ∈ range (eval s) := by
  let T := y.support.filter fun s => ¬inside (M.model.boundary M) s
  have hc : IsClosed (⋃ s ∈ T, range (eval s)) :=
    T.finite_toSet.isClosed_biUnion fun s _ => (isCompact_range (eval s).continuous).isClosed
  have hsub : (M.model.boundary M)ᶜ ⊆ ⋃ s ∈ T, range (eval s) := by
    intro r h
    obtain ⟨s,hs,hi,he⟩ := meets_interior hz hr r h
    exact mem_iUnion₂.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hi⟩,he⟩
  obtain ⟨s,hs,he⟩ := mem_iUnion₂.mp (closure_minimal hsub hc (dense_interior M x))
  exact ⟨s,(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp hs).2,he⟩

theorem smooth_oriented (hz : fundamental (M.model.boundary M) z)
    (hr : relZero (M.model.boundary M) (y-z))
    (hy : ∀ s ∈ y.support, flag P.h s) : oriented P.h y := by
  have aux (s : S M M.dim) (hs : flag P.h s) :
      s ∈ y.support ∧ ¬inside (M.model.boundary M) s := by
    obtain ⟨t,ht,hi,u,he⟩ := smooth_covers M hz hr (eval s (center M.dim))
    rw [(flag_point_unique P.h hs (hy _ ht) u he.symm).1]
    exact ⟨ht,hi⟩
  exact ⟨fun s => ⟨hy s,fun h => (aux _ h).1⟩,fun s hs =>
    flag_unit P.h (face_closed M P) hz hr hy s (hy _ hs) (aux _ (hy _ hs)).2⟩

universe u
theorem smooth_blocks [CompactSpace M] (hz : fundamental (M.model.boundary M) z)
    (hy : ∀ s ∈ y.support, flag P.h s) (hc : relCycle (M.model.boundary M) y)
    (hr : relZero (M.model.boundary M) (y-z)) (L : LocalSpec.System.{0,u} M) :
    lowerBlocks (n := M.dim) L P.h ∅ ∧ topBlocks L P.h (M.model.boundary M) ∅ y :=
  blocks_of_star P.finite (fun _ he => he.elim) (smooth_star M P hz hy hc hr) L
    (smooth_oriented M P hz hr hy) (fun hs => rank_le M.dim (face_dimension M P) hs)

end Orientation

section Prefix
open P202Specs.AlexanderWhitney
variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X} {V : Type}
    {K : Structures.Complex V} {h : Triangulation K X} {R : Subcomplex X}
    {C U : Chains (Pi1 X b)} {p q n : ℕ} (L : FlagBasis h b)
    (P : Model R b C) (l : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n)
    (hl : ∀ s u, post (down b) (l s u) = s) (y : ZChain X n) (e : p+q=n)
    (k : Fin (L.rank q))

include l hl in
theorem aligned :
    ∃ r : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n,
      (∀ s u, post (down b) (r s u) = s) ∧
      ∀ s u, back e s = (L.enum q k).val → back e (r s u) = L.lift q k := by
  have aux (s : S X n) (u : ¬inside R.carrier s) :
      ∃ t : S (IdSpace b) n, post (down b) t = s ∧
        (back e s = (L.enum q k).val → back e t = L.lift q k) := by
    by_cases he : back e s = (L.enum q k).val
    · have hp : post (down b) (back e (l s u)) = post (down b) (L.lift q k) :=
        (P202.AlexanderWhitney.post_interval (TopCat.ofHom (down b)) (l s u) p q e.le).trans
          ((congrArg (back e) (hl s u)).trans (he.trans (L.projects q k).symm))
      obtain ⟨g,hg⟩ := same_projection hp
      refine ⟨post (shift b g) (l s u),(FlagBasis.shift_down _ _).trans (hl s u),fun _ => ?_⟩
      exact (P202.AlexanderWhitney.post_interval (TopCat.ofHom (shift b g)) (l s u) p q
        e.le).symm.trans hg
    exact ⟨l s u,hl s u,fun h => (he h).elim⟩
  choose r hr hb using aux
  exact ⟨r,hr,hb⟩

def prefixes (r : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n) :
    ZChain (IdSpace b) p :=
  ∑ s ∈ y.support, if u : ¬inside R.carrier s then
    if back e s = (L.enum q k).val then y s • Finsupp.single (front e (r s u)) 1 else 0
    else 0

include hl in
theorem grouped_entry (r : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n)
    (hr : ∀ s u, post (down b) (r s u) = s)
    (hb : ∀ s u, back e s = (L.enum q k).val → back e (r s u) = L.lift q k)
    (E : Dual n C U) (a : SimpleMaps.Map U L.chains) (hm : L.IsBlockMap P l y E a)
    (j : Fin (C.r p)) :
    a.app q (Pi.single (E.index p q (by omega) j) 1) k =
      bar (P.read p (prefixes L y e k r) j) := by
  ext g
  rw [← L.coefficient,hm p q e j,block,prefixes,map_sum,Finset.sum_apply,map_sum,
    MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro s _
  by_cases u : ¬inside R.carrier s
  · rw [dite_eq_left u,dite_eq_left u]
    by_cases he : back e s = (L.enum q k).val
    · have hf := raw_fibre P e j ((hl s u).trans (hr s u).symm)
      rw [raw_single,raw_single,one_smul,one_smul,hb s u he] at hf
      rw [ite_eq_left he,hf,Finsupp.smul_apply,FlagBasis.orbit_coeff,map_smul,
        Pi.smul_apply,map_zsmul,MonoidAlgebra.coeff_smul_apply]
    · rw [ite_eq_right he,map_zero,Pi.zero_apply,map_zero]
      change _ = (0 : ℤ)
      by_contra hn
      have ht := translate_projects _ _ _ (Finsupp.support_smul (Finsupp.mem_support_iff.mpr hn))
      rw [FlagBasis.shift_down,L.projects] at ht
      exact he (((P202.AlexanderWhitney.post_interval (TopCat.ofHom (down b)) (l s u) p q
        e.le).trans (congrArg (back e) (hl s u))).symm.trans ht.symm)
  · simp [u]

open SmoothCapTorsion.Cell

omit [CWStructure X] in
lemma shared_vertex (s : S (IdSpace b) n) :
    tip (front e s) = pt (back e s) := by
  change eval s ((FlagBasis.last p).map (intervalInclusion 0 p n (by omega))) =
    eval s ((base q).map (intervalInclusion p q n e.le))
  unfold FlagBasis.last base
  rw [Convexity.StdSimplex.map_single,Convexity.StdSimplex.map_single]
  congr 2
  apply Fin.ext
  change 0+p = p+0
  omega

variable (r : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n)
    (hr : ∀ s u, post (down b) (r s u) = s)
    (hb : ∀ s u, back e s = (L.enum q k).val → back e (r s u) = L.lift q k)
    (hy : ∀ s ∈ y.support, flag h s)

include hr in
lemma projected_front (s : S X n) (u : ¬inside R.carrier s) :
    projS (front e (r s u)) = front e s :=
  (P202.AlexanderWhitney.post_interval (TopCat.ofHom (down b)) (r s u) 0 p
    (by omega)).trans (congrArg (front e) (hr s u))

lemma prefix_source {t} (ht : t ∈ (prefixes L y e k r).support) :
    ∃ s ∈ y.support, ∃ u, back e s = (L.enum q k).val ∧ front e (r s u) = t := by
  unfold prefixes at ht
  obtain ⟨s,hs,hst⟩ := Finsupp.mem_support_finsetSum _ ht
  split at hst
  next u =>
    split at hst
    next he =>
      exact ⟨s,hs,u,he,(Finset.mem_singleton.mp
        (Finsupp.support_single_subset (Finsupp.support_smul hst))).symm⟩
    simp at hst
  simp at hst

include hr hb hy in
theorem prefix_support {t} (ht : t ∈ (prefixes L y e k r).support) :
    flag h (projS t) ∧ lastFace h (projS t) = common h (L.enum q k).val ∧
      tip t = pt (L.lift q k) := by
  obtain ⟨s,hs,u,he,rfl⟩ := prefix_source L y e k r ht
  rw [projected_front e r hr,shared_vertex,hb s u he]
  have hm := middle_face e (hy _ hs)
  rw [he] at hm
  refine ⟨flag_of_rank (simplex_interval (of_flag (hy _ hs)) 0 p (by omega)) ?_,hm,rfl⟩
  rw [hm,← he,back_rank e (hy _ hs)]

include hr hy in
theorem prefix_coefficient (s : S X n) (hs : s ∈ y.support) (u : ¬inside R.carrier s)
    (he : back e s = (L.enum q k).val) :
    prefixes L y e k r (front e (r s u)) = y s := by
  rw [prefixes,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem s hs]
  · simp [u,he]
  intro v hv hn
  by_cases h : ¬inside R.carrier v
  · by_cases hv' : back e v = (L.enum q k).val
    · have hne : front e (r s u) ≠ front e (r v h) := by
        intro H
        apply hn
        apply split_injective e (hy _ hv) (hy _ hs) _ (hv'.trans he.symm)
        rw [← projected_front e r hr v h,← projected_front e r hr s u,H]
      simp [h,hv',Finsupp.single_apply,hne,hne.symm]
    simp [h,hv']
  simp [h]

include hr in
theorem prefix_unit (hw : oriented h y) {t} (ht : t ∈ (prefixes L y e k r).support) :
    prefixes L y e k r t = 1 ∨ prefixes L y e k r t = -1 := by
  obtain ⟨s,hs,u,he,rfl⟩ := prefix_source L y e k r ht
  rw [prefix_coefficient L y e k r hr (fun v hv => (hw.1 v).mp hv) s hs u he]
  exact hw.2 s hs


lemma cap_value (a : Test X p) (t : S X q) :
    (cap (trivialSystem X ℤ) e a y t : ℤ) =
      ∑ s ∈ y.support, if back e s = t then y s • (a (front e s) : ℤ) else 0 := by
  let I := trivialSystem X ℤ
  let D := DirectSum.component ℤ (S X q) (fun i => I.F (pt i)) t
  change D (∑ s ∈ y.support, y s • term I e a s) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_zsmul]
  by_cases h : back e s = t
  · subst t
    rw [ite_eq_left rfl]
    exact congrArg (fun x : I.F (pt (back e s)) => y s • x)
      (DirectSum.of_eq_same (β := fun i : S X q => I.F (pt i)) (back e s) _)
  rw [ite_eq_right h,show D (term I e a s) = 0 from DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),smul_zero]

lemma cap_test {T : Set X} (hw : oriented h y) (hc : relCycle T y)
    (ep : p+1+q=n) (a : Test X p)
    (ha : ∀ t, simplex h t → (lastFace h t).card = p+1 → a t = 0)
    (t : S X q) (ht : ¬inside T t) :
    (∑ s ∈ y.support, if back ep s = t then
      y s • (δ (trivialSystem X ℤ) a (front ep s) : ℤ) else 0) = 0 := by
  let I := trivialSystem X ℤ
  have he : p+(q+1)=n := by omega
  have H := flag_incidence I (A := ∅) (B := T) (.inr Subset.rfl) he a
    (fun _ _ hi => (hi (base _)).elim) hw hc t ht
  rw [cap_vanishes I h he hw a ha,map_zero,zero_sub,DFinsupp.neg_apply,
    DFinsupp.smul_apply,neg_eq_zero] at H
  rw [← cap_value y ep]
  change (-1 : ℤ)^(p+1) * (show ℤ from cap I ep (δ I a) y t) = 0 at H
  exact (mul_eq_zero.mp H).resolve_left (by norm_num)

include hr in
lemma prefix_test_zero (hw : oriented h y) (hc : relCycle R.carrier y)
    (ht : ¬inside R.carrier (L.enum q k).val)
    {m : ℕ} (ep : m+1+q=n)
    (hback : ∀ s u, back ep s = (L.enum q k).val → back ep (r s u) = L.lift q k)
    (a : Test X m)
    (ha : ∀ t, common h (L.enum q k).val ∉ nodes h t → a t = 0)
    (hf : (common h (L.enum q k).val).card = m+2) :
    value (sheet (pt (L.lift q k)) a)
      (integralD _ m (prefixes L y ep k r)) = 0 := by
  have hz := cap_test y hw hc ep a (by
    intro t hs hcard
    apply ha
    intro hm
    have := Finset.card_le_card (node_data hs hm).2.2
    omega) _ ht
  rw [delta_pair,prefixes,map_sum,← hz]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases he : back ep s = (L.enum q k).val
  · have hu : ¬inside R.carrier s := by
      intro hi
      apply ht
      rw [← he]
      exact fun x => hi (affine (intervalInclusion (m+1) q n ep.le) x)
    rw [dite_eq_left hu,ite_eq_left he,ite_eq_left he,map_zsmul]
    let w := front ep (r s hu)
    have hp : projS w = front ep s := projected_front ep r hr s hu
    have hm : lastFace h (projS w) = common h (L.enum q k).val := by
      rw [hp,middle_face ep ((hw.1 s).mp hs),he]
    have ht' : tip w = pt (L.lift q k) := by
      unfold w
      rw [shared_vertex,hback s hu he]
    have hs' : simplex h (projS w) := (by rw [hp]; exact
      ((FlagComparison.closure h).2 ep s ((hw.1 s).mp hs)).1)
    have H := sheet_delta (pt (L.lift q k)) a ha hs' (by rw [hm])
    rw [ite_eq_left ⟨ht',hm⟩,hp] at H
    exact congrArg (fun x : ℤ => y s • x) ((value_one _ w).trans H)
  simp [he]

include hr hb in
theorem prefix_layer (hw : oriented h y) (hc : relCycle R.carrier y)
    (ht : ¬inside R.carrier (L.enum q k).val) :
    Layer h p (prefixes L y e k r) := by
  have hs := fun t (ht : t ∈ (prefixes L y e k r).support) =>
    prefix_support L y e k r hr hb (fun v hv => (hw.1 v).mp hv) ht
  have ho : Over h (p+1) (prefixes L y e k r) :=
    fun t ht => ⟨of_flag (hs t ht).1,(flag_card (hs t ht).1).le⟩
  cases p with
  | zero => exact ho
  | succ m =>
    refine ⟨ho,?_⟩
    intro t ht'
    obtain ⟨s,hs',i,hi⟩ := face_of_boundary ht'
    obtain ⟨hf,hm,hp⟩ := hs s hs'
    have H := proj_face (of_flag hf) i
    rw [hi] at H
    refine ⟨H.1,?_⟩
    by_contra! hlt
    have hcard := flag_card hf
    have he := Finset.eq_of_subset_of_card_le H.2 (by omega)
    have htip := tips_eq (of_flag hf) i (by rw [hi,he])
    rw [hi,hp] at htip
    let a : Test X m := fun v => if v = projS t then (1 : ℤ) else 0
    have ha : ∀ v, common h (L.enum q k).val ∉ nodes h v → a v = 0 := by
      intro v hv
      apply ite_eq_right
      rintro rfl
      exact hv (by rw [← hm,← he]; exact last_node _ _)
    have hz := prefix_test_zero L y k r hr hw hc ht e hb a ha (hm ▸ hcard)
    let z := integralD _ m (prefixes L y e k r)
    have hv : value (sheet (pt (L.lift q k)) a) z = z t := by
      conv => lhs; rw [basis_expansion z,map_sum]
      rw [Finset.sum_eq_single_of_mem t ht']
      · rw [map_zsmul,value_one]
        simp [sheet,a,htip]
      intro v _ hv
      rw [map_zsmul,value_one]
      by_cases hh : tip v = pt (L.lift q k)
      · have hn : projS v ≠ projS t := fun H => hv (tip_inj H (hh.trans htip.symm))
        simp [sheet,a,hn]
      simp [sheet,hh]
    exact Finsupp.mem_support_iff.mp ht' (hv.symm.trans hz)

end Prefix

section Cellular
open SmoothCapTorsion.Cell FlagBasis
variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X}
    {R : Subcomplex X} {C U : Chains (Pi1 X b)} {p q n : ℕ}
    (J : Subdivision.Tri X) (L : FlagBasis J.h b) (P : Model R b C)

lemma shifted_layer (g : Pi1 X b) {z : ZChain (IdSpace b) p} (hz : Layer J.h p z) :
    Layer J.h p (pushL (shift b g) p z) := by
  have aux {m d} {w : ZChain (IdSpace b) d} (hw : Over J.h m w) :
      Over J.h m (pushL (shift b g) d w) := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := push_source _ ht
    unfold projS
    rw [shift_down]
    exact hw s hs
  cases p with
  | zero => exact aux hz
  | succ p =>
    refine ⟨aux hz.1,?_⟩
    rw [push_boundary]
    exact aux hz.2

lemma shift_coeff (g : Pi1 X b) (z : ZChain (IdSpace b) p) (s : S (IdSpace b) p) :
    pushL (shift b g) p z (post (shift b g) s) = z s := by
  have hinj : Function.Injective (fun t : S (IdSpace b) p => post (shift b g) t) := by
    intro t u e
    apply (simplexEquiv _ _).injective
    apply ContinuousMap.ext
    intro v
    have he : DeckSpec.move g (eval t v) = DeckSpec.move g (eval u v) :=
      congrArg (fun a : S (IdSpace b) p => eval a v) e
    have H := congrArg (DeckSpec.move g⁻¹) he
    rw [← DeckChains.move_mul,← DeckChains.move_mul,inv_mul_cancel,
      DeckChains.move_one,DeckChains.move_one] at H
    exact H
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy]
  | single t m =>
    rw [push_single,Finsupp.single_apply,Finsupp.single_apply]
    simp only [hinj.eq_iff]

/-- The unit and the change of sheet for a lifted relative disk cycle. -/
theorem sheet_read (i : Fin (C.r p)) {z : ZChain (IdSpace b) p} (hz : Layer J.h p z)
    {t : S (IdSpace b) p} (ht : t ∈ z.support) (hu : z t = 1 ∨ z t = -1)
    (hp : ∀ s ∈ z.support, tip s = tip t)
    (hi : letI := P.cw
          (J.cells p (P.enum.index p i).val).val = lastFace J.h (projS t)) :
    ∃ g : Pi1 X b, DeckSpec.move g (tip t) = anchor J L P p i ∧
      (LocalSpec.unitG b g • P.read p z = Pi.single i 1 ∨
       LocalSpec.unitG b g • P.read p z = -Pi.single i 1) := by
  let _ := P.cw
  let x := anchor J L P p i
  have he : down b (tip t) = down b x :=
    ((section_tip J L P p i).choose_spec.2 t (hz.full ht) hi).symm
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive (tip t).val.2 x.val.2
    ((tip t).property.symm.trans (he.trans x.property))
  have hm : DeckSpec.move g (tip t) = x := Subtype.ext (Prod.ext he hg)
  refine ⟨g,hm,?_⟩
  let s := post (shift b g) t
  have hs : flag J.h (projS s) := by
    unfold s projS
    rw [shift_down]
    exact hz.full ht
  have hy : ∀ u ∈ (pushL (shift b g) p z).support, tip u = x := by
    intro u hu'
    obtain ⟨v,hv,rfl⟩ := push_source _ hu'
    exact (congrArg (DeckSpec.move g) (hp v hv)).trans hm
  have H := read_layer J L P i (shifted_layer J g hz) hy hs hm
  unfold s at H
  rw [shift_coeff,show P.read p (pushL (shift b g) p z) = _ from deck_read P g z] at H
  rcases hu with hu|hu
  · simpa only [hu,one_smul] using H
  · simpa only [hu,neg_one_smul,neg_neg] using H.symm

lemma retained_index {t : S (IdSpace b) p} (ht : flag J.h (projS t))
    (hx : down b (tip t) ∉ R.carrier) :
    letI := P.cw
    ∃ i, (J.cells p (P.enum.index p i).val).val = lastFace J.h (projS t) := by
  let _ := P.cw
  let F := lastFace J.h (projS t)
  have hs := of_flag ht
  have hn := (node_data hs (last_node _ _)).2.1
  obtain ⟨c,hc⟩ := (J.cells p).surjective ⟨F,lastFace_mem hs,flag_card ht⟩
  have e : (J.cells p c).val = F := congrArg Subtype.val hc
  have ho : down b (tip t) ∈ openCell X p c := by
    rw [J.interiors]
    have he : (J.h.symm (down b (tip t))).val = bary F := last_coords hs
    exact ⟨by rw [he,e]; exact bary_mem hn,fun v hv => by rw [he]; exact bary_pos (e ▸ hv)⟩
  have hr : c ∉ R.cells p := fun hm => hx (mem_iUnion₂.mpr ⟨p,⟨c,hm⟩,ho⟩)
  obtain ⟨i,hi⟩ := (P.enum.index p).surjective ⟨c,hr⟩
  exact ⟨i,by rw [hi]; exact e⟩


lemma unit_column {g : Pi1 X b} {v : C.V p} {i : Fin (C.r p)}
    (H : LocalSpec.unitG b g • v = Pi.single i 1 ∨ LocalSpec.unitG b g • v = -Pi.single i 1) :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ ∀ j, bar (v j) =
      if i = j then MonoidAlgebra.single g m else 0 := by
  obtain ⟨m,hm,he⟩ : ∃ m : ℤ, (m = 1 ∨ m = -1) ∧
      LocalSpec.unitG b g • v = m • (Pi.single i 1 : C.V p) := by
    rcases H with H|H
    · exact ⟨1,.inl rfl,by rw [one_smul,H]⟩
    · exact ⟨-1,.inr rfl,by rw [neg_one_smul,H]⟩
  refine ⟨m,hm,fun j => ?_⟩
  have h := congrFun he j
  rw [Pi.smul_apply,smul_eq_mul,Pi.smul_apply] at h
  have eq : v j = LocalSpec.unitG b g⁻¹ * (m • (Pi.single i 1 : C.V p) j) := by
    rw [← h,← mul_assoc]
    simp [LocalSpec.unitG,MonoidAlgebra.single_mul_single]
    rw [← MonoidAlgebra.one_def,one_mul]
  rw [eq]
  by_cases hij : i = j
  · subst j
    rw [Pi.single_eq_same,ite_eq_left rfl,mul_smul_comm,mul_one,map_zsmul,
      LocalSpec.unitG,DeckChains.bar_single,inv_inv]
    simp
  simp [hij,Ne.symm hij]

def sourceWeight (E : Dual n C U) : Weights U
  | .ofNat q, j => if hq : q ≤ n then
      cellWeight J L P (n-q) ((E.index (n-q : ℕ) q (by omega)).symm j)
    else (1,1)
  | .negSucc _, _ => (1,1)

lemma source_apply (E : Dual n C U) (e : p+q=n) (i : Fin (C.r p)) :
    sourceWeight J L P E q (E.index p q (by omega) i) = cellWeight J L P p i := by
  have aux (r : ℕ) (hr : r+q=n) :
      cellWeight J L P r ((E.index r q (by omega)).symm (E.index p q (by omega) i)) =
        cellWeight J L P p i := by
    have : r = p := by omega
    subst r
    rw [Equiv.symm_apply_apply]
  simp only [sourceWeight,dite_eq_left (show q ≤ n by omega)]
  exact aux (n-q) (by omega)

variable (l : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n)
    (hl : ∀ s u, post (down b) (l s u) = s) (y : ZChain X n)
    (hw : oriented J.h y) (hc : relCycle R.carrier y)
    (E : Dual n C U) (a : SimpleMaps.Map U L.chains) (hm : L.IsBlockMap P l y E a)

include hl hw hc hm in
theorem signed_column (e : p+q=n) (k : Fin (L.rank q))
    (hk : down b (pt (L.lift q k)) ∉ R.carrier)
    (j : Fin (C.r p)) (hn : a.app q (Pi.single (E.index p q (by omega) j) 1) k ≠ 0) :
    ∃ (g : Pi1 X b) (m : ℤ), (m = 1 ∨ m = -1) ∧
      DeckSpec.move g (pt (L.lift q k)) = anchor J L P p j ∧
      ∀ i, a.app q (Pi.single (E.index p q (by omega) i) 1) k =
        if j = i then MonoidAlgebra.single g m else 0 := by
  obtain ⟨r,hr,hb⟩ := aligned L l hl e k
  have hcol := grouped_entry L P l hl y e k r hr hb E a hm
  have ht : ¬inside R.carrier (L.enum q k).val := by
    intro hi
    apply hk
    unfold pt
    rw [L.lift_eval]
    exact hi _
  let z := prefixes L y e k r
  have hz : z ≠ 0 := by
    intro he
    apply hn
    rw [hcol,show prefixes L y e k r = 0 from he,map_zero,Pi.zero_apply,map_zero]
  obtain ⟨t,hz'⟩ := Finsupp.support_nonempty_iff.mpr hz
  have hs := fun s (h : s ∈ z.support) =>
    prefix_support L y e k r hr hb (fun v hv => (hw.1 v).mp hv) h
  have he := (hs t hz').2.2
  let _ := P.cw
  obtain ⟨i,hi⟩ := retained_index J P (hs t hz').1 (by rw [he]; exact hk)
  obtain ⟨g,hg,hg'⟩ := sheet_read J L P i (prefix_layer L y e k r hr hb hw hc ht) hz'
    (prefix_unit L y e k r hr hw hz') (fun s h => (hs s h).2.2.trans he.symm) hi
  obtain ⟨m,hm',heq⟩ := unit_column hg'
  have hij : i = j := by
    by_contra h
    apply hn
    rw [hcol,heq,ite_eq_right h]
  subst i
  rw [he] at hg
  exact ⟨g,m,hm',hg,fun i => (hcol i).trans (heq i)⟩

include hl hw hc hm in
theorem map_integral {T : Set X} (hT : faceClosed J.h T)
    (ha : R.carrier = T ∪ (connectedComponent b)ᶜ)
    (i : ℤ) (j : Fin (U.r i)) (k : Fin (L.rank i)) :
    Integral (sourceWeight J L P E i j) (firstWeight L i k) (a.app i (Pi.single j 1) k) := by
  have hi := upper n P E i j
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, (q : ℤ) = i := by
    have hk : k.val < L.rank i := k.isLt
    exact ⟨i.toNat,by by_contra! e; have := L.neg i (by omega); omega⟩
  obtain ⟨p,e⟩ : ∃ p : ℕ, p+q=n := ⟨n-q,by omega⟩
  obtain ⟨j,rfl⟩ := (E.index p q (by omega)).surjective j
  rw [source_apply J L P E e]
  by_cases hn : a.app q (Pi.single (E.index p q (by omega) j) 1) k = 0
  · rw [hn]
    exact ⟨0,by simp⟩
  have hs : T ⊆ R.carrier := by rw [ha]; exact subset_union_left
  have ht := (L.block_entry P l y E a hm hT hs hl (fun v hv => (hw.1 v).mp hv) e j k hn).2
  let x := pt (L.lift q k)
  have hx : down b x ∉ R.carrier := by
    rw [ha]
    rintro (h|h)
    · unfold x pt at h
      rw [L.lift_eval] at h
      exact ht _ h
    apply h
    have hj : Joined b (down b x) := by
      have he : down b x = SubgroupCover.endpoint ⊥ x.val.2 := x.property
      rw [he]
      exact ⟨(Quotient.out x.val.2.2).out⟩
    let := JointTopology.CWTopology.localPaths X
    rw [← pathComponent_eq_connectedComponent,mem_pathComponent_iff]
    exact hj
  obtain ⟨g,m,_,hg,he⟩ := signed_column J L P l hl y hw hc E a hm e k hx j hn
  refine ⟨MonoidAlgebra.single () m,?_⟩
  have hv : MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* Pi1 X b)
      (MonoidAlgebra.single () m) = MonoidAlgebra.single 1 m :=
    MonoidAlgebra.mapDomain_single (f := ⇑(1 : Unit →* Pi1 X b))
  rw [hv,he,ite_eq_left rfl]
  change MonoidAlgebra.single (adjust (anchor J L P p j)) (1 : ℤ) * _ =
    _ * MonoidAlgebra.single (adjust x) (1 : ℤ)
  rw [← hg,MonoidAlgebra.single_mul_single,adjust_move,MonoidAlgebra.single_mul_single]
  simp [x]

def Pure (n : ℕ) :=
  ∀ F ∈ J.K.faces, F.Nonempty → ∃ H ∈ J.K.faces, F ⊆ H ∧ H.card = n+1

lemma tail_exists (pureK : Pure J n) (hdim : ∀ {F}, F ∈ J.K.faces → F.card ≤ n+1)
    (e : p+q=n) (i : Fin (C.r p)) :
    letI := P.cw
    ∃ s : S X n, flag J.h s ∧
      (J.cells p (P.enum.index p i).val).val = common J.h (back e s) ∧
      pt (back e s) ∉ R.carrier := by
  let _ := P.cw
  let c := P.enum.index p i
  let F := (J.cells p c.val).val
  have hf : F ∈ J.K.faces ∧ F.card = p+1 := (J.cells p c.val).property
  have hn : F.Nonempty := Finset.card_pos.mp (by rw [hf.2]; omega)
  obtain ⟨u,hu,he⟩ := exists_prefix J.h F hf.1 hf.2
  have ht := of_flag hu
  obtain ⟨H,hH,hsub,hcard⟩ := pureK F hf.1 hn
  obtain ⟨T,hT,hc,hG,hL⟩ := extend_nodes hsub ((nodes_card ht).trans hf.2.symm)
    (fun G hg => he ▸ (node_data ht hg).2) (fun _ hg _ hr => nodes_linear ht hg hr)
  obtain ⟨s,hs,hes⟩ := realize_nodes J.h T (hc.trans hcard)
    (fun G hg => ⟨J.K.down hH (hG _ hg).2,(hG G hg).1⟩) hL
  have hflag := flag_of_rank hs (hdim (lastFace_mem hs))
  have hm : F = common J.h (back e s) := by
    rw [← middle_face e hflag,prefix_eq e hu hs (by rw [hes]; exact hT),he]
  refine ⟨s,hflag,hm,?_⟩
  have ho : pt (back e s) ∈ openCell X p c.val := by
    rw [J.interiors]
    have hx : (J.h.symm (pt (back e s))).val = bary F :=
      (first_coords (simplex_interval hs p q e.le)).trans (congrArg bary hm.symm)
    exact ⟨by rw [hx]; exact bary_mem hn,fun v hv => by rw [hx]; exact bary_pos hv⟩
  intro ha
  obtain ⟨m,d,hd⟩ := mem_iUnion₂.mp ha
  have eq : (⟨p,c.val⟩ : Σ k, P202.Cellular.Cell X k) = ⟨m,d.val⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ ho hd
  apply c.property
  exact (congrArg (fun w : Σ k, P202.Cellular.Cell X k => w.2 ∈ R.cells w.1) eq).mpr d.property

include hl hw hc hm in
theorem pivot (pureK : Pure J n) (hdim : ∀ {F}, F ∈ J.K.faces → F.card ≤ n+1)
    (e : p+q=n) (i : Fin (C.r p)) :
    letI := P.cw
    ∃ k : Fin (L.rank q), (J.cells p (P.enum.index p i).val).val = common J.h (L.enum q k).val ∧
      pt (L.enum q k).val ∉ R.carrier ∧ (∃ s ∈ y.support, back e s = (L.enum q k).val) ∧
      ∃ (g : Pi1 X b) (m : ℤ), (m = 1 ∨ m = -1) ∧
      ∀ j, a.app q (Pi.single (E.index p q (by omega) j) 1) k =
        if i = j then MonoidAlgebra.single g m else 0 := by
  let _ := P.cw
  obtain ⟨s,hs,hf,hx⟩ := tail_exists J P pureK hdim e i
  have hu : ¬inside R.carrier s :=
    fun hi => hx (hi (affine (P202Specs.AlexanderWhitney.intervalInclusion p q n e.le) (base q)))
  have hp : post (down b) (back e (l s hu)) = back e s :=
    (P202.AlexanderWhitney.post_interval (TopCat.ofHom (down b)) (l s hu) p q e.le).trans
      (congrArg (back e) (hl s hu))
  obtain ⟨k,hk⟩ := (L.enum q).surjective
    ⟨back e s,simplex_interval (of_flag hs) p q e.le,_,hp⟩
  have he : back e s = (L.enum q k).val := (congrArg Subtype.val hk).symm
  have ht : ¬inside R.carrier (L.enum q k).val := by
    rw [← he]
    exact fun hi => hx (hi _)
  obtain ⟨r,hr,hb⟩ := aligned L l hl e k
  have hs' := (hw.1 s).mpr hs
  let t := front e (r s hu)
  have hmem : t ∈ (prefixes L y e k r).support := by
    rw [Finsupp.mem_support_iff]
    unfold t
    rw [prefix_coefficient L y e k r hr (fun v hv => (hw.1 v).mp hv) s hs' hu he]
    exact Finsupp.mem_support_iff.mp hs'
  have H := fun v (hv : v ∈ (prefixes L y e k r).support) =>
    prefix_support L y e k r hr hb (fun w hw' => (hw.1 w).mp hw') hv
  obtain ⟨g,_,hg⟩ := sheet_read J L P i (prefix_layer L y e k r hr hb hw hc ht) hmem
    (prefix_unit L y e k r hr hw hmem)
    (fun v hv => (H v hv).2.2.trans (H t hmem).2.2.symm)
    (hf.trans ((congrArg (common J.h) he).trans (H t hmem).2.1.symm))
  obtain ⟨m,hm',heq⟩ := unit_column hg
  exact ⟨k,hf.trans (congrArg (common J.h) he),he ▸ hx,⟨s,hs',he⟩,g,m,hm',fun j => (grouped_entry L P l hl y e k r hr hb E a hm j).trans (heq j)⟩

include hl hw hc hm in
theorem injective (pureK : Pure J n) (hdim : ∀ {F}, F ∈ J.K.faces → F.card ≤ n+1)
    (i : ℤ) : Function.Injective (a.app i) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  funext j
  have hi := upper n P E i j
  have hi' := lower n P E J hdim i j
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, (q : ℤ) = i := ⟨i.toNat,by omega⟩
  obtain ⟨p,e⟩ : ∃ p : ℕ, p+q=n := ⟨n-q,by omega⟩
  let σ := E.index p q (by omega)
  obtain ⟨j,rfl⟩ := σ.surjective j
  obtain ⟨k,_,_,_,g,m,hm',hk⟩ := pivot J L P l hl y hw hc E a hm pureK hdim e j
  have he := congrFun hx k
  rw [FlagBasis.row_sum x,map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem
    (σ j) (Finset.mem_univ _)] at he
  · rw [map_smul,Pi.smul_apply,smul_eq_mul,hk,ite_eq_left rfl,Pi.zero_apply] at he
    have H := congrArg (fun v => v * MonoidAlgebra.single g⁻¹ m) he
    rw [mul_assoc,MonoidAlgebra.single_mul_single,mul_inv_cancel,
      show m*m=1 by rcases hm' with rfl|rfl <;> norm_num,
      ← MonoidAlgebra.one_def,mul_one,zero_mul] at H
    exact H
  intro u _ hu
  obtain ⟨v,rfl⟩ := σ.surjective u
  have hv : j ≠ v := fun h => hu (congrArg σ h.symm)
  rw [map_smul,Pi.smul_apply,hk,ite_eq_right hv,smul_zero]

end Cellular

section Reduction
variable (M : Geometry.Space) [CompactSpace M]
    (P : SimpleSpec.SmoothPair M (M.model.boundary M))
    {z y : ZChain M M.dim}

abbrev tri : letI := P.cw; Subdivision.Tri M :=
  letI := P.cw
  ⟨P.V,P.K,P.finite,P.h,P.cells,P.interiors⟩

theorem pure_smooth (hz : fundamental (M.model.boundary M) z)
    (hy : ∀ s ∈ y.support, flag P.h s) (hr : relZero (M.model.boundary M) (y-z)) :
    letI := P.cw
    Pure (tri M P) M.dim := by
  letI := P.cw
  intro F hF hn
  let x : ↥(realization P.K) := ⟨bary F,mem_iUnion₂.mpr ⟨F,hF,bary_mem hn⟩⟩
  obtain ⟨s,hs,_,u,hu⟩ := smooth_covers M hz hr (P.h x)
  have hf := hy s hs
  refine ⟨lastFace P.h s,lastFace_mem (of_flag hf),?_,flag_card hf⟩
  intro v hv
  by_contra hne
  have H := coords_zero (of_flag hf) hne u
  rw [hu,P.h.symm_apply_apply] at H
  exact (bary_pos hv).ne' H

end Reduction

def onto {X : Type} [TopologicalSpace X] [CWStructure X] {b : X}
    {V : Type} {K : Structures.Complex V} {h : Triangulation K X}
    {U : Chains (Pi1 X b)} (L : FlagBasis h b) (n : ℕ) (a : SimpleMaps.Map U L.chains) :=
  ∀ (i : ℤ) (j : ℕ) (x : L.chains.V (i+1)),
    Low (firstLevel L n (i+1)) (j+1) x → Low (firstLevel L n i) j (L.chains.d i x) →
    ∃ (c : U.V (i+1)) (w : L.chains.V (i+1+1)), Low (degree U (i+1)) (j+1) c ∧
      Low (firstLevel L n (i+1+1)) (j+1) w ∧
      Low (firstLevel L n (i+1)) j (x - a.app (i+1) c - L.chains.d (i+1) w)

def remaining : Prop :=
  ∀ (M : Geometry.Space) [CompactSpace M] (P : SimpleSpec.SmoothPair M (M.model.boundary M)),
    letI := P.cw
    ∀ z y : ZChain M M.dim, fundamental (M.model.boundary M) z →
    oriented P.h y → relCycle (M.model.boundary M) y → relZero (M.model.boundary M) (y-z) →
    ∀ (b : M) (R : Subcomplex M), R.carrier = M.model.boundary M ∪ (connectedComponent b)ᶜ →
    ∀ (C U : Chains (Pi1 M b)) (Q : Model R b C) (E : Dual M.dim C U)
      (L : FlagBasis P.h b) (l : ∀ s : S M M.dim, ¬inside R.carrier s → S (IdSpace b) M.dim)
      (a : SimpleMaps.Map U L.chains),
      (∀ s u, post (down b) (l s u) = s) → L.IsBlockMap Q l y E a → onto L M.dim a

theorem reduce_to_onto (H : remaining) : CapDualBlocksSpec.statement := by
  intro M _ P
  letI := P.cw
  intro z hz b R ha C U Q E Y y l a hy hc hr _ hl hm
  obtain ⟨L,rfl⟩ := presentation_eq Y
  change L.IsBlockMap Q l y E a at hm
  rw [P.carrier] at ha
  have hw := smooth_oriented M P hz hr hy
  have hcy := relCycle_le (show M.model.boundary M ⊆ R.carrier by
    rw [ha]; exact subset_union_left) hc
  have ht := face_closed M P
  have hd : ∀ {F}, F ∈ P.K.faces → F.card ≤ M.dim+1 := face_dimension M P
  let J := tri M P
  refine comparison_of_layers M.dim J Q E L hd ht (by rw [ha]; exact subset_union_left)
    l hl y hy a hm (sourceWeight J L Q E) ?_ ?_ ?_
  · exact map_integral J L Q l hl y hw hcy E a hm ht ha
  · exact injective J L Q l hl y hw hcy E a hm (pure_smooth M P hz hy hr) hd
  exact H M P z.val y hz hw hc hr b R ha C U Q E L l a hl hm

end IndexGeometry.TOP08.CapDualBlocks

namespace IndexGeometry.TOP08.CapDualBlocks
open Classical Set DualCells Structures FlagComparison FlagCap SmoothCapTorsion FlagBasis
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open JointTopology.Homotopy FilteredSimpleMap P202Specs.SingularChains
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X}
  {q n p r : ℕ} (L : FlagBasis h b)
abbrev Coeff (b : X) := RingOf (Pi1 X b)
abbrev system (b : X) := trivialSystem X (Coeff b)
abbrev Flags (b : X) (q : ℕ) := Cn (system b) q
abbrev row (q : ℕ) (k : Fin (L.rank q)) := (L.enum q k).val
abbrev size (q : ℕ) (k : Fin (L.rank q)) := (common h (row L q k)).card
abbrev adj (q : ℕ) (k : Fin (L.rank q)) := adjust (pt (L.lift q k))
abbrev unit {b : X} (g : Pi1 X b) := LocalSpec.unitG b g

lemma units (g h : Pi1 X b) : unit g * unit h = unit (g*h) := by
  simp [unit,LocalSpec.unitG,MonoidAlgebra.single_mul_single]

lemma cancel_units (x : Coeff b) (g : Pi1 X b) : x * unit g * unit g⁻¹ = x := by
  rw [mul_assoc,units,mul_inv_cancel]
  change x * (1 : Coeff b) = _
  rw [mul_one]

def flatten (q : ℕ) (x : L.Vec q) : Flags b q :=
  ∑ k, incl (system b) (row L q k) (x k * unit (adj L q k)⁻¹)

def backRows (q : ℕ) (y : Flags b q) : L.Vec q :=
  fun k => (show Coeff b from y (row L q k)) * unit (adj L q k)

lemma flatten_at (x : L.Vec q) (k : Fin (L.rank q)) :
    flatten L q x (row L q k) = x k * unit (adj L q k)⁻¹ := by
  rw [flatten,DFinsupp.finsetSum_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · exact DirectSum.of_eq_same (β := fun t : S X q => (system b).F (pt t)) _ _
  intro j _ hj
  exact DirectSum.of_eq_of_ne _ _ _ (fun he => hj ((L.enum q).injective (Subtype.ext he.symm)))

lemma flatten_off (x : L.Vec q) {t : S X q} (ht : ∀ k, row L q k ≠ t) :
    flatten L q x t = 0 := by
  rw [flatten,DFinsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => DirectSum.of_eq_of_ne _ _ _ (Ne.symm (ht i))

lemma flatten_chains (x : L.Vec q) : FlagComparison.chains h (flatten L q x) := by
  intro t ht
  exact flatten_off L x fun k he => ht (he ▸ (L.enum q k).property.1)

def above (q r : ℕ) (x : L.Vec q) := ∀ k, size L q k < r → x k = 0

lemma flatten_above {x : L.Vec q} (hx : above L q r x) :
    filtered (system b) h ∅ r (flatten L q x) := by
  intro t _ ht
  by_cases he : ∃ k, row L q k = t
  · obtain ⟨k,rfl⟩ := he
    rw [flatten_at,hx k ht,zero_mul]
  exact flatten_off L x (not_exists.mp he)

lemma back_above {y : Flags b q} (hy : filtered (system b) h ∅ r y) :
    above L q r (backRows L q y) := by
  intro k hk
  unfold backRows
  rw [hy _ (fun hi => (hi (base _)).elim) hk,zero_mul]

lemma incident_adjust (j : Fin (L.rank (↑(q+1 : ℕ)))) (k : Fin (L.rank q))
    (i : Fin (q+2)) (hi : face i (row L (q+1) j) = row L q k)
    (he : size L (q+1) j = size L q k) :
    L.diff q (Pi.single j 1) k * unit (adj L q k)⁻¹ =
      ((-1 : ℤ)^i.val) • unit (adj L (q+1) j)⁻¹ := by
  obtain ⟨g,hg,hd⟩ := L.signed_incidence q j k i hi
  have hs := common_face h (row L (q+1) j) i
  rw [hi] at hs
  have hc := Finset.eq_of_subset_of_card_le hs he.ge
  have hp : pt (row L (q+1) j) = pt (row L q k) := by
    apply h.symm.injective
    apply Subtype.ext
    unfold pt row
    rw [first_coords (L.enum _ j).property.1,first_coords (L.enum _ k).property.1,hc]
  have hx : base (q+1) = faceInclusion i (base q) := by
    apply simplex_inj (L.enum (q+1) j).property.1
    exact hp.trans (congrArg pt hi.symm)
  have hm : DeckSpec.move g (pt (L.lift q k)) = pt (L.lift (q+1) j) := by
    change _ = eval _ (base (q+1))
    rw [hx]
    exact congrArg pt hg
  have ha : adj L (q+1) j * g = adj L q k := by
    unfold adj
    rw [← hm,adjust_move]
  rw [hd,← ha,mul_inv_rev,unit,LocalSpec.unitG] <;>
    simp [unit,LocalSpec.unitG,MonoidAlgebra.single_mul_single]


lemma d_off {s : S X (q+1)} {t : S X q} (x : Coeff b)
    (hne : ∀ i, face i s ≠ t) :
    d (system b) q (incl (system b) s x) t = 0 := by
  rw [d_incl,DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold incl LocalSpec.insertCoeff
  rw [DFinsupp.smul_apply,DirectSum.lof_eq_of,DirectSum.of_eq_of_ne _ _ _ (Ne.symm (hne i)),smul_zero]

lemma d_at {s : S X (q+1)} (hs : simplex h s) (x : Coeff b) (i : Fin (q+2)) :
    d (system b) q (incl (system b) s x) (face i s) = ((-1 : ℤ)^i.val) • x := by
  rw [d_incl,DFinsupp.finsetSum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · unfold incl LocalSpec.insertCoeff
    rw [DFinsupp.smul_apply,DirectSum.lof_eq_of,DirectSum.of_eq_same]
    rfl
  intro j _ hj
  have hn : face i s ≠ face j s := fun eq => hj (face_injective hs eq.symm)
  unfold incl LocalSpec.insertCoeff
  rw [DFinsupp.smul_apply,DirectSum.lof_eq_of,DirectSum.of_eq_of_ne _ _ _ hn,smul_zero]

lemma flatten_diff {x : L.Vec (↑(q+1 : ℕ))} (hx : above L (q+1) r x)
    (k : Fin (L.rank q)) (hk : size L q k ≤ r) :
    d (system b) q (flatten L (q+1) x) (row L q k) =
      L.diff q x k * unit (adj L q k)⁻¹ := by
  conv => rhs; rw [row_sum x,map_sum,Finset.sum_apply,Finset.sum_mul]
  rw [flatten,map_sum,DFinsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  by_cases hi : ∃ i, face i (row L (q+1) j) = row L q k
  · obtain ⟨i,hi⟩ := hi
    by_cases he : size L (q+1) j < r
    · rw [hx j he,zero_mul,map_zero,map_zero,DFinsupp.zero_apply,zero_mul]
    have hs := common_face h (row L (q+1) j) i
    rw [hi] at hs
    have hc : size L (q+1) j ≤ size L q k := Finset.card_le_card hs
    rw [incident_adjust L j k i hi (by omega),← hi,d_at (L.enum _ j).property.1,mul_smul_comm]
  have hn : L.diff q (Pi.single j 1) k = 0 :=
    Classical.byContradiction fun hn => hi (L.incidence_face q j k hn)
  rw [hn,zero_mul,mul_zero,d_off _ (not_exists.mp hi)]

lemma flat_cycle {x : L.Vec (↑(q+1 : ℕ))} (hx : above L (q+1) r x)
    (hd : above L q (r+1) (L.diff q x)) :
    filtered (system b) h ∅ (r+1) (d (system b) q (flatten L (q+1) x)) := by
  intro t _ ht
  by_cases he : ∃ k, row L q k = t
  · obtain ⟨k,rfl⟩ := he
    rw [flatten_diff L hx k (Nat.le_of_lt_succ ht),hd k ht,zero_mul]
  rw [flatten,map_sum,DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => d_off _ ?_
  intro i hi
  let u : SmoothCapTorsion.FlagsAt h b q := ⟨_,simplex_face (L.enum (q+1) j).property.1 i,
    _,L.projected_face q j i⟩
  exact he ⟨(L.enum q).symm u,(congrArg Subtype.val ((L.enum q).apply_symm_apply u)).trans hi⟩


open LocalSpec SubgroupCover
lemma enum_coface {s : S X (q+1)} (hs : simplex h s)
    (i : Fin (q+2)) (k : Fin (L.rank q)) (he : face i s = row L q k) :
    ∃ j, row L (q+1) j = s := by
  let := JointTopology.CWTopology.localPaths X
  let u := faceInclusion i (base q)
  let x := pt (L.lift q k)
  have hx : eval s u = endpoint ⊥ x.val.2 :=
    (congrArg pt he).trans ((L.lift_eval q k (base q)).symm.trans x.property)
  have hj : Joined b (eval s u) := by
    rw [hx]
    exact ⟨(Quotient.out x.val.2.2).out⟩
  obtain ⟨p⟩ := hj.trans ⟨(PathConnectedSpace.somePath u (base (q+1))).map (eval s).continuous⟩
  let a := liftMap s (Path.Homotopic.Quotient.mk p)
  let t : C(DualCells.D (q+1), IdSpace b) :=
    ⟨fun x => ⟨(eval s x,a x),rfl⟩, ((eval s).continuous.prodMk a.continuous).subtype_mk _⟩
  let v : SmoothCapTorsion.FlagsAt h b (q+1) :=
    ⟨s,hs,(simplexEquiv (cover b) (q+1)).symm t,by apply (simplexEquiv _ _).injective; rfl⟩
  exact ⟨_,congrArg Subtype.val ((L.enum _).apply_symm_apply v)⟩

lemma d_congr_at {t : S X q} {x y : Flags b (q+1)}
    (he : ∀ s i, face i s = t → x s = y s) :
    d (system b) q x t = d (system b) q y t := by
  suffices H : d (system b) q (x-y) t = 0 by
    rwa [map_sub,DFinsupp.sub_apply,sub_eq_zero] at H
  rw [← DirectSum.sum_support_of (x-y),map_sum,DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => d_off (b := b) ((x-y) s) ?_
  intro i hi
  exact DFinsupp.mem_support_iff.mp hs (by rw [DFinsupp.sub_apply,he s i hi,sub_self])

lemma back_diff {y : Flags b (q+1)} (hy : FlagComparison.chains h y)
    (hf : filtered (system b) h ∅ r y) (k : Fin (L.rank q)) (hk : size L q k ≤ r) :
    d (system b) q y (row L q k) =
      L.diff q (backRows L (q+1) y) k * unit (adj L q k)⁻¹ := by
  rw [← flatten_diff L (back_above L hf) k hk]
  apply d_congr_at
  intro s i he
  by_cases hs : simplex h s
  · obtain ⟨j,rfl⟩ := enum_coface L hs i k he
    rw [flatten_at]
    exact (cancel_units _ _).symm
  rw [hy s hs,flatten_chains L _ s hs]

lemma fill_transfer {x : L.Vec q} (hx : above L q r x)
    {y : Flags b (q+1)} (hy : FlagComparison.chains h y)
    (hf : filtered (system b) h ∅ r y)
    (he : ∀ t, ¬inside ∅ t → (common h t).card = r →
      d (system b) q y t = flatten L q x t) :
    ∃ w : L.Vec (↑(q+1 : ℕ)), above L (q+1) r w ∧ above L q (r+1) (x - L.diff q w) := by
  refine ⟨backRows L _ y,back_above L hf,?_⟩
  intro k hk
  have hle := Nat.le_of_lt_succ hk
  have eq : d (system b) q y (row L q k) = flatten L q x (row L q k) := by
    rcases hle.lt_or_eq with h|h
    · rw [filtered_boundary hf _ (fun hi => (hi (base _)).elim) h,
        flatten_above L hx _ (fun hi => (hi (base _)).elim) h]
    exact he _ (fun hi => (hi (base _)).elim) h
  rw [back_diff L hy hf k hle,flatten_at] at eq
  have H := congrArg (fun v : Coeff b => v * unit ((adj L q k)⁻¹)⁻¹) eq
  simp only [cancel_units] at H
  exact sub_eq_zero.mpr H.symm


lemma vertex_nodes {s : S X 0} (hs : simplex h s) :
    nodes h s = {common h s} := by
  symm
  exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (first_node hs).1)
    (by rw [nodes_card hs,Finset.card_singleton])

lemma vertex_eq {s t : S X 0} (hs : simplex h s) (ht : simplex h t)
    (he : common h s = common h t) : s = t :=
  nodes_inj hs ht (by rw [vertex_nodes hs,vertex_nodes ht,he])

variable (J : Subdivision.Tri X)

lemma edge_up (hp : Pure J n) {s : S X 0} (hs : simplex J.h s)
    (hc : (common J.h s).card < n+1) :
    ∃ t : S X 1, simplex J.h t ∧ common J.h t = common J.h s ∧
      ∃ i, face i t = s := by
  have hd := node_data hs (first_node hs).1
  obtain ⟨H,hH,hsub,hcard⟩ := hp _ hd.1 hd.2.1
  have hn : H ∉ nodes J.h s := by
    rw [vertex_nodes hs,Finset.mem_singleton]
    exact fun he => hc.ne (he ▸ hcard)
  obtain ⟨t,ht,i,hi,hf⟩ := join_node hs hn hH (hd.2.1.mono hsub) (by
    intro G hG
    rw [vertex_nodes hs,Finset.mem_singleton] at hG
    exact .inl (hG.symm ▸ hsub))
  refine ⟨t,ht,?_,i,hf⟩
  have hm := (first_node ht).1
  have hne : common J.h t ≠ nodeAt J.h t i := by
    intro he
    have h := common_face J.h t i
    rw [he,hi,hf] at h
    exact (not_le.mpr hc) (hcard ▸ Finset.card_le_card h)
  have hr : common J.h t ∈ nodes J.h (face i t) := by
    rw [nodes_face ht]
    exact Finset.mem_erase.mpr ⟨hne,hm⟩
  rwa [hf,vertex_nodes hs,Finset.mem_singleton] at hr

lemma lower_vertex (hp : Pure J n) (hr : r < n+1) (y : Flags b 0)
    (hy : FlagComparison.chains J.h y) :
    ∃ w : Flags b 1, FlagComparison.chains J.h w ∧ filtered (system b) J.h ∅ r w ∧
      ∀ t, ¬inside ∅ t → (common J.h t).card = r → d (system b) 0 w t = y t := by
  apply patch_lower (system b) J.finite r y hy
  intro F hF hc
  by_cases h : ∃ s : S X 0, simplex J.h s ∧ common J.h s = F
  · obtain ⟨s,hs,rfl⟩ := h
    obtain ⟨t,ht,he,i,hi⟩ := edge_up J hp hs (hc.trans_lt hr)
    let x : Coeff b := ((-1 : ℤ)^i.val) • (show Coeff b from y s)
    refine ⟨incl (system b) t x,?_,?_,?_⟩
    · intro u hu
      exact DirectSum.of_eq_of_ne _ _ _ (fun e => hu (e.symm ▸ ht))
    · intro u _ hu
      exact DirectSum.of_eq_of_ne _ _ _ (fun e => hu (e.symm ▸ he))
    intro u _ hu
    by_cases hs' : simplex J.h u
    · have eq := vertex_eq hs' hs hu
      subst u
      rw [← hi,d_at ht]
      change ((-1 : ℤ)^i.val) • (((-1 : ℤ)^i.val) • y s) = _
      rw [hi,← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
    rw [hy u hs']
    exact d_off x fun j hj => hs' (hj ▸ simplex_face ht j)
  refine ⟨0,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  intro t _ ht
  rw [map_zero,DFinsupp.zero_apply,hy t (fun h' => h ⟨_,h',ht⟩)]


variable {R : Subcomplex X} {C U : Chains (Pi1 X b)}
section Clear
variable (L : FlagBasis J.h b) (P : Model R b C)
    (l : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n)
    (hl : ∀ s u, post (down b) (l s u) = s) (y : ZChain X n)
    (hw : oriented J.h y) (hc : relCycle R.carrier y)
    (E : Dual n C U) (a : SimpleMaps.Map U L.chains) (hm : L.IsBlockMap P l y E a)

def cleared (e : p+q=n) (x : L.Vec q) :=
  letI := P.cw
  ∀ i, ∃ k : Fin (L.rank q), (J.cells p (P.enum.index p i).val).val = common J.h (row L q k) ∧
    pt (row L q k) ∉ R.carrier ∧ (∃ s ∈ y.support, back e s = row L q k) ∧ x k = 0

include hl hw hc hm in
lemma clear_rows (hp : Pure J n) (hdim : ∀ {F}, F ∈ J.K.faces → F.card ≤ n+1)
    (e : p+q=n) (x : L.Vec q) :
    ∃ c : U.V q, cleared J L P y e (x - (show L.Vec q from a.app q c)) := by
  let _ := P.cw
  have H := pivot J L P l hl y hw hc E a hm hp hdim e
  let k := fun i => (H i).choose
  have hcol := fun i => (H i).choose_spec.2.2.2
  choose g m hm' hj using hcol
  let σ := E.index p q (by omega)
  let coeff := fun i => x (k i) * MonoidAlgebra.single (g i)⁻¹ (m i)
  refine ⟨∑ i, coeff i • (Pi.single (σ i) 1 : U.V q),?_⟩
  intro i
  refine ⟨k i,(H i).choose_spec.1,(H i).choose_spec.2.1,(H i).choose_spec.2.2.1,?_⟩
  rw [Pi.sub_apply,map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change x (k i) - coeff i * a.app q (Pi.single (σ i) 1) (H i).choose = 0
    rw [hj i i,ite_eq_left rfl]
    unfold coeff
    have hsq : m i * m i = 1 := by rcases hm' i with h|h <;> rw [h] <;> norm_num
    rw [mul_assoc,MonoidAlgebra.single_mul_single,inv_mul_cancel,hsq,← MonoidAlgebra.one_def,
      mul_one,sub_self]
  intro j _ hji
  rw [map_smul,Pi.smul_apply]
  change coeff j • a.app q (Pi.single (σ j) 1) (H i).choose = 0
  rw [hj i j,ite_eq_right (Ne.symm hji),smul_zero]

end Clear

open SmoothCapTorsion.Cell
def testMap (a : Co (system b) p) : ZChain (IdSpace b) p →ₗ[ℤ] Coeff b :=
  Finsupp.linearCombination ℤ (fun t => (show Coeff b from a (projS t)))

lemma test_shift (a : Co (system b) p) (g : Pi1 X b) (w : ZChain (IdSpace b) p) :
    testMap a (pushL (shift b g) p w) = testMap a w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single t m =>
    rw [push_single,testMap,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    unfold projS
    rw [shift_down]

lemma test_cap (y : ZChain X n) (e : p+q=n)
    (r : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n)
    (hr : ∀ s u, post (down b) (r s u) = s)
    (a : Co (system b) p) (k : Fin (L.rank q)) (ht : pt (row L q k) ∉ R.carrier) :
    testMap a (prefixes L y e k r) = cap (system b) e a y (row L q k) := by
  rw [prefixes,map_sum,cap,Finsupp.sum,DFinsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [DFinsupp.smul_apply]
  by_cases he : back e s = (L.enum q k).val
  · have hu : ¬inside R.carrier s := by
      intro hi
      apply ht
      unfold row
      rw [← he]
      exact hi (affine (P202Specs.AlexanderWhitney.intervalInclusion p q n e.le) (base q))
    rw [dite_eq_left hu,ite_eq_left he,map_zsmul,testMap,Finsupp.linearCombination_single,
      one_smul,projected_front e r hr]
    unfold row
    rw [← he]
    unfold term incl insertCoeff
    rw [DirectSum.lof_eq_of,DirectSum.of_eq_same]
    rfl
  have hn : term (system b) e a s (row L q k) = 0 :=
    DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)
  rw [hn,smul_zero]
  simp [he]


section Detection
variable (L : FlagBasis J.h b) (P : Model R b C)
    (l : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n)
    (hl : ∀ s u, post (down b) (l s u) = s) (y : ZChain X n)
    (hw : oriented J.h y) (hc : relCycle R.carrier y)

lemma first_index {t : S X q} (hs : simplex J.h t) (he : (common J.h t).card = p+1)
    (hx : pt t ∉ R.carrier) :
    letI := P.cw
    ∃ i, (J.cells p (P.enum.index p i).val).val = common J.h t := by
  let _ := P.cw
  have hd := node_data hs (first_node hs).1
  obtain ⟨c,hc⟩ := (J.cells p).surjective ⟨_,hd.1,he⟩
  have eq : (J.cells p c).val = common J.h t := congrArg Subtype.val hc
  have ho : pt t ∈ openCell X p c := by
    rw [J.interiors,eq]
    have h : (J.h.symm (pt t)).val = bary (common J.h t) := first_coords hs
    exact ⟨by rw [h]; exact bary_mem hd.2.1,fun v hv => by rw [h]; exact bary_pos hv⟩
  have hr : c ∉ R.cells p := fun hm => hx (mem_iUnion₂.mpr ⟨p,⟨c,hm⟩,ho⟩)
  obtain ⟨i,hi⟩ := (P.enum.index p).surjective ⟨c,hr⟩
  exact ⟨i,by rw [hi]; exact eq⟩

lemma sheet_test {z w : ZChain (IdSpace b) p} (hz : Layer J.h p z) (hw : Layer J.h p w)
    {x x' : IdSpace b} (hx : ∀ t ∈ z.support, tip t = x)
    (hx' : ∀ t ∈ w.support, tip t = x') (he : down b x = down b x')
    {s} (hs : s ∈ w.support) (hu : w s = 1 ∨ w s = -1)
    (a : Co (system b) p) (ha : testMap a w = 0) : testMap a z = 0 := by
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive x.val.2 x'.val.2
    (x.property.symm.trans (he.trans x'.property))
  have hm : DeckSpec.move g x = x' := Subtype.ext (Prod.ext he hg)
  let Z := pushL (shift b g) p z
  have hf : Z.filter (fun t => tip t = x') = Z := by
    ext t
    rw [Finsupp.filter_apply]
    split
    · rfl
    next hn =>
      symm
      apply Finsupp.notMem_support_iff.mp
      intro ht
      obtain ⟨v,hv,rfl⟩ := push_source (shift b g) ht
      exact hn ((congrArg (DeckSpec.move g) (hx v hv)).trans hm)
  have eq := proportional (shifted_layer J g hz) hw x' hx' s hs
  rw [hf] at eq
  have H := congrArg (testMap a) eq
  rw [map_zsmul,map_zsmul,ha,smul_zero,test_shift] at H
  rcases hu with hu|hu <;> simpa [hu] using H

include hl hw hc in
lemma cap_detect (e : p+q=n) (k j : Fin (L.rank q))
    (hk : pt (row L q k) ∉ R.carrier) (hj : pt (row L q j) ∉ R.carrier)
    (hf : common J.h (row L q k) = common J.h (row L q j))
    (hs : ∃ s ∈ y.support, back e s = row L q j)
    (a : Co (system b) p) (ha : cap (system b) e a y (row L q j) = 0) :
    cap (system b) e a y (row L q k) = 0 := by
  obtain ⟨r,hr,hb⟩ := aligned L l hl e k
  obtain ⟨v,hv,hv'⟩ := aligned L l hl e j
  rw [← test_cap L y e v hv a j hj] at ha
  rw [← test_cap L y e r hr a k hk]
  have h1 := prefix_layer L y e k r hr hb hw hc (fun hi => hk (hi _))
  have h2 := prefix_layer L y e j v hv hv' hw hc (fun hi => hj (hi _))
  have hy : ∀ s ∈ y.support, flag J.h s := fun s => (hw.1 s).mp
  have he : down b (pt (L.lift q k)) = down b (pt (L.lift q j)) := by
    unfold pt
    rw [L.lift_eval,L.lift_eval]
    apply J.h.symm.injective
    apply Subtype.ext
    rw [first_coords (L.enum _ k).property.1,first_coords (L.enum _ j).property.1,hf]
  obtain ⟨s,hs,hse⟩ := hs
  have hu : ¬inside R.carrier s := by
    intro hi
    apply hj
    rw [← hse]
    exact hi (affine (P202Specs.AlexanderWhitney.intervalInclusion p q n e.le) (base q))
  have ht : front e (v s hu) ∈ (prefixes L y e j v).support := by
    rw [Finsupp.mem_support_iff,prefix_coefficient L y e j v hv hy s hs hu hse]
    exact Finsupp.mem_support_iff.mp hs
  exact sheet_test J h1 h2 (fun _ ht => (prefix_support L y e k r hr hb hy ht).2.2)
    (fun _ ht => (prefix_support L y e j v hv hv' hy ht).2.2) he ht
    (prefix_unit L y e j v hv hw ht) a ha


lemma in_component (k : Fin (L.rank q)) : pt (row L q k) ∈ connectedComponent b := by
  have hj : Joined b (pt (row L q k)) := by
    let x := pt (L.lift q k)
    have he : pt (row L q k) = endpoint ⊥ x.val.2 :=
      (L.lift_eval q k (base q)).symm.trans x.property
    rw [he]
    exact ⟨(Quotient.out x.val.2.2).out⟩
  let := JointTopology.CWTopology.localPaths X
  rw [← pathComponent_eq_connectedComponent,mem_pathComponent_iff]
  exact hj

lemma flatten_ne {x : L.Vec q} (k : Fin (L.rank q)) (hn : x k ≠ 0) :
    flatten L q x (row L q k) ≠ 0 := by
  rw [flatten_at]
  intro h
  apply hn
  have e := congrArg (fun a : Coeff b => a * unit ((adj L q k)⁻¹)⁻¹) h
  rw [cancel_units,zero_mul] at e
  exact e

include hl hw hc in
lemma cleared_positive {T : Set X} (ht : faceClosed J.h T)
    (ha : R.carrier = T ∪ (connectedComponent b)ᶜ)
    (top : topBlocks (system b) J.h T ∅ y)
    (e : p+(q+1)=n) (x : L.Vec (↑(q+1 : ℕ)))
    (hx : above L (q+1) (p+1) x) (hd : above L q (p+2) (L.diff q x))
    (hcl : cleared J L P y e x) :
    above L (q+1) (p+2) x := by
  let _ := P.cw
  obtain ⟨a,ha',he⟩ := top p q e _ (flatten_chains L x)
    (flatten_above L hx) (flat_cycle L hx hd)
  intro k hk
  by_cases hlt : size L (q+1) k < p+1
  · exact hx k hlt
  have hcard : size L (q+1) k = p+1 := by omega
  by_contra hn
  have hne := flatten_ne J L k hn
  have h0 := he (row L (q+1) k) (fun h => (h (base _)).elim) hcard
  rw [← h0] at hne
  have ho : pt (row L (q+1) k) ∉ R.carrier := by
    rw [ha]
    rintro (hb|hb)
    · exact hne (omit_boundary (system b) ht e a (fun s _ => ha' s) hw _
        (fun h => h (base _) hb))
    exact hb (in_component J L k)
  obtain ⟨i,hi⟩ := first_index J P (L.enum _ k).property.1 hcard ho
  obtain ⟨j,hj,hj',hs,hz⟩ := hcl i
  have hjc : size L (q+1) j = p+1 := by
    unfold size
    rw [← hj,hi]
    exact hcard
  apply hne
  apply cap_detect J L l hl y hw hc e k j ho hj' (hi.symm.trans hj) hs a
  rw [he _ (fun h => (h (base _)).elim) hjc,flatten_at,hz,zero_mul]

lemma cleared_vertex {T : Set X} (ha : R.carrier = T ∪ (connectedComponent b)ᶜ)
    (hi : ∀ t : S X 0, simplex J.h t → (common J.h t).card = n+1 → pt t ∉ T)
    (x : L.Vec 0) (hx : above L 0 (n+1) x) (hcl : cleared J L P y (q := 0) rfl x) :
    above L 0 (n+2) x := by
  let _ := P.cw
  intro k hk
  by_cases hlt : size L 0 k < n+1
  · exact hx k hlt
  have hcard : size L 0 k = n+1 := by omega
  have ho : pt (row L 0 k) ∉ R.carrier := by
    rw [ha]
    exact fun h => h.elim (hi _ (L.enum _ k).property.1 hcard) (fun hb => hb (in_component J L k))
  obtain ⟨i,he⟩ := first_index J P (L.enum _ k).property.1 hcard ho
  obtain ⟨j,hj,_,_,hz⟩ := hcl i
  have hkj : k = j := (L.enum 0).injective (Subtype.ext
    (vertex_eq (L.enum _ k).property.1 (L.enum _ j).property.1 (he.symm.trans hj)))
  rwa [hkj]

end Detection


theorem top_interior (M : Geometry.Space) (P : SimpleSpec.SmoothPair M (M.model.boundary M))
    {z y : ZChain M M.dim} (hz : fundamental (M.model.boundary M) z)
    (hy : oriented P.h y) (hr : relZero (M.model.boundary M) (y-z))
    (t : S M 0) (ht : simplex P.h t) (hc : (common P.h t).card = M.dim+1) :
    pt t ∉ M.model.boundary M := by
  obtain ⟨s,hs,hi,u,he⟩ := smooth_covers M hz hr (pt t)
  have hf := (hy.1 s).mp hs
  have hx : (P.h.symm (pt t)).val = bary (common P.h t) := first_coords ht
  have hsub : common P.h t ⊆ lastFace P.h s := by
    intro v hv
    by_contra hn
    have h0 := coords_zero (of_flag hf) hn u
    rw [he,hx] at h0
    exact (bary_pos hv).ne' h0
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [flag_card hf,hc])
  intro hb
  apply hi
  intro w
  apply face_closed M P _ hb
  intro v hv
  rw [hx,heq] at hv
  exact coords_zero (of_flag hf) (fun h => (bary_pos h).ne' hv) w

lemma low_iff (n q j : ℕ) (hj : j ≤ n) (x : L.Vec q) :
    Low (firstLevel L n q) (j+1) x ↔ above L q (n+1-j) x := by
  change (∀ k, j+1 ≤ n+1-size L q k → x k = 0) ↔ _
  unfold above
  exact forall_congr' fun _ => imp_congr (by omega) Iff.rfl

lemma low_strict (n q j : ℕ) (hj : j ≤ n) (hdim : ∀ {F}, F ∈ K.faces → F.card ≤ n+1)
    (x : L.Vec q) :
    Low (firstLevel L n q) j x ↔ above L q (n+1-j+1) x := by
  change (∀ k, j ≤ n+1-size L q k → x k = 0) ↔ _
  unfold above
  refine forall_congr' fun k => imp_congr ?_ Iff.rfl
  have hk : size L q k ≤ n+1 := hdim (common_mem (L.enum _ k).property.1)
  omega


def gradedCycle (r : ℕ) : ∀ q : ℕ, L.Vec q → Prop
  | 0, _ => True
  | q+1, x => above L q (r+1) (L.diff q x)

section Solve
variable (L : FlagBasis J.h b) (P : Model R b C)
    (l : ∀ s : S X n, ¬inside R.carrier s → S (IdSpace b) n)
    (hl : ∀ s u, post (down b) (l s u) = s) (y : ZChain X n)
    (hw : oriented J.h y) (hc : relCycle R.carrier y)
    (E : Dual n C U) (a : SimpleMaps.Map U L.chains) (hm : L.IsBlockMap P l y E a)
    {T : Set X} (ht : faceClosed J.h T)
    (ha : R.carrier = T ∪ (connectedComponent b)ᶜ)
    (hp : Pure J n) (hdim : ∀ {F}, F ∈ J.K.faces → F.card ≤ n+1)
    (hi : ∀ t : S X 0, simplex J.h t → (common J.h t).card = n+1 → pt t ∉ T)
    (top : topBlocks (system b) J.h T ∅ y)
    (lo : lowerBlocks (n := n) (system b) J.h ∅)

include hl hw hm in
lemma map_above (e : p+q=n) (c : U.V q) :
    above L q (p+1) (a.app q c) := by
  intro k hk
  rw [row_sum c,map_sum,Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨j,rfl⟩ := (E.index p q (by omega)).surjective j
  have hv : faceClosed J.h ∅ := fun _ h => h.elim
  have hz : a.app q (Pi.single (E.index p q (by omega) j) 1) k = 0 := by
    by_contra hn
    exact hk.ne (L.block_entry P l y E a hm hv (empty_subset _) hl
      (fun s => (hw.1 s).mp) e j k hn).1
  rw [map_smul,Pi.smul_apply,hz,smul_zero]

include hl hw hc hm ht ha hp hdim hi top in
lemma solve_top (e : p+q=n) (x : L.Vec q) (hx : above L q (p+1) x)
    (hd : gradedCycle L (p+1) q x) :
    ∃ c : U.V q, above L q (p+2) (x - (show L.Vec q from a.app q c)) := by
  obtain ⟨c,hcl⟩ := clear_rows J L P l hl y hw hc E a hm hp hdim e x
  refine ⟨c,?_⟩
  have hx' : above L q (p+1) (x - (show L.Vec q from a.app q c)) := by
    intro k hk
    rw [Pi.sub_apply,hx k hk,map_above J L P l hl y hw E a hm e c k hk,sub_zero]
  cases q with
  | zero =>
    have ep : p = n := e
    subst p
    exact cleared_vertex J L P y ha hi _ hx' hcl
  | succ q =>
    apply cleared_positive J L P l hl y hw hc ht ha top e _ hx' _ hcl
    intro k hk
    have hcomm : L.diff q (a.app (↑(q+1 : ℕ)) c) = a.app q (U.d q c) := a.comm q c
    rw [map_sub,hcomm,Pi.sub_apply]
    have H : above L q (p+2) (L.diff q x) := hd
    rw [H k hk,map_above J L P l hl y hw E a hm (p := p+1) (q := q) (by omega)
      (U.d q c) k hk,sub_zero]

include hp lo in
lemma solve_lower (e : p+q<n) (x : L.Vec q) (hx : above L q (p+1) x)
    (hd : gradedCycle L (p+1) q x) :
    ∃ w : L.Vec (↑(q+1 : ℕ)), above L (q+1) (p+1) w ∧ above L q (p+2) (x - L.diff q w) := by
  cases q with
  | zero =>
    obtain ⟨w,hw,hf,he⟩ := lower_vertex J hp (r := p+1) (by omega) _ (flatten_chains L x)
    exact fill_transfer L hx hw hf he
  | succ q =>
    obtain ⟨w,hw,hf,he⟩ := lo (n-(q+1)) q (by omega) (p+1) (by omega) (by omega)
      _ (flatten_chains L x) (flatten_above L hx) (flat_cycle L hx hd)
    exact fill_transfer L hx hw hf he


def solved (n : ℕ) (q j : ℕ) (x : L.Vec q) : Prop :=
  ∃ (c : U.V q) (w : L.Vec (↑(q+1 : ℕ))), Low (degree U q) (j+1) c ∧
    Low (firstLevel L n (↑(q+1 : ℕ))) (j+1) w ∧
    Low (firstLevel L n q) j (x - (show L.Vec q from a.app q c) - L.diff q w)

include hl hw hc hm ht ha hp hdim hi top lo in
lemma solve_nat (q j : ℕ) (x : L.Vec q) (hx : Low (firstLevel L n q) (j+1) x)
    (hd : j ≤ n → gradedCycle L (n+1-j) q x) :
    solved J L a n q j x := by
  by_cases hj : j ≤ n
  · have hx' := (low_iff L n q j hj x).mp hx
    have hd' := hd hj
    let p := n-j
    have er : n+1-j = p+1 := by unfold p; omega
    rw [er] at hx' hd'
    by_cases hq : q ≤ j
    · have hcu (c : U.V q) : Low (degree U q) (j+1) c := by
        intro k hk
        unfold degree at hk
        omega
      rcases hq.lt_or_eq with hq|hq
      · obtain ⟨w,hw',he⟩ := solve_lower J L hp lo (p := p) (q := q) (by omega) x hx' hd'
        refine ⟨0,w,hcu _,(low_iff L n (q+1) j hj _).mpr ?_,(low_strict L n q j hj hdim _).mpr ?_⟩
        · rw [er]; exact hw'
        rw [map_zero,sub_zero,er]
        exact he
      · obtain ⟨c,he⟩ := solve_top J L P l hl y hw hc E a hm ht ha hp hdim hi top
          (p := p) (q := q) (by omega) x hx' hd'
        refine ⟨c,0,hcu _,fun _ _ => rfl,(low_strict L n q j hj hdim _).mpr ?_⟩
        rw [map_zero,sub_zero,er]
        exact he
    refine ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    rw [map_zero,map_zero,sub_zero,sub_zero]
    intro k _
    have hb := level_bound L n hdim q k
    exact hx k (by omega)
  refine ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro k hk
  change j ≤ n+1-size L q k at hk
  have hpos : 0 < size L q k :=
    Finset.card_pos.mpr (node_data (L.enum _ k).property.1
      (first_node (L.enum _ k).property.1).1).2.1
  omega

include hl hw hc hm ht ha hp hdim hi top lo in
theorem solve_all : onto L n a := by
  intro i j x hx hd
  cases i with
  | ofNat q =>
    apply solve_nat J L P l hl y hw hc E a hm ht ha hp hdim hi top lo (q+1) j x hx
    intro hj
    exact (low_strict L n q j hj hdim _).mp hd
  | negSucc q =>
    cases q with
    | zero =>
      exact solve_nat J L P l hl y hw hc E a hm ht ha hp hdim hi top lo 0 j x hx (fun _ => trivial)
    | succ q =>
      refine ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,?_⟩
      intro k _
      have hz := L.neg (Int.negSucc (q+1)+1) (by omega)
      have hk : k.val < L.rank (Int.negSucc (q+1)+1) := k.isLt
      omega

end Solve

theorem complete : remaining := by
  intro M _ P
  letI := P.cw
  intro z y hz hy hc hr b R ha C U Q E L l a hl hm
  have hf : ∀ s ∈ y.support, flag P.h s := fun s => (hy.1 s).mp
  have hc' := relCycle_le (show M.model.boundary M ⊆ R.carrier by
    rw [ha]; exact subset_union_left) hc
  obtain ⟨lo,top⟩ := smooth_blocks M P hz hf hc hr (system b)
  exact solve_all (tri M P) L Q l hl y hy hc' E a hm (face_closed M P) ha
    (pure_smooth M P hz hf hr) (face_dimension M P) (top_interior M P hz hy hr) top lo

theorem simple : CapDualBlocksSpec.statement := reduce_to_onto complete

end IndexGeometry.TOP08.CapDualBlocks

