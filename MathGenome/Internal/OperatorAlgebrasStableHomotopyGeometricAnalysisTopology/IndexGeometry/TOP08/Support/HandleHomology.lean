import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_9
import Batteries.Tactic.OpenPrivate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
namespace IndexGeometry.TOP08.HandleHomology
open JointTopology CategoryTheory HomologicalComplex Topology Set
open JointTopology.HandleData JointTopology.LayerData JointTopology.Incidence
open JointTopology.DiskCopies JointTopology.DiskSpec
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation
open P202Specs.RelativeFundamentalClass.Triple
open JointTopology.LocalDegree JointTopology.ChartSignSpec

variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
open JointTopology.OneLayer
open P202Specs.RelativeFundamentalClass.CollarLocalization

variable (P : Presentation B) (p : D → B)
abbrev G (k : ℕ) (j : ℤ) := H (liftedPair p (P.F k) P.incoming) j
lemma bot (k : ℕ) : P.incoming ⊆ P.F k := P.bottom.trans (P.mono (Nat.zero_le k))
abbrev T (k : ℕ) := liftedSequence p (P.F (k+1)) (bot P k)
abbrev proj (k : ℕ) (j : ℤ) : G P p (k+1) j ⟶ H (Q P p k) j :=
  homologyMap (T P p k).g j
abbrev step (k : ℕ) (j : ℤ) : G P p k j ⟶ G P p (k+1) j :=
  pushH j (inc p P.incoming (P.mono (Nat.le_succ k)))

def flat {A V W : Set B} (h : V ⊆ W) :
    subspacePair (stageSet p W A) (stageSet p W V) ≅ liftedPair p V A where
  hom := ⟨TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,fun _ a => a⟩
  inv := ⟨TopCat.ofHom ⟨fun x => ⟨⟨x.val,h x.property⟩,x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,fun _ a => a⟩
  hom_inv_id := by rfl
  inv_hom_id := by rfl

abbrev lower (k : ℕ) := flat p (A := P.incoming) (P.mono (Nat.le_succ k))
theorem exactT (k : ℕ) : DegreewiseShortExact (T P p k) :=
  (Surgery.SDeckHomology.deckTriple p (MonoidHom.id _) _ _ _ (bot P k)).2.choose
theorem exactS : Evidence P p := fun k =>
  (Surgery.SDeckHomology.deckTriple p (MonoidHom.id _) _ _ _ (P.mono (Nat.le_succ k))).2.choose

abbrev delta (k : ℕ) (i j : ℤ) (h : (ComplexShape.down ℤ).Rel i j) :
    H (Q P p k) i ⟶ G P p k j :=
  connecting (exactT P p k) i j h ≫ pushH j (lower P p k).hom

lemma first (k : ℕ) (j : ℤ) :
    pushH j (lower P p k).hom ≫ step P p k j = homologyMap (T P p k).f j := by
  unfold step pushH
  rw [← Functor.map_comp]
  rfl

lemma projectExact (k : ℕ) (j : ℤ) :
    Function.Exact (step P p k j) (proj P p k j) := by
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((shortExact_of_degreewise_shortExact _ (exactT P p k)).homology_exact₂ j)
  intro x
  change Function.Exact (homologyMap (T P p k).f j) (proj P p k j) at ex
  rw [show proj P p k j x = 0 ↔ _ from ex x]
  rw [← first P p k j]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,congrArg (step P p k j) (((relativeHomologyFunctor ℤ ℤ j).mapIso
      (lower P p k)).toLinearEquiv.apply_symm_apply a)⟩

lemma deltaExact (k : ℕ) (i j : ℤ) (h : (ComplexShape.down ℤ).Rel i j) :
    Function.Exact (proj P p k i) (delta P p k i j h) := by
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((shortExact_of_degreewise_shortExact _ (exactT P p k)).homology_exact₃ i j h)
  intro x
  let a := ((relativeHomologyFunctor ℤ ℤ j).mapIso (lower P p k)).toLinearEquiv
  change a (connecting (exactT P p k) i j h x) = 0 ↔ _
  rw [map_eq_zero_iff _ a.injective]
  exact ex x

lemma stepExact (k : ℕ) (i j : ℤ) (h : (ComplexShape.down ℤ).Rel i j) :
    Function.Exact (delta P p k i j h) (step P p k j) := by
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((shortExact_of_degreewise_shortExact _ (exactT P p k)).homology_exact₁ i j h)
  let a := ((relativeHomologyFunctor ℤ ℤ j).mapIso (lower P p k)).toLinearEquiv
  intro x
  obtain ⟨y,rfl⟩ := a.surjective x
  change (pushH j (lower P p k).hom ≫ step P p k j) y = 0 ↔ _
  change Function.Exact (connecting (exactT P p k) i j h) (homologyMap (T P p k).f j) at ex
  rw [first]
  refine (ex y).trans ?_
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,rfl⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,a.injective hz⟩

lemma factor (e : Evidence P p) (k : ℕ) :
    boundary P p e k =
    delta P p (k+1) (↑(k+1 : ℕ)) k (by simp) ≫ proj P p k k := by
  let V := P.F (k+2)
  let h : stageSet p V P.incoming ⊆ stageSet p V (P.F (k+1)) := fun _ hx => bot P _ hx
  let h' : stageSet p V (P.F k) ⊆ stageSet p V (P.F (k+1)) :=
    fun _ hx => P.mono (Nat.le_succ k) hx
  let φ : T P p (k+1) ⟶ S P p k := tripleSequenceMap HandleBoundary.K
    (ContinuousMap.id _) h h' (fun _ hx => bot P k hx) (fun _ hx => hx)
  obtain ⟨a,_,_,_,nat⟩ := (Singular.tripleHomology ℤ ℤ _ _ _ h).1
  have eq := (nat φ (e k)).2.2 (↑(k+1 : ℕ)) k (by simp)
  have id₃ : homologyMap φ.τ₃ (↑(k+1 : ℕ)) = 𝟙 _ :=
    (relativeHomologyFunctor ℤ ℤ _).map_id (Q P p (k+1))
  rw [id₃,Category.id_comp] at eq
  unfold boundary delta
  rw [← eq,Category.assoc,Category.assoc]
  congr 1
  change pushH _ _ ≫ pushH _ _ = pushH _ _ ≫ pushH _ _
  unfold pushH
  rw [← Functor.map_comp,← Functor.map_comp]
  rfl

lemma inclusionLinear {A V W : Set B} (h : V ⊆ W) (j : ℤ) :
    actsLinearly (action p (MonoidHom.id _) V A) (action p (MonoidHom.id _) W A)
      j j (pushH j (inc p A h)) := by
  apply Surgery.SDeckHomology.linear_of_commutes
  intro g
  let F := relativeHomologyFunctor ℤ ℤ j
  change F.map (inc p A h) ≫ F.map (pairAction p W A g).asHom =
    F.map (pairAction p V A g).asHom ≫ F.map (inc p A h)
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

lemma boundaryLinear (e : Evidence P p) (n : ℕ) :
    actsLinearly (action p (MonoidHom.id _) (P.F (n+2)) (P.F (n+1)))
    (action p (MonoidHom.id _) (P.F (n+1)) (P.F n)) (↑(n+1 : ℕ)) n
    (boundary P p e n) := by
  let ρ := MonoidHom.id (deckGroup p)
  let V := P.F (n+2)
  let A := P.F n
  let W := P.F (n+1)
  obtain ⟨_,a,_,_,_,_,_,hd⟩ := Surgery.SDeckHomology.deckTriple p ρ V A W
    (P.mono (Nat.le_succ n))
  have hl : actsLinearly (lowerAction p ρ V A W) (action p ρ W A) n n
      (pushH n (dropOuter P p n)) := by
    apply Surgery.SDeckHomology.linear_of_commutes
    intro g
    let F := relativeHomologyFunctor ℤ ℤ n
    change F.map (dropOuter P p n) ≫ F.map (pairAction p W A g).asHom =
      F.map (lowerPairAction p ρ V A W g).asHom ≫ F.map (dropOuter P p n)
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  intro r x
  exact (congrArg (pushH n (dropOuter P p n))
    (hd (↑(n+1 : ℕ)) n (by simp) r x)).trans (hl r _)

lemma retractIso (hp : regularCover p) {A V W : Set B} (ha : A ⊆ V) (h : V ⊆ W)
    {K} (hk : CoreData.Strong {x : W | x.val ∈ V} K) (j : ℤ) :
    IsIso (pushH j (inc p A h)) := by
  obtain ⟨_,L,_,_,hl,_⟩ := LayerLift.motion hp (show IsEmbedding (Subtype.val : W → B) from .subtypeVal) hk
  have eq : Subtype.val '' {x : W | x.val ∈ V} = V :=
    Set.ext fun x => ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun hx => ⟨⟨x,h hx⟩,hx,rfl⟩⟩
  rw [eq] at hl
  have e : range (Subtype.val : W → B) = W := Subtype.range_coe
  have hex : ∃ L, CoreData.Strong {x : fullLift p W | p x.val ∈ V} L := by
    exact (show (fun U => ∃ L, CoreData.Strong {x : fullLift p U | p x.val ∈ V} L) W from
      e ▸ (show ∃ L, CoreData.Strong {x : fullLift p (range (Subtype.val : W → B)) | p x.val ∈ V} L from ⟨L,hl⟩))
  exact incIso ha h hex.choose_spec j

lemma bottomZero (hp : regularCover p) (j : ℤ) : Subsingleton (G P p 0 j) := by
  obtain ⟨K,hK⟩ := P.cylinder
  have := retractIso p hp (Subset.refl _) P.bottom hK j
  let a := (asIso (pushH j (inc p P.incoming P.bottom))).toLinearEquiv
  let R := liftedPair p P.incoming P.incoming
  have hz : pushH j (𝟙 R) = 0 := by
    apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
    intro x
    exact x.property
  unfold pushH at hz
  rw [(relativeHomologyFunctor ℤ ℤ j).map_id] at hz
  have z (x : H R j) : x = 0 := congrArg (fun f : H R j ⟶ H R j => f x) hz
  exact ⟨fun x y => a.symm.injective ((z _).trans (z _).symm)⟩

variable (hp : regularCover p) (hc : Concentrated P p)
include hp hc in
lemma above (k : ℕ) (j : ℤ) (hj : k ≤ j) : Subsingleton (G P p k j) := by
  induction k with
  | zero => exact bottomZero P p hp j
  | succ k ih =>
    have hz := ih (by omega)
    have sur : Function.Surjective (step P p k j) :=
      fun x => (projectExact P p k j x).mp ((hc k j (by omega)).elim _ _)
    exact sur.subsingleton

include hp hc in
lemma projInj (k : ℕ) : Function.Injective (proj P p k k) := by
  apply (injective_iff_map_eq_zero (proj P p k k).hom).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (projectExact P p k k x).mp hx
  rw [(above P p hp hc k k le_rfl).elim y 0,map_zero]

include hc in
lemma stepSurj (k : ℕ) (j : ℤ) (hj : j ≠ k) : Function.Surjective (step P p k j) :=
  fun x => (projectExact P p k j x).mp ((hc k j hj).elim _ _)

include hc in
lemma stepInj (k : ℕ) (j : ℤ) (hj : j+1 ≠ k) : Function.Injective (step P p k j) := by
  apply (injective_iff_map_eq_zero (step P p k j).hom).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (stepExact P p k (j+1) j (by simp) x).mp hx
  rw [(hc k _ hj).elim y 0,map_zero]

abbrev finishMap (k : ℕ) (j : ℤ) :=
  pushH j (inc p P.incoming (subset_univ (P.F k)))

include hc in
lemma stable (n k : ℕ) (hk : n + 2 ≤ k) : Function.Bijective (finishMap P p k n) := by
  obtain ⟨N,hN⟩ := P.ends
  suffices ∀ m, N ≤ k + m → Function.Bijective (finishMap P p k n) from
    this N (by omega)
  intro m
  induction m generalizing k with
  | zero =>
    intro h
    have eq := hN k (by omega)
    suffices ∀ V : Set B, V = univ → Function.Bijective (pushH (n : ℤ) (inc p P.incoming (subset_univ V))) from this _ eq
    rintro _ rfl
    have id : pushH (n : ℤ) (inc p P.incoming (subset_univ univ)) =
        𝟙 (H (liftedPair p univ P.incoming) n) :=
      (relativeHomologyFunctor ℤ ℤ _).map_id _
    rw [id]
    exact Function.bijective_id
  | succ m ih =>
    intro h
    have eq : finishMap P p k n = step P p k n ≫ finishMap P p (k+1) n := by
      unfold step finishMap pushH
      rw [← Functor.map_comp]
      rfl
    rw [eq]
    have bs : Function.Bijective (step P p k n) :=
      ⟨stepInj P p hc k n (by omega),stepSurj P p hc k n (by omega)⟩
    have bt := ih (k+1) (by omega) (by omega)
    exact bt.comp bs

include hp hc in
lemma cycleRange (e : Evidence P p) (n : ℕ) (x : C P p n) :
    x ∈ cycles P p e n ↔ ∃ y, proj P p n n y = x := by
  cases n with
  | zero =>
    refine ⟨fun _ => ?_,fun _ => Submodule.mem_top⟩
    exact (deltaExact P p 0 0 (-1) (by decide) x).mp ((bottomZero P p hp _).elim _ _)
  | succ k =>
    change boundary P p e k x = 0 ↔ _
    rw [factor]
    refine Iff.trans ?_ (deltaExact P p (k+1) (↑(k+1 : ℕ)) k (by simp) x)
    change proj P p k k _ = 0 ↔ _
    exact map_eq_zero_iff (proj P p k k).hom (projInj P p hp hc k)

include hp hc in
theorem comparison (e : Evidence P p) : Comparison P p e := by
  intro n
  let d := delta P p (n+1) (↑(n+1 : ℕ)) n (by simp)
  have bd (x : C P p (n+1)) : boundary P p e n x = proj P p n n (d x) := by
    rw [factor]; rfl
  refine ⟨boundaryLinear P p e n,fun x => (cycleRange P p hp hc e n _).mpr ⟨d x,(bd x).symm⟩,?_⟩
  let q := (proj P p n n).hom.codRestrict (cycles P p e n)
    (fun x => (cycleRange P p hp hc e n _).mpr ⟨x,rfl⟩)
  have bq : Function.Bijective q := by
    refine ⟨fun _ _ h => projInj P p hp hc n (congrArg Subtype.val h),?_⟩
    intro x
    obtain ⟨y,hy⟩ := (cycleRange P p hp hc e n _).mp x.property
    exact ⟨y,Subtype.ext hy⟩
  let a := LinearEquiv.ofBijective q bq
  let t := finishMap P p (n+2) n
  let s := step P p (n+1) n
  let f : cycles P p e n →ₗ[ℤ] Total P p n :=
    { toFun := fun x => t (s (a.symm x))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro r x
        rw [map_zsmul, map_zsmul, map_zsmul]
        exact (Int.cast_smul_eq_zsmul ℤ r (t (s (a.symm x)))).symm.trans (by rw [Int.cast_id]; rfl) }
  have app (x) : f (a x) = t (s x) := by
    change t (s (a.symm (a x))) = _
    rw [a.symm_apply_apply]
  have ht := stable P p hc n (n+2) le_rfl
  refine ⟨f,?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := ht.2 y
    obtain ⟨u,rfl⟩ := stepSurj P p hc (n+1) n (by omega) x
    exact ⟨a u,app u⟩
  · intro x
    obtain ⟨u,rfl⟩ := a.surjective x
    rw [app]
    refine (map_eq_zero_iff t.hom ht.1).trans ?_
    refine (stepExact P p (n+1) (↑(n+1 : ℕ)) n (by simp) u).trans ?_
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,bd y⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,projInj P p hp hc n ((bd y).symm.trans hy)⟩
  · intro r x
    obtain ⟨u,rfl⟩ := a.surjective x
    let ρ := MonoidHom.id (deckGroup p)
    let v := (rep (action p ρ (P.F (n+1)) P.incoming) n).asAlgebraHom r u
    refine ⟨a v,?_,?_⟩
    · obtain ⟨_,_,_,_,_,_,hg,_⟩ := Surgery.SDeckHomology.deckTriple p ρ
        (P.F (n+1)) P.incoming (P.F n) (bot P n)
      exact hg n r u
    · rw [app,app]
      exact (congrArg t (inclusionLinear p (A := P.incoming) (P.mono (Nat.le_succ (n+1)))
        n r u)).trans (inclusionLinear p (A := P.incoming) (subset_univ (P.F (n+2))) n r (s u))

open private JointTopology.LayerRetract.paste JointTopology.LayerRetract.diskCompact from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract

def raw (k : ℕ) := P.F k ∪ ⋃ i, range (P.block k i)
def spine (k : ℕ) := P.F k ∪ ⋃ i, range (P.block k i ∘ axis k (P.q k))

lemma spineRaw (k : ℕ) : spine P k ⊆ raw P k :=
  union_subset_union_right _ (iUnion_mono fun _ => range_comp_subset_range _ _)
lemma rawStage (k : ℕ) : raw P k ⊆ P.F (k+1) :=
  union_subset (P.mono (Nat.le_succ k)) (iUnion_subset (P.inside k))

lemma uniqueBlock (k : ℕ) {i j} {x y} (e : P.block k i x = P.block k j y) :
    i = j ∧ x = y := by
  have eq : i = j := by
    by_contra h
    exact Set.disjoint_left.mp (P.disjoint k h) ⟨_,e⟩ ⟨_,rfl⟩
  subst j
  exact ⟨rfl,(P.embedding k i).injective e⟩

variable [T2Space B] [CompactSpace B]
lemma shrink (k : ℕ) :
    ∃ K, CoreData.Strong {x : raw P k | x.val ∈ spine P k} K := by
  let q := P.q k
  let I := Fin (P.count k)
  let X := I × Handle k q
  let f : P.F k → raw P k := fun x => ⟨x.val,Or.inl x.property⟩
  let g : X → raw P k := fun z =>
    ⟨P.block k z.1 z.2,Or.inr (mem_iUnion.mpr ⟨z.1,z.2,rfl⟩)⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  have cg : Continuous g := continuous_prod_of_discrete_left.mpr fun i =>
    (P.embedding k i).continuous.subtype_mk _
  have fi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : raw P k => z.val) e)
  have gi : Function.Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    exact Prod.ext (uniqueBlock P k (i := i) (j := j) (x := x) (y := y)
      (congrArg Subtype.val e)).1 (uniqueBlock P k (i := i) (j := j) (x := x) (y := y)
      (congrArg Subtype.val e)).2
  have sur : Function.Surjective (Sum.elim f g) := by
    rintro ⟨x,hx⟩
    rcases hx with h|h
    · exact ⟨.inl ⟨x,h⟩,rfl⟩
    obtain ⟨i,y,rfl⟩ := mem_iUnion.mp h
    exact ⟨.inr (i,y),rfl⟩
  have := isCompact_iff_compactSpace.mp (P.closed k).isCompact
  have := JointTopology.LayerRetract.diskCompact k
  have := JointTopology.LayerRetract.diskCompact q
  have cs := continuous_sumElim.mpr ⟨cf,cg⟩
  obtain ⟨H,hH,_⟩ := DCore.coreDeformation.{0,0} k q
  let A : unitInterval × P.F k → raw P k := fun z => f z.2
  let J : unitInterval × X → raw P k := fun z => g (z.2.1,H (z.1,z.2.2))
  have cj : Continuous J := cg.comp (continuous_snd.fst.prodMk
    (hH.1.comp (continuous_fst.prodMk continuous_snd.snd)))
  have agree : ∀ t x y, f x = g y → A (t,x) = J (t,y) := by
    rintro t x ⟨i,y⟩ e
    have hy : P.block k i y ∈ P.F k := (show x.val = P.block k i y from
      congrArg Subtype.val e) ▸ x.property
    change f x = g (i,H (t,y))
    rw [hH.2.2.2 t y (.inl ((P.attaching k i y).mp hy))]
    exact e
  obtain ⟨K,ck,old,block⟩ := JointTopology.LayerRetract.paste fi gi (cs.isClosedMap.isQuotientMap cs sur)
    (show Continuous A from cf.comp continuous_snd) cj agree
  refine ⟨K,ck,?_,?_,?_⟩
  · intro x
    obtain ⟨a|⟨i,y⟩,rfl⟩ := sur x
    · exact old 0 a
    change K (0,g (i,y)) = _
    rw [block]
    exact congrArg (fun w => g (i,w)) (hH.2.1 y)
  · intro x
    obtain ⟨a|⟨i,y⟩,rfl⟩ := sur x
    · change (K (1,f a)).val ∈ spine P k
      rw [old]
      exact Or.inl a.property
    change (K (1,g (i,y))).val ∈ spine P k
    rw [block]
    change P.block k i (H (1,y)) ∈ spine P k
    rcases hH.2.2.1 y with h|h
    · exact Or.inl ((P.attaching k i _).mpr h)
    exact Or.inr (mem_iUnion.mpr ⟨i,(H (1,y)).1,congrArg (P.block k i)
      (Prod.ext rfl (Subtype.ext (Eq.symm h)))⟩)
  · rintro t ⟨x,hx⟩ h
    rcases h with h|h
    · exact old t ⟨x,h⟩
    obtain ⟨i,y,e⟩ := mem_iUnion.mp h
    change P.block k i (axis k q y) = x at e
    subst x
    exact (block t (i,axis k q y)).trans
      (congrArg (fun w => g (i,w)) (hH.2.2.2 t (axis k q y) (.inr rfl)))

lemma spineStage (k : ℕ) : spine P k ⊆ P.F (k+1) :=
  (spineRaw P k).trans (rawStage P k)

include hp in
lemma spineIso (k : ℕ) (j : ℤ) :
    IsIso (pushH j (inc p (P.F k) (spineStage P k))) := by
  obtain ⟨H,hH⟩ := shrink P k
  obtain ⟨K,hK⟩ := P.strip k
  have := retractIso p hp (show P.F k ⊆ spine P k from subset_union_left) (spineRaw P k) hH j
  have := retractIso p hp (show P.F k ⊆ raw P k from subset_union_left) (rawStage P k) hK j
  change IsIso (pushH j (inc p (P.F k) (spineRaw P k) ≫ inc p (P.F k) (rawStage P k)))
  unfold pushH
  rw [Functor.map_comp]
  infer_instance

variable [ConnectedSpace D]
include hp in
lemma liftExists : ∃ l, Lifted P p l := by
  choose l h using fun k i => (LayerLift.copies hp (P.embedding k i)).1
  exact ⟨l,h⟩

include hp in
lemma disksUp (k : ℕ) (l : Lifts P (D := D)) (hl : Lifted P p l) :
    ∃ u : disks (Fin (P.count k) × deckGroup p) k ⟶ liftedPair p (spine P k) (P.F k),
      DiskCopies.Attachment u ∧ ∀ i x, (u.map ⟨i,x⟩).val =
        i.2.val (l k i.1 (axis k (P.q k) (coord k x))) := by
  let I := Fin (P.count k)
  let ax := axis k (P.q k)
  let c : I × deckGroup p → HandleData.Disk k → D := fun i => i.2.val ∘ l k i.1 ∘ ax
  have hs (i : I) := (LayerLift.copies hp (P.embedding k i)).2 _ (hl k i).1 (hl k i).2
  have pc (i : I × deckGroup p) x : p (c i x) = P.block k i.1 (ax x) :=
    (i.2.property _).trans (congrFun (hl k i.1).2 _)
  have ca : Continuous ax := continuous_id.prodMk continuous_const
  have cc (i : I × deckGroup p) : Continuous (c i) :=
    i.2.val.continuous.comp ((hl k i.1).1.comp ca)
  have inj : ∀ i j x y, c i x = c j y → i = j ∧ x = y := by
    rintro ⟨i,g⟩ ⟨j,h⟩ x y e
    obtain ⟨rfl,he⟩ := uniqueBlock P k
      (((pc (i,g) x).symm.trans (congrArg p e)).trans (pc (j,h) y))
    have uniq := (hs i).2.2.1 (c (i,h) y) ⟨ax y,(pc (i,h) y).symm⟩
    have gh : g = h := uniq.unique ⟨ax x,e⟩ ⟨ax y,rfl⟩
    exact ⟨congrArg (Prod.mk i) gh,congrArg Prod.fst he⟩
  have cover (y) : y ∈ fullLift p (spine P k) ↔
      y ∈ fullLift p (P.F k) ∨ ∃ i, y ∈ range (c i) := by
    refine or_congr_right ?_
    constructor
    · intro hy
      obtain ⟨i,x,he⟩ := mem_iUnion.mp hy
      obtain ⟨g,⟨w,hw⟩,_⟩ := (hs i).2.2.1 y ⟨ax x,he⟩
      have eq : w = ax x := (P.embedding k i).injective
        (((congrFun (hl k i).2 w).symm.trans (g.property _).symm).trans
          ((congrArg p hw).trans he.symm))
      subst w
      exact ⟨(i,g),x,hw⟩
    · rintro ⟨i,x,rfl⟩
      exact mem_iUnion.mpr ⟨i.1,x,(pc i x).symm⟩
  refine makeAttachment (show P.F k ⊆ spine P k from subset_union_left)
    (spineStage P k) c cc inj ?_ cover ?_
  · intro i x
    change p (c i x) ∈ P.F k ↔ _
    rw [pc,P.attaching]
    exact ⟨by rintro ⟨w,e⟩; exact (congrArg (fun z => ‖z.1.val‖) e).symm.trans w.1.property,
      fun hx => ⟨(⟨x.val,hx⟩,(ax x).2),rfl⟩⟩
  · intro U hu
    have cp := (P202.Topology.covering_to_library hp.1).continuous
    have cl (n) : IsClosed (fullLift p (P.F n)) := (P.closed n).preimage cp
    constructor
    · rintro ⟨V,hV,rfl⟩
      have h := hV.inter (cl (k+1))
      exact ⟨⟨_,h,rfl⟩,fun i => h.preimage (cc i)⟩
    rintro ⟨⟨V,hV,e⟩,hi⟩
    let part (i : I) (g : deckGroup p) := c (i,g) '' (c (i,g) ⁻¹' U)
    have eq : U = U ∩ fullLift p (P.F k) ∪ ⋃ i, ⋃ g, part i g := by
      ext y
      constructor
      · intro hy
        rcases (cover y).mp (hu hy) with h|⟨⟨i,g⟩,x,rfl⟩
        · exact .inl ⟨hy,h⟩
        exact .inr (mem_iUnion₂.mpr ⟨i,g,x,hy,rfl⟩)
      · rintro (h|h)
        · exact h.1
        obtain ⟨i,g,x,hx,rfl⟩ := mem_iUnion₂.mp h
        exact hx
    have closed : IsClosed U := by
      rw [eq,e]
      refine (hV.inter (cl k)).union (isClosed_iUnion_of_finite fun i => ?_)
      have lf : LocallyFinite (part i) :=
        (hs i).2.2.2.1.subset fun g => (image_subset_range _ _).trans (range_comp_subset_range ax (g.val ∘ l k i))
      apply lf.isClosed_iUnion
      intro g
      have := JointTopology.LayerRetract.diskCompact k
      have emb := ca.isClosedEmbedding (show Function.Injective ax from
        fun _ _ h => congrArg Prod.fst h)
      exact (((hs i).2.1 g).comp emb).isClosedMap _ (hi (i,g))
    exact ⟨U,closed,(inter_eq_left.mpr (hu.trans (preimage_mono (spineStage P k)))).symm⟩

include hp in
theorem concentrated : Concentrated P p := by
  obtain ⟨l,hl⟩ := liftExists P p hp
  intro k j hj
  obtain ⟨u,hu,_⟩ := disksUp P p hp k l hl
  have hz := (DiskCopies.copies _ _ _ u hu).2.1 j hj
  have := spineIso P p hp k j
  let a := (asIso (pushH j (inc p (P.F k) (spineStage P k)))).toLinearEquiv
  exact ⟨fun x y => a.symm.injective (hz.elim _ _)⟩

abbrev Orientation (P : Presentation B) := ∀ k, Fin (P.count k) → H (punctured k) k
abbrev DiskClasses (P : Presentation B) := ∀ k, Fin (P.count k) → H (diskPair k) k
abbrev CoreMaps := ∀ k, Fin (P.count k) → (diskPair k ⟶ Q P p k)
abbrev Moduli := ∀ n, Module (MonoidAlgebra ℤ (deckGroup p)) (C P p n)

include hp in
lemma bases (l : Lifts P (D := D)) (hl : Lifted P p l)
    (o : Orientation P) (ho : ∀ k i, IsGenerator ℤ (o k i)) :
    ∃ (z : DiskClasses P) (c : CoreMaps P p),
    (∀ n i, IsGenerator ℤ (z n i) ∧ pushH n (intoLocal n) (z n i) = o n i) ∧
    (∀ n i x, ((c n i).map x).val = l n i (axis n (P.q n) (coord n x))) ∧
    ∃ m : Moduli P p, letI := m
    (∀ n r (x : C P p n), r • x =
      (rep (action p (MonoidHom.id _) (P.F (n+1)) (P.F n)) n).asAlgebraHom r x) ∧
    ∃ b : ∀ n, Module.Basis (Fin (P.count n)) (MonoidAlgebra ℤ (deckGroup p)) (C P p n),
    (∀ n i, b n i = pushH n (c n i) (z n i)) ∧
    ∀ n i (g : deckGroup p), MonoidAlgebra.single g (1 : ℤ) • b n i =
      pushH n (c n i ≫ (pairAction p (P.F (n+1)) (P.F n) g).asHom) (z n i) := by
  choose m hm using fun k : ℕ => Surgery.SDeckHomology.deckModule p
    (MonoidHom.id _) (P.F (k+1)) (P.F k) k
  letI : Moduli P p := m
  have one (k : ℕ) :
      ∃ (z : Fin (P.count k) → H (diskPair k) k)
        (c : Fin (P.count k) → (diskPair k ⟶ Q P p k))
        (b : Module.Basis (Fin (P.count k)) (MonoidAlgebra ℤ (deckGroup p)) (C P p k)),
        (∀ i, IsGenerator ℤ (z i) ∧ pushH k (intoLocal k) (z i) = o k i) ∧
        (∀ i x, ((c i).map x).val = l k i (axis k (P.q k) (coord k x))) ∧
        (∀ i, b i = pushH k (c i) (z i)) ∧
        ∀ i (g : deckGroup p), MonoidAlgebra.single g (1 : ℤ) • b i =
          pushH k (c i ≫ (pairAction p (P.F (k+1)) (P.F k) g).asHom) (z i) := by
    let I := Fin (P.count k)
    let J := I × deckGroup p
    obtain ⟨u,hu,eu⟩ := disksUp P p hp k l hl
    obtain ⟨_,_,inj,gen⟩ := DiskCopies.copies _ _ _ u hu
    obtain ⟨w,hw,gw,d,hd⟩ := gen (fun a => o k a.1) (fun a => ho k a.1)
    let t := inc p (P.F k) (spineStage P k)
    have iso : IsIso (pushH k t) := spineIso P p hp k k
    let z (i : I) := w (i,1)
    let c (i : I) := summand J k (i,1) ≫ u ≫ t
    let v (i : I) : C P p k := pushH k (c i) (z i)
    let act (g : deckGroup p) := (pairAction p (P.F (k+1)) (P.F k) g).asHom
    have shift (i : I) (g : deckGroup p) :
        MonoidAlgebra.single g (1 : ℤ) • v i = pushH k (c i ≫ act g) (z i) := by
      rw [(hm k 0 (v i)).2 g]
      unfold pushH
      rw [CategoryTheory.Functor.map_comp]
      rfl
    let a := (asIso (pushH k t)).toLinearEquiv
    have orbit (i : I) (g : deckGroup p) :
        (d.trans a) (Finsupp.single (i,g) 1) = MonoidAlgebra.single g (1 : ℤ) • v i := by
      have eq : (summand J k (i,g) ≫ u) ≫ t = c i ≫ act g := by
        apply PairMap.ext
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext ((eu (i,g) x).trans (congrArg g.val (eu (i,1) x).symm))
      have wz : w (i,g) = z i := inj.1 ((hw (i,g)).trans (hw (i,1)).symm)
      rw [LinearEquiv.trans_apply,hd,wz,shift,← eq]
      exact pushTwice (summand J k (i,g) ≫ u) t (z i)
    obtain ⟨b,hb⟩ := orbitBasis (G := deckGroup p) (M := C P p k) v (d.trans a) orbit
    exact ⟨z,c,b,fun i => ⟨gw (i,1),hw (i,1)⟩,fun i x => eu (i,1) x,hb,
      fun i g => by rw [hb]; exact shift i g⟩
  choose z c b hz hc hb ht using one
  exact ⟨z,c,hz,hc,m,fun k r x => (hm k r x).1,b,hb,ht⟩

open private gen_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2

lemma endpointGen [DiscreteTopology (Surface 0)] (a b : Surface 0) (hab : a ≠ b)
    (z : H (diskPair 0) 0) (hz : IsGenerator ℤ z) :
    IsGenerator ℤ (restrictPoint ℤ (mem_univ a) 0
      (pushH 0 (HandleSpec.endpoint a) z - pushH 0 (HandleSpec.endpoint b) z)) := by
  let : Subsingleton (diskPair 0).space := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  let R := localPair (Surface 0) a
  let r := pointMap (mem_univ a)
  let u := HandleSpec.endpoint a ≫ r
  let : DiscreteTopology R.space := inferInstanceAs (DiscreteTopology (Surface 0))
  have empty (x : (diskPair 0).space) : x ∉ (diskPair 0).subspace := by
    intro h
    change ‖x.val‖ = 1 at h
    simp [Subsingleton.elim x.val 0] at h
  have iso : IsIso (pushH 0 u) := by
    apply Cocore.neighborhoodIso u (.of_subsingleton _) _ _ (isOpen_discrete _) univ
      isOpen_univ (isOpen_discrete _)
    · intro x hx h
      exact hx ⟨⟨0,by simp⟩,mem_univ _,(show x = a from h).symm⟩
    · exact fun x => ⟨fun h => (h rfl).elim,fun h => (empty x h).elim⟩
    · rw [show (diskPair 0).subspace = ∅ from eq_empty_of_forall_notMem empty]
      exact isOpen_empty
  have hb : pushH 0 (HandleSpec.endpoint b ≫ r) = 0 := by
    apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
    exact fun _ => hab.symm
  change IsGenerator ℤ (pushH 0 r _)
  rw [map_sub,pushTwice,pushTwice,hb]
  change IsGenerator ℤ (pushH 0 u z - 0)
  rw [sub_zero]
  exact (gen_iff ℤ (pushH 0 u) z).mpr hz

lemma localGenerator (k : ℕ) (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ))) (hw : IsGenerator ℤ w)
    (z : H (diskPair k) k) (hz : IsGenerator ℤ z) (x : Surface k) :
    IsGenerator ℤ (restrictPoint ℤ (mem_univ x) k
      (absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w))) := by
  cases k with
  | succ k => exact boundaryGenerator (by omega) e w hw x
  | zero =>
    let h := P202.SpheresDisks.zeroSphereHomeomorph.trans
      (P202.SpheresDisks.diskBoundaryHomeomorph 1).symm
    let : DiscreteTopology (Surface 0) := h.symm.isEmbedding.discreteTopology
    obtain ⟨σ,hσ⟩ := Handles.signedEndpoints e w hw z hz
    change IsGenerator ℤ (restrictPoint ℤ (mem_univ x) 0
      (absoluteToSupported ℤ (Surface 0) 0 (connecting e 1 0 (by decide) w)))
    rw [hσ]
    obtain ⟨b,rfl⟩ := σ.surjective x
    cases b with
    | true => exact endpointGen _ _ (σ.injective.ne (by decide)) z hz
    | false =>
      have hz' : IsGenerator ℤ (-z) := by
        unfold IsGenerator
        simp only [smul_neg]
        exact (Equiv.neg _).bijective.comp hz
      have ht := endpointGen (σ false) (σ true) (σ.injective.ne (by decide)) (-z) hz'
      rwa [map_neg,map_neg,neg_sub_neg] at ht

abbrev RQ (k : ℕ) := liftedPair p (raw P k) (P.F k)
abbrev Label (k : ℕ) := Fin (P.count k) × deckGroup p
abbrev sheet (l : Lifts P (D := D)) (k : ℕ) (a : Label P p k) := a.2.val ∘ l k a.1

variable {P p}
lemma down (l : Lifts P (D := D)) (hl : Lifted P p l) (k : ℕ) (a : Label P p k) x :
    p (sheet P p l k a x) = P.block k a.1 x :=
  (a.2.property _).trans (congrFun (hl k a.1).2 x)

include hp in
lemma different (l : Lifts P (D := D)) (hl : Lifted P p l) (k : ℕ)
    (a b : Label P p k) (x y) (h : sheet P p l k a x = sheet P p l k b y) : a = b := by
  obtain ⟨i,g⟩ := a
  obtain ⟨j,r⟩ := b
  obtain ⟨e,_⟩ := uniqueBlock P k
    (((down l hl k (i,g) x).symm.trans (congrArg p h)).trans (down l hl k (j,r) y))
  change i = j at e
  subst j
  have hs := (LayerLift.copies hp (P.embedding k i)).2 _ (hl k i).1 (hl k i).2
  have u := hs.2.2.1 _ ⟨y,(down l hl k (i,r) y).symm⟩
  have egr : g = r := u.unique ⟨x,h⟩ ⟨y,rfl⟩
  exact congrArg (Prod.mk i) egr

lemma onWall (l : Lifts P (D := D)) (hl : Lifted P p l) (k : ℕ) (a : Label P p k) x :
    p (sheet P p l k a x) ∈ P.F k ↔ ‖x.1.val‖ = 1 := by
  rw [down l hl,P.attaching]
  exact ⟨by rintro ⟨w,rfl⟩; exact w.1.property,fun h => ⟨(⟨x.1.val,h⟩,x.2),rfl⟩⟩

include hp in
lemma openSheet (l : Lifts P (D := D)) (hl : Lifted P p l) (k : ℕ) (a : Label P p k) :
    IsOpen {y : (RQ P p k).space | y.val ∈ sheet P p l k a '' {x | ‖x.1.val‖ < 1}} := by
  classical
  have hs (i) := (LayerLift.copies hp (P.embedding k i)).2 _ (hl k i).1 (hl k i).2
  let rest (i) (g : deckGroup p) :=
    if (i,g) = a then ∅ else range (sheet P p l k (i,g))
  have cl (i) : IsClosed (⋃ g, rest i g) := by
    have lf : LocallyFinite (rest i) := (hs i).2.2.2.1.subset (by
      intro g
      unfold rest
      split
      · exact empty_subset _
      · exact subset_rfl)
    apply lf.isClosed_iUnion
    intro g
    unfold rest
    split
    · exact isClosed_empty
    · exact ((hs i).2.1 g).isClosed_range
  let bad := p ⁻¹' P.F k ∪ ⋃ i, ⋃ g, rest i g
  have cb : IsClosed bad := ((P.closed k).preimage
    (P202.Topology.covering_to_library hp.1).continuous).union (isClosed_iUnion_of_finite cl)
  suffices eq : {y : (RQ P p k).space | y.val ∈ sheet P p l k a '' {x | ‖x.1.val‖ < 1}} =
      (Subtype.val : (RQ P p k).space → D) ⁻¹' badᶜ by
    rw [eq]; exact cb.isOpen_compl.preimage continuous_subtype_val
  ext y
  constructor
  · rintro ⟨x,hx,e⟩ (h|h)
    · exact (ne_of_lt (show ‖x.1.val‖ < 1 from hx)) ((onWall l hl k a x).mp (e.symm ▸ h))
    obtain ⟨i,g,hg⟩ := mem_iUnion₂.mp h
    unfold rest at hg
    split at hg
    · exact hg
    · rename_i ne
      obtain ⟨z,hz⟩ := hg
      exact ne (different hp l hl k (i,g) a z x (hz.trans e.symm))
  · intro h
    have no : p y.val ∉ P.F k := fun hy => h (.inl hy)
    obtain ⟨i,w,hw⟩ := mem_iUnion.mp ((show p y.val ∈ raw P k from y.property).resolve_left no)
    obtain ⟨g,hg,_⟩ := (hs i).2.2.1 y.val ⟨w,hw⟩
    have eq : (i,g) = a := by
      by_contra ne
      exact h (.inr (mem_iUnion₂.mpr ⟨i,g,by unfold rest; rw [ite_eq_right ne]; exact hg⟩))
    change y.val ∈ range (sheet P p l k (i,g)) at hg
    rw [eq] at hg
    obtain ⟨z,hz⟩ := hg
    exact ⟨z,lt_of_le_of_ne z.1.property (fun he =>
      no (hz ▸ (onWall l hl k a z).mpr he)),hz⟩

include hp in
lemma cutRead (l : Lifts P (D := D)) (hl : Lifted P p l) (k : ℕ) (a : Label P p k) :
    let q := P.q k
    let b := sheet P p l k a
    let T : Pair := ⟨(RQ P p k).space,{x | x.val ∉ b '' cocore k q}⟩
    ∃ (r : RQ P p k ⟶ T) (u : Cocore.product k q ⟶ T), r.map = 𝟙 _ ∧
      (∀ x, (u.map x).val = b x) ∧
      ∃ e : IsIso (pushH k u),
      letI := e
      let read := pushH k r ≫ inv (pushH k u) ≫ pushH k (Cocore.normal k q)
      ∀ d : Label P p k, ∀ c : diskPair k ⟶ RQ P p k,
        (∀ x, (c.map x).val = sheet P p l k d (axis k q (coord k x))) →
        ∀ z : H (diskPair k) k,
          (d = a → read (pushH k c z) = pushH k (intoLocal k) z) ∧
          (d ≠ a → read (pushH k c z) = 0) := by
  intro q b T
  have emb : IsClosedEmbedding b :=
    ((LayerLift.copies hp (P.embedding k a.1)).2 _ (hl k a.1).1 (hl k a.1).2).2.1 a.2
  let Z := b '' cocore k q
  let r : RQ P p k ⟶ T := ⟨𝟙 _,by
    intro x hx
    change x.val ∉ Z
    rintro ⟨y,hy,e⟩
    have h := (onWall l hl k a y).mp (by rw [show sheet P p l k a y = x.val from e]; exact hx)
    change y.1.val = 0 at hy
    simp [hy] at h⟩
  have inside (x) : p (b x) ∈ raw P k :=
    Or.inr (mem_iUnion.mpr ⟨a.1,x,(down l hl k a x).symm⟩)
  let u : Cocore.product k q ⟶ T :=
    ⟨TopCat.ofHom ⟨fun x => ⟨b x,inside x⟩,emb.continuous.subtype_mk _⟩,by
      intro x hx
      change b x ∉ Z
      rintro ⟨y,hy,h⟩
      exact hx (emb.injective h ▸ hy)⟩
  have eu : IsEmbedding u.map := IsEmbedding.of_comp u.map.hom.continuous
    (continuous_subtype_val : Continuous (Subtype.val : T.space → D)) emb.isEmbedding
  let U := {x : Handle k q | ‖x.1.val‖ < 1}
  have iso : IsIso (pushH k u) := by
    have ho : IsOpen U := isOpen_lt continuous_fst.subtype_val.norm continuous_const
    apply Cocore.neighborhoodIso u eu _ _ _ U ho
    · have eq : u.map '' U = {y : (RQ P p k).space | y.val ∈ b '' U} := by
        ext y
        exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx,congrArg Subtype.val e⟩,
          fun ⟨x,hx,e⟩ => ⟨x,hx,Subtype.ext e⟩⟩
      rw [eq]
      exact openSheet hp l hl k a
    · intro y hy
      change y.val ∉ Z
      rintro ⟨x,hx,e⟩
      change x.1.val = 0 at hx
      exact hy ⟨x,by change ‖x.1.val‖ < 1; simp [hx],Subtype.ext e⟩
    · exact fun x => ⟨fun h e => h ⟨x,e,rfl⟩,fun h => u.mapsTo h⟩
    · exact isOpen_ne_fun continuous_fst.subtype_val continuous_const
    · exact (emb.isClosedMap _ (isClosed_eq continuous_fst.subtype_val continuous_const)).isOpen_compl.preimage
        continuous_subtype_val
  refine ⟨r,u,rfl,fun _ => rfl,iso,?_⟩
  intro read d c hc z
  constructor
  · intro h
    subst d
    apply Cocore.evaluate
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    exact fun x => Subtype.ext (hc x)
  · intro ne
    have hz : pushH k (c ≫ r) = 0 := by
      apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
      intro x
      change (c.map x).val ∉ Z
      rintro ⟨y,_,e⟩
      exact ne (different hp l hl k d a _ y ((hc x).symm.trans e.symm))
    change (pushH k c ≫ pushH k r ≫ inv (pushH k u) ≫ pushH k (Cocore.normal k q)) z = 0
    unfold pushH at hz ⊢
    rw [← Category.assoc,← Functor.map_comp,hz,Limits.zero_comp]
    rfl

variable (P p)
abbrev cutIn (k : ℕ) : RQ P p k ⟶ Q P p k := inc p (P.F k) (rawStage P k)
include hp in
lemma cutIso (k : ℕ) : IsIso (pushH k (cutIn P p k)) := by
  obtain ⟨K,hK⟩ := P.strip k
  exact retractIso p hp (show P.F k ⊆ raw P k from subset_union_left) (rawStage P k) hK k

lemma attachingClass (e : Evidence P p) (k : ℕ) (u : diskPair (k+1) ⟶ Q P p (k+1))
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ)))
    (y : Surface k → D)
    (hy : ∃ H : ContinuousMap (unitInterval × Surface k) D,
      (∀ x, H (0,x) = (u.map x.val).val) ∧ (∀ x, H (1,x) = y x) ∧
      ∀ z, p (H z) ∈ P.F (k+1)) (hr : ∀ x, p (y x) ∈ raw P k) :
    ∃ (t : supportedPair (Surface k) univ ⟶ RQ P p k)
      (h : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1)))),
      (∀ x, (t.map x).val = y x) ∧
      boundary P p e k (pushH (↑(k+1 : ℕ)) u w) =
        pushH k (cutIn P p k) (pushH k t (absoluteToSupported ℤ (Surface k) k
          (connecting h (↑(k+1 : ℕ)) k (by simp) w))) := by
  obtain ⟨H,h₀,h₁,hF⟩ := hy
  let a : supportedPair (Surface k) univ ⟶ Q P p k :=
    ⟨TopCat.ofHom ⟨fun x => ⟨(u.map x.val).val,u.mapsTo x.property⟩,
      (continuous_subtype_val.comp (u.map.hom.continuous.comp continuous_subtype_val)).subtype_mk _⟩,
     fun x hx => False.elim (hx (mem_univ x))⟩
  have cy : Continuous y := (funext h₁) ▸
    (H.continuous.comp (continuous_const.prodMk continuous_id) :
      Continuous (fun x => H (1,x)))
  let t : supportedPair (Surface k) univ ⟶ RQ P p k :=
    ⟨TopCat.ofHom ⟨fun x => ⟨y x,hr x⟩,cy.subtype_mk _⟩,fun x hx => (hx (mem_univ x)).elim⟩
  let motion : P202Specs.PrismHomotopy.PairHomotopy a (t ≫ cutIn P p k) :=
    ⟨⟨⟨fun z => ⟨H z,hF z⟩,H.continuous.subtype_mk _⟩,
      fun x => Subtype.ext (h₀ x),fun x => Subtype.ext (h₁ x)⟩,
      fun _ x => (x.property (mem_univ x.val)).elim⟩
  have agree : pushH k a = pushH k (t ≫ cutIn P p k) :=
    (Singular.relativeHomology_conditional ℤ ℤ motion k).1
  let A := stageSet p (P.F (k+2)) (P.F k)
  let V := stageSet p (P.F (k+2)) (P.F (k+1))
  have sub : A ⊆ V := fun _ hx => P.mono (Nat.le_succ k) hx
  obtain ⟨h,hh⟩ := HandleBoundary.attaching sub (e k) _ u
  refine ⟨t,h,fun _ => rfl,?_⟩
  let i : ℤ := ↑(k+1 : ℕ)
  let f := dropOuter P p k
  have eq := hh i k (by simp [i])
  unfold boundary
  rw [pushTwice,← agree,pushAbsolute,ModuleCat.comp_apply]
  change pushH k f ((homologyMap (relativeMap HandleBoundary.K u) i ≫ connecting (e k) i k _) w) = _
  rw [eq,ModuleCat.comp_apply]
  change homologyMap (relativeMap HandleBoundary.K f) _
    (homologyMap (HandleBoundary.K.map u.restrict ≫ projection HandleBoundary.K
      (subspacePair A V)) k (connecting h i k (by simp [i]) w)) = _
  rw [← ModuleCat.comp_apply,← homologyMap_comp,Category.assoc,projection_map,
    ← Category.assoc,← HandleBoundary.K.map_comp]
  rfl

lemma inCut (l : Lifts P (D := D)) (hl : Lifted P p l) (k : ℕ) (a : Label P p k)
    (c : diskPair k ⟶ Q P p k)
    (hc : ∀ x, (c.map x).val = sheet P p l k a (axis k (P.q k) (coord k x))) :
    ∃ d : diskPair k ⟶ RQ P p k, d ≫ cutIn P p k = c ∧
      ∀ x, (d.map x).val = sheet P p l k a (axis k (P.q k) (coord k x)) := by
  have h (x) : p (c.map x).val ∈ raw P k := by
    rw [hc,down l hl]
    exact Or.inr (mem_iUnion.mpr ⟨a.1,_,rfl⟩)
  exact ⟨⟨TopCat.ofHom ⟨fun x => ⟨(c.map x).val,h x⟩,
    (continuous_subtype_val.comp c.map.hom.continuous).subtype_mk _⟩,c.mapsTo⟩,rfl,hc⟩

set_option maxHeartbeats 1700000 in
include hp in
theorem calculation (e : Evidence P p) : Calculation P p e := by
  refine ⟨liftExists P p hp,?_⟩
  intro l hl o ho
  obtain ⟨z,c,hz,ec,m,hm,b,hb,shift⟩ := bases P p hp l hl o ho
  letI : Moduli P p := m
  refine ⟨z,c,hz,ec,m,hm,b,hb,?_⟩
  intro k u w hw y H hy face
  obtain ⟨t,h,ht,eq⟩ := attachingClass P p e k u w y H hy
  refine ⟨h,?_⟩
  intro v i g U f hf α ha
  let a : Label P p k := (i,g)
  let q := P.q k
  let L := sheet P p l k a
  have emb : IsClosedEmbedding L :=
    ((LayerLift.copies hp (P.embedding k i)).2 _ (hl k i).1 (hl k i).2).2.1 g
  have ht' : (fun x => (t.map x).val) = y := funext ht
  obtain ⟨r,d,hr,hd,iso,eval⟩ := cutRead hp l hl k a
  have := iso
  let read := pushH k r ≫ inv (pushH k d) ≫ pushH k (Cocore.normal k q)
  have face' (x : Surface k) (a' : Handle k q) (h₁ : a' ∈ cocore k q)
      (h₂ : (t.map x).val = L a') : a' ∈ belt k q :=
    face x i a' ((congrArg p ((ht x).symm.trans h₂)).trans (down l hl k a a')) h₁
  letI : T2Space (Surface k) := (P202.SpheresDisks.diskBoundaryHomeomorph (k+1)).symm.t2Space
  choose s hs using fun x : U =>
    signedOfGenerator (α x) (localGenerator k h w hw (z k i) (hz k i).1 x.val)
  obtain ⟨σ,hσ⟩ := signedOfGenerator (BeltCount.standard k) (ho k i)
  have := surfaceCompact k
  have count := BeltCount.count (p := p) (V := raw P k) (A := P.F k) L emb
    (openSheet hp l hl k a) r d hr hd iso t face'
  have run (j : Surface k → D) (hj : (fun x => (t.map x).val) = j) :
      ∀ F : Surface k → E k, (∀ x a, j x = L a → F x = a.1.val) →
      ∀ A : ∀ x : {x | j x ∈ L '' belt k q}, Chart k x.val,
      (∀ x, BeltCount.transverse (A x) F) →
      ∀ S : {x | j x ∈ L '' belt k q} → ℤˣ,
      (∀ x, Signed ℤ (A x) (S x) (restrictPoint ℤ (mem_univ x.val) k v)) →
      let U' := {x | j x ∈ L '' belt k q}
      ∃ (fin : U'.Finite) (R : U' → E k ≃L[ℝ] E k),
      (∀ x, Germ (F ∘ (A x).e) (R x)) ∧
      letI := fin.fintype
      read (pushH k t v) = (∑ x : U', (S x).val * σ.val * LinearSignSpec.sign (R x)) • o k i := by
    subst j
    intro F hF A hA S hS
    exact count F hF A hA v (o k i) S σ hS hσ
  obtain ⟨fin,R,hR,sum⟩ := run y ht' f hf α ha s hs
  refine ⟨fin,s,σ,R,hσ,fun x => ⟨hs x,hR x⟩,?_⟩
  have := cutIso P p hp k
  let back := inv (pushH k (cutIn P p k))
  have cancel (x) : back (pushH k (cutIn P p k) x) = x :=
    (asIso (pushH k (cutIn P p k))).toLinearEquiv.symm_apply_apply x
  let readFull := back ≫ read
  have values (j : Fin (P.count k)) (g' : deckGroup p) :
      ((j,g') = (i,g) → readFull (MonoidAlgebra.single g' (1 : ℤ) • b k j) = o k i) ∧
      ((j,g') ≠ (i,g) → readFull (MonoidAlgebra.single g' (1 : ℤ) • b k j) = 0) := by
    let c' := c k j ≫ (pairAction p (P.F (k+1)) (P.F k) g').asHom
    obtain ⟨d',ed',hd'⟩ := inCut P p l hl k (j,g') c' (fun x => congrArg g'.val (ec k j x))
    have val := eval (j,g') d' hd' (z k j)
    have same : readFull (MonoidAlgebra.single g' (1 : ℤ) • b k j) = read (pushH k d' (z k j)) := by
      rw [shift]
      change read (back (pushH k c' (z k j))) = _
      rw [← ed',← pushTwice,cancel]
    rw [same]
    refine ⟨fun h => (val.1 h).trans ?_,val.2⟩
    rw [(hz k j).2,show j = i from congrArg Prod.fst h]
  apply (zgen (ho k i)).1
  refine (extract (b k) readFull.hom.toAddMonoidHom i g (o k i) values _).symm.trans ?_
  change read (back (boundary P p e k (pushH _ u w))) = _
  rw [eq,cancel]
  exact sum

theorem handleHomology : result := by
  intro B D _ _ _ _ _ P p hp
  have hc := concentrated P p hp
  exact ⟨hc,exactS P p,comparison P p hp hc _,calculation P p hp _⟩

end IndexGeometry.TOP08.HandleHomology
