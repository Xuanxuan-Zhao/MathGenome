import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result7_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.FinitePowers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_9
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP05.Coordinate
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointTopology.Bundles Projective
open Cohomology OrientationSpec IncidenceSpec IndexGeometry.TOP05.Multiplicative FinitePowersSpec
open ExactSpec Sequential CoordinateSpec SpaceBridge
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {r : ℕ} {M : ProjectiveModel} {E : Theory.{0}}

open FinitePowers (truncate enlarge inclPlus inclusionMap)
variable {Y : ∀ n : Exp r, Stage n} {T : ∀ n, Term M E (Y n)}
  {R : RingData E M.zeroCW} {x : ComplexOrientation M E R.one}

lemma up (r k : ℕ) : bound r k ≤ bound r (k+1) := fun _ => Nat.le_succ _
abbrev stepMap (Y : ∀ n : Exp r, Stage n) (k : ℕ) :=
  inclPlus (Y _) (Y _) (up r k)

lemma trunc {k : ℕ} (hp : ∀ n, Polynomial R x (T n))
    (ht : ∀ n m (h : n ≤ m), Truncation h (T n) (T m)) (q : ℤ) :
    let p := E.pull q (X := stageObj Y k) (Y := stageObj Y (k+1)) (stepMap Y k)
    Function.Surjective p ∧ ∀ c, p (evaluate (T _) q c) =
      evaluate (T _) q (truncate (up r k) c) := by
  obtain ⟨f,hf,h⟩ := FinitePowers.restriction_formula (hp _) (ht _ _ (up r k))
  have e : f = inclusionMap (Y _) (Y _) (up r k) := by
    ext z
    apply (Y _).chart.injective
    funext i
    exact (hf z i).trans (FinitePowers.inclusion_chart _ _ _).symm
  subst f
  exact h q

lemma solve {A : ℕ → Type} [∀ i, AddCommGroup (A i)] (p : ∀ i, A (i+1) →+ A i)
    (h : ∀ i, Function.Surjective (p i)) (b : ∀ i, A i) :
    ∃ a : ∀ i, A i, ∀ i, a i - p i (a (i+1)) = b i := by
  choose g hg using h
  let a : ∀ i, A i := Nat.rec 0 fun i z => g i (z - b i)
  refine ⟨a,fun i => ?_⟩
  change a i - p i (g i (a i - b i)) = _
  rw [hg,sub_sub_cancel]

def height (a : Exp r) := Finset.univ.sup a
lemma fits (a : Exp r) (i : Fin r) : a i ≤ height a := Finset.le_sup (Finset.mem_univ i)
def pack (a : Exp r) {k : ℕ} (h : height a ≤ k) : Box (bound r k) :=
  fun i => ⟨a i,Nat.lt_succ_of_le ((fits a i).trans h)⟩

lemma glue {q : ℤ} (b : ∀ k, Coeff M E (bound r k) q)
    (hb : ∀ k, truncate (up r k) (b (k+1)) = b k) :
    ∃ c : Series M E r q, ∀ k, cut c = b k := by
  let c : Series M E r q := fun a => b (height a) (pack a le_rfl)
  have H (a : Exp r) (k) (h : height a ≤ k) : c a = b k (pack a h) := by
    induction k,h using Nat.le_induction with
    | base => rfl
    | succ k h ih => exact ih.trans (congrFun (hb k) (pack a h)).symm
  refine ⟨c,fun k => ?_⟩
  funext a
  exact H (powers a) k (Finset.sup_le fun i _ => Nat.le_of_lt_succ (a i).isLt)

def Complete (E : Theory.{0}) (A : ℕ → CW.{0}) (Z : CW.{0})
    (i : ∀ k, BasedMap (A k).val (A (k+1)).val)
    (j : ∀ k, BasedMap (A k).val Z.val) : Prop :=
  ∀ q, let p := fun k => E.pull q (X := A k) (Y := Z) (j k)
       Function.Injective (fun z k => p k z) ∧
       ∀ b : ∀ k, E.H q (A k),
         (∀ k, E.pull q (X := A k) (Y := A (k+1)) (i k) (b (k+1)) = b k) →
          ∃ z, ∀ k, p k z = b k

lemma seriesEquiv (hp : ∀ n, Polynomial R x (T n))
    (ht : ∀ n m (h : n ≤ m), Truncation h (T n) (T m))
    {Z : CW.{0}} {j : ∀ k, BasedMap (stageObj Y k).val Z.val}
    (hj : ∀ k, (j (k+1)).comp (stepMap Y k) = j k)
    (H : Complete E (stageObj Y) Z (stepMap Y) j) (q : ℤ) :
    ∃ e : Series M E r q ≃+ E.H q Z, ∀ k c,
    E.pull q (X := stageObj Y k) (Y := Z) (j k) (e c) =
    evaluate (T (bound r k)) q (cut c) := by
  let p := fun k => E.pull q (X := stageObj Y k) (Y := Z) (j k)
  choose f hf using fun c : Series M E r q =>
    (H q).2 (fun k => evaluate (T (bound r k)) q (cut c))
      (fun k => (trunc hp ht q (k := k)).2 (cut c))
  have inj : Function.Injective f := by
    intro c d h
    have eq (k) : (cut c : Coeff M E (bound r k) q) = cut d :=
      ((hp _).2.2.2.2 q).1 (by rw [← hf,← hf,h])
    funext a
    exact congrFun (eq (height a)) (pack a le_rfl)
  have sur : Function.Surjective f := by
    intro z
    choose b hb using fun k => ((hp (bound r k)).2.2.2.2 q).2 (p k z)
    have compat (k) : truncate (up r k) (b (k+1)) = b k := by
      apply ((hp _).2.2.2.2 q).1
      rw [← (trunc hp ht q).2,hb,hb]
      exact DFunLike.congr_fun ((E.composition q (X := stageObj Y k)
        (Y := stageObj Y (k+1)) (Z := Z) (stepMap Y k) (j (k+1))).symm.trans
          (by rw [hj])) z
    obtain ⟨c,hc⟩ := glue b compat
    refine ⟨c,(H q).1 (funext fun k => (hf c k).trans ?_)⟩
    rw [hc]
    exact hb k
  refine ⟨{ Equiv.ofBijective f ⟨inj,sur⟩ with map_add' := ?_ },fun k c => hf c k⟩
  intro c d
  apply (H q).1
  funext k
  change p k (f (c+d)) = p k (f c + f d)
  have eq (v) : p k (f v) = _ := hf v k
  rw [map_add,eq,eq,eq]
  simp only [evaluate,CoordinateSpec.cut,Pi.add_apply,map_add,Finset.sum_add_distrib]

section Stable
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec TelescopeSpec
open Exactness (fm free)
variable [p : Preadditive H.{0}]

lemma detect {D : J.{0} ⥤ H.{0}} {c : Cocone D} (hc : Tel D c)
    (F : ConvenientSpectrum.{0}) (q : ℤ)
    (sur : ∀ i, Function.Surjective
      (fun a : D.obj (next i) ⟶ L.obj (levelShift q F) => D.map (step i) ≫ a))
    (z : c.pt ⟶ L.obj (levelShift (q+1) F)) (hz : ∀ i, c.ι.app i ≫ z = 0) : z = 0 := by
  obtain ⟨X,Y,f,a,b,t,⟨ha⟩,⟨hb⟩,hf,ht⟩ := hc
  obtain ⟨_,s,hs,_⟩ := JointGeometry.StableExact.representedCofiberExact.{0}
  have hit := (s X F q).surjective
  letI : Preadditive H.{0} := p
  let B := L.obj (levelShift q F)
  have onto : Function.Surjective (fun y : L.obj Y ⟶ B => L.map f ≫ y) := by
    intro w
    obtain ⟨u,hu⟩ := Telescope.deltaSurj (D := D) B sur (fun i => a i ≫ w)
    let v := Cofan.IsColimit.desc hb u
    have hv (i) : b i ≫ v = u i := Cofan.IsColimit.fac hb u i
    refine ⟨v,Cofan.IsColimit.hom_ext ha _ _ ?_⟩
    intro i
    change a i ≫ L.map f ≫ v = a i ≫ w
    rw [← Category.assoc,hf,Preadditive.sub_comp,hv,Category.assoc,hv]
    exact congrFun hu i
  let g := L.map (convenientCofiberInclusion f)
  have zero : g ≫ t.hom ≫ z = 0 := by
    apply Cofan.IsColimit.hom_ext hb
    intro i
    change b i ≫ _ = b i ≫ _
    rw [← Category.assoc g,← Category.assoc,show b i ≫ g ≫ t.hom = _ from ht i,hz,comp_zero]
  obtain ⟨_,e₂,e₃⟩ := Triangles.exactness p f
  let C := L.obj (levelShift (q+1) F)
  obtain ⟨w,hw⟩ := ((e₂ C).1 (t.hom ≫ z)).mp zero
  obtain ⟨v,rfl⟩ := hit w
  obtain ⟨u,rfl⟩ := onto v
  apply (cancel_epi t.hom).mp
  rw [comp_zero,← hw]
  exact ((e₃ C).1 _).mpr ⟨s Y F q u,(hs f F q u).symm⟩

end Stable

open TriangleSpec TelescopeSpec JointGeometry.StableModels JointGeometry.StableModels.Specs
open Exactness (fm free)
lemma complete (rep : Represented E) (A : ℕ → CW.{0}) (Z : CW.{0})
    (i : ∀ k, BasedMap (A k).val (A (k+1)).val)
    (j : ∀ k, BasedMap (A k).val Z.val)
    (comm : ∀ k, (j (k+1)).comp (i k) = j k)
    (emb : ∀ k, Topology.IsClosedEmbedding (j k).hom)
    (cover : ∀ z : Z.val, ∃ k, z ∈ Set.range (j k).hom)
    (finalTop : ∀ s : Set Z.val, (∀ k, IsClosed ((j k).hom ⁻¹' s)) → IsClosed s)
    (sur : ∀ q k, Function.Surjective (E.pull q (X := A k) (Y := A (k+1)) (i k))) :
    Complete E A Z i j := by
  obtain ⟨p,F,e,he⟩ := rep
  letI := p
  let m : ∀ k, free (A k) ⟶ free (A (k+1)) := fun k => fm (i k)
  let down : J.{0} ⥤ ℕ := (show Monotone (ULift.down : J.{0} → ℕ) from fun _ _ h => h).functor
  let D := down ⋙ CategoryTheory.Functor.ofSequence m
  have hm (k : J.{0}) : D.map (step k) = m k.down :=
    CategoryTheory.Functor.ofSequence_map_homOfLE_succ m k.down
  let l : ∀ k, D.obj k ⟶ free Z := fun k => fm (j k.down)
  have hl : ∀ k, D.map (step k) ≫ l (next k) = l k := by
    intro k
    rw [hm]
    change m k.down ≫ fm (j (k.down+1)) = fm (j k.down)
    rw [← comm k.down]
    apply ObjectProperty.hom_ext
    exact (suspensionSpectrumStrictAdjunction (A k.down).val _).injective rfl
  let c : Cocone D := ⟨free Z,⟨l,by
    intro a b f
    refine Telescope.natural (F := D) (G := (Functor.const _).obj (free Z)) l ?_ f
    intro k
    exact (hl k).trans (Category.comp_id _).symm⟩⟩
  have tel : Tel (D ⋙ L) (L.mapCocone c) :=
    Telescope.cwUnions D c (fun k => ⟨space (A k.down),rfl⟩) ⟨space Z,rfl⟩
      (fun k => emb k.down) (fun z => (cover z).elim
        fun k h => ⟨⟨k⟩,h⟩) (fun s h => finalTop s fun k => h ⟨k⟩)
  intro q
  constructor
  · obtain ⟨q,rfl⟩ : ∃ t : ℤ, q = t+1 := ⟨q-1,by omega⟩
    intro x y h
    apply (e _ Z).injective
    apply sub_eq_zero.mp
    apply detect tel F q
    · intro k a
      obtain ⟨b,rfl⟩ := (e q (A k.down)).surjective a
      obtain ⟨v,rfl⟩ := sur q k.down b
      refine ⟨e q (A (k.down+1)) v,?_⟩
      change L.map (D.map (step k)) ≫ _ = _
      rw [hm]
      exact (he _ _ _).symm
    · intro k
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr ((he _ (j k.down) x).symm.trans
        ((congrArg (e _ (A k.down)) (congrFun h k.down)).trans (he _ _ y)))
  · intro b hb
    obtain ⟨z,hz⟩ := Telescope.factor tel (fun k => e q (A k.down) (b k.down)) (by
      intro k
      change _ = L.map (D.map (step k)) ≫ _
      rw [hm]
      exact (congrArg (e q (A k.down)) (hb k.down).symm).trans (he _ _ _))
    obtain ⟨v,rfl⟩ := (e q Z).surjective z
    exact ⟨v,fun k => (e q (A k)).injective ((he q (j k) v).trans (hz ⟨k⟩))⟩

open Set Topology P202.Cellular
open private compact_meets_finitely_many_cells from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
open private continuous_from_kification_id compactlyGenerated_kification continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
namespace Rectangles
open PageProducts.ProductCW (disk disk_open split_emb split_surj)
variable (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
def K : TopCat.{0} := @TopCat.of (A × B) (TopologicalSpace.compactlyGenerated.{0} (A × B))
lemma forget : Continuous (X := K A B) (Y := A × B) id :=
  @continuous_from_kification_id.{0} (A × B) _
lemma lift {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (f : D → A × B) (h : Continuous f) : Continuous (Y := K A B) f :=
  @continuous_to_kification.{0} (A × B) _ (CompHaus.of D) ⟨f,h⟩

variable [CWStructure A] [CWStructure B]
abbrev Lab := Σ n, Cell A n
abbrev Rect (n : ℕ) := {c : Lab A × Lab B // n = c.1.1 + c.2.1}
def pair (c : Lab A × Lab B) : Σ n, Rect A B n := ⟨_,c,rfl⟩
@[instance_reducible] def cells : CellStructure (K A B) where
  Cell := Rect A B
  characteristic _ c :=
    let f := ((characteristic A _ c.val.1.2).prodMap (characteristic B _ c.val.2.2)).comp
      ⟨(disk c.property).symm,(disk c.property).symm.continuous⟩
    ⟨f,lift A B f f.continuous⟩
attribute [local instance] cells

lemma rect (n) (c : Rect A B n) (z : K A B) :
    z ∈ openCell (K A B) n c ↔
      z.1 ∈ openCell A _ c.val.1.2 ∧ z.2 ∈ openCell B _ c.val.2.2 := by
  let f := interiorMap A _ c.val.1.2
  let g := interiorMap B _ c.val.2.2
  change z ∈ range (Prod.map f g ∘ PageProducts.ProductCW.split c.property) ↔ _
  rw [Function.Surjective.range_comp (split_surj _)]
  constructor
  · rintro ⟨⟨u,v⟩,e⟩
    exact ⟨⟨u,congrArg Prod.fst e⟩,⟨v,congrArg Prod.snd e⟩⟩
  · rintro ⟨⟨u,h⟩,⟨v,k⟩⟩
    exact ⟨(u,v),Prod.ext h k⟩

lemma locate (a : A) : ∃ c : Lab A, a ∈ openCell A c.1 c.2 := by
  obtain ⟨i,x,hx⟩ := mem_iUnion₂.mp ((CWStructure.cover (X := A)).ge (mem_univ a))
  exact ⟨⟨i,x⟩,hx⟩

lemma unique {a : A} (c d : Lab A)
    (h : a ∈ openCell A c.1 c.2) (g : a ∈ openCell A d.1 d.2) : c = d :=
  Classical.byContradiction fun e => disjoint_left.mp
    (CWStructure.disjoint_interiors (mem_univ c) (mem_univ d) e) h g

lemma level {n : ℕ} (c : Cell A n) (u : Disk n) :
    ∃ d : Lab A, characteristic A n c u ∈ openCell A d.1 d.2 ∧
      d.1 ≤ n ∧ (d.1 = n → u.val ∈ OpenDisk n) := by
  by_cases h : u.val ∈ OpenDisk n
  · exact ⟨⟨n,c⟩,⟨⟨_,h⟩,rfl⟩,le_rfl,fun _ => h⟩
  have a := u.property
  simp only [Disk,OpenDisk,Metric.mem_closedBall,Metric.mem_ball,dist_zero_right,not_lt] at a h
  have l : u.val ∈ P202.Cellular.Sphere n := by
    simpa only [P202.Cellular.Sphere,Metric.mem_sphere,dist_zero_right] using le_antisymm a h
  have t := CWStructure.boundary_lands n c (mem_univ ⟨_,l⟩)
  simp only [skeletonLT,mem_iUnion] at t
  obtain ⟨i,hi,d,hd⟩ := t
  exact ⟨⟨i,d⟩,hd,hi.le,fun e => absurd e hi.ne⟩

lemma finiteCover (s : Set (K A B)) (hs : IsCompact s) :
    ∃ F : Finset (Σ n, Cell (K A B) n), s ⊆ ⋃ d ∈ F, openCell (K A B) d.1 d.2 := by
  have U := compact_meets_finitely_many_cells _ (hs.image (forget A B).fst)
  have V := compact_meets_finitely_many_cells _ (hs.image (forget A B).snd)
  refine ⟨((U.prod V).image (pair A B)).toFinset,?_⟩
  intro z hz
  obtain ⟨a,ha⟩ := locate A z.1
  obtain ⟨b,hb⟩ := locate B z.2
  refine mem_iUnion₂.mpr ⟨pair A B (a,b),?_,(rect A B _ _ _).mpr ⟨ha,hb⟩⟩
  exact Set.Finite.mem_toFinset _ |>.mpr ⟨(a,b),⟨⟨_,⟨z,hz,rfl⟩,ha⟩,⟨_,⟨z,hz,rfl⟩,hb⟩⟩,rfl⟩

lemma build : Nonempty (CWStructure (K A B)) := by
  letI : T2Space (K A B) := T2Space.of_injective_continuous (X := K A B) (Y := A × B) (f := id) (fun _ _ e => e) (forget A B)
  letI : UCompactlyGeneratedSpace.{0} (K A B) := @compactlyGenerated_kification.{0} (A × B) _
  suffices ∃ C : CWStructure (K A B), C.toCellStructure = cells A B from ⟨this.choose⟩
  apply P202.Topology.weakCWConstructor
  · intro n c
    change Rect A B n at c
    exact IsEmbedding.of_comp ((characteristic (K A B) n c).continuous.comp
      (PageProducts.ProductCW.interior_emb n).continuous) (forget A B)
      (((CWStructure.interior_embedding _ c.val.1.2).prodMap
        (CWStructure.interior_embedding _ c.val.2.2)).comp (split_emb c.property))
  · rintro ⟨n,⟨a,rfl⟩⟩ _ ⟨m,⟨b,rfl⟩⟩ _ h
    apply disjoint_left.mpr
    intro z hz gz
    obtain ⟨l,r⟩ := (rect A B _ ⟨a,rfl⟩ z).mp hz
    obtain ⟨s,t⟩ := (rect A B _ ⟨b,rfl⟩ z).mp gz
    exact h (congrArg (pair A B) (Prod.ext (unique A _ _ l s) (unique B _ _ r t)))
  · apply eq_univ_of_forall
    intro z
    obtain ⟨a,ha⟩ := locate A z.1
    obtain ⟨b,hb⟩ := locate B z.2
    exact mem_iUnion₂.mpr ⟨_,⟨(a,b),rfl⟩,(rect A B _ _ z).mpr ⟨ha,hb⟩⟩
  · intro n c w _
    change Rect A B n at c
    let u := (disk c.property).symm (boundaryInclusion n w)
    obtain ⟨a,ha,la,ea⟩ := level A c.val.1.2 u.1
    obtain ⟨b,hb,lb,eb⟩ := level B c.val.2.2 u.2
    have lt : a.1+b.1 < n := by
      have e := c.property
      by_contra hn
      have ho := (disk_open c.property u.1 u.2).mpr ⟨ea (by omega),eb (by omega)⟩
      rw [Prod.mk.eta,show disk c.property u = boundaryInclusion n w from
        (disk c.property).apply_symm_apply _] at ho
      exact (ne_of_lt (Metric.mem_ball.mp ho)) (Metric.mem_sphere.mp w.property)
    exact mem_iUnion.mpr ⟨_,mem_iUnion₂.mpr ⟨lt,⟨(a,b),rfl⟩,(rect A B _ _ _).mpr ⟨ha,hb⟩⟩⟩
  · exact fun n c => finiteCover A B _ (isCompact_range (characteristic _ n c).continuous)
  · intro s
    refine ⟨fun h n c => h.preimage (characteristic _ n c).continuous,fun h => ?_⟩
    apply UCompactlyGeneratedSpace.isClosed
    intro D f
    obtain ⟨F,hF⟩ := finiteCover A B _ (isCompact_range f.continuous)
    let g := fun d : Σ n, Cell (K A B) n => characteristic (K A B) d.1 d.2
    have eq : f ⁻¹' s = f ⁻¹' (⋃ d ∈ F, g d '' (g d ⁻¹' s)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨d,hd,v,hv⟩ := mem_iUnion₂.mp (hF (mem_range_self (f := f) z))
        have e : g d (interiorInclusion _ v) = f z := hv
        exact mem_iUnion₂.mpr ⟨d,hd,_,show g d _ ∈ s by rw [e]; exact hz,e⟩
      · intro hz
        obtain ⟨d,_,v,hv,e⟩ := mem_iUnion₂.mp hz
        change f z ∈ s
        exact e ▸ (show g d v ∈ s from hv)
    rw [eq]
    exact (isClosed_biUnion_finset fun d _ =>
      ((h d.1 d.2).isCompact.image (g d).continuous).isClosed).preimage f.continuous
end Rectangles

abbrev CPinf := LineSpaces.Infinite ℂ
open Grass.Schubert
lemma products (r : ℕ) : ∃ Z : ProductSpace r, Nonempty (CWStructure Z.X) := by
  obtain ⟨D,_⟩ := ordinary ℂ
  letI : CWStructure CPinf := (D 1).cw
  induction r with
  | zero =>
    letI : CWStructure (PUnit : Type) := Incidence.pointCells.choose
    let e : (PUnit : Type) ≃ (Fin 0 → CPinf) :=
      ⟨fun _ i => i.elim0,fun _ => PUnit.unit,fun _ => rfl,
        fun _ => funext fun i => i.elim0⟩
    exact ⟨⟨TopCat.of (PUnit : Type),Incidence.plusObj _,e,fun i => i.elim0,
      fun _ _ _ _ _ _ => continuous_of_const fun _ _ => Subsingleton.elim _ _⟩,
      ⟨inferInstance⟩⟩
  | succ r ih =>
    obtain ⟨Z,⟨c⟩⟩ := ih
    letI := c
    let W := Rectangles.K CPinf Z.X
    letI : CWStructure W := (Rectangles.build CPinf Z.X).some
    let e : W ≃ (Fin (r+1) → CPinf) :=
      ((Equiv.refl CPinf).prodCongr Z.chart).trans (Fin.consEquiv fun _ => CPinf)
    have h := Rectangles.forget CPinf Z.X
    refine ⟨⟨W,Incidence.plusObj W,e,?_,?_⟩,⟨inferInstance⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact h.fst
      | succ i => exact (Z.proj i).comp h.snd
    · intro K _ _ _ f hf
      exact Rectangles.lift CPinf Z.X f ((hf 0).prodMk
        (Z.lift K (fun k => (f k).2) (fun i => hf i.succ)))

lemma boundedCompact (s : Set CPinf) (hs : IsCompact s) :
    ∃ k, s ⊆ range (ComplexProjectiveSpec.stage k) := by
  obtain ⟨D,_⟩ := ordinary ℂ
  letI : CWStructure CPinf := (D 1).cw
  have h := compact_meets_finitely_many_cells s hs
  let b := fun c => (D 1).label c 0
  refine ⟨h.toFinset.sup b,?_⟩
  intro z hz
  obtain ⟨⟨n,c⟩,hc⟩ := Rectangles.locate CPinf z
  have le : b ⟨n,c⟩ ≤ h.toFinset.sup b :=
    Finset.le_sup (h.mem_toFinset.mpr ⟨z,hz,hc⟩)
  change z ∈ openCell CPinf n c at hc
  rw [(D 1).strata] at hc
  apply (stage_iff z _).mpr
  apply (bounded_iff (show Grass.Schubert.pivots ((D 1).label ⟨n,c⟩) z from hc) _).mp
  intro i
  rw [Subsingleton.elim i 0]
  exact Nat.lt_succ_of_le le

variable (Z : ProductSpace r) (Y : ∀ n : Exp r, Stage n)
lemma stageCompact (k : ℕ) : CompactSpace (Y (bound r k)).X.X := by
  letI : CompactSpace (Lines ℂ k) := compact_planes ℂ 1 (k+1)
  exact (Y (bound r k)).chart.symm.compactSpace

def embed (k : ℕ) : C((Y (bound r k)).X.X,Z.X) := by
  letI := stageCompact Y k
  refine ⟨fun z => Z.chart.symm (fun l => ComplexProjectiveSpec.stage k
    ((Y (bound r k)).chart z l)),Z.lift _ _ ?_⟩
  intro l
  simp only [Equiv.apply_symm_apply]
  exact (ComplexProjectiveSpec.stage k).continuous.comp
    ((continuous_apply l).comp (Y _).chart.continuous)

lemma embed_inj (k : ℕ) : Function.Injective (embed Z Y k) := by
  intro a b h
  apply (Y _).chart.injective
  funext i
  exact (embedding_plane ℂ 1 (k+1)).injective
    (congrFun (Z.chart.symm.injective h) i)

lemma coverCompact (s : Set Z.X) (hs : IsCompact s) :
    ∃ k, s ⊆ range (embed Z Y k) := by
  obtain ⟨k,hk⟩ := boundedCompact _ (isCompact_iUnion fun i => hs.image (Z.proj i))
  refine ⟨k,fun z hz => ?_⟩
  choose a ha using fun i => hk (mem_iUnion.mpr ⟨i,⟨z,hz,rfl⟩⟩ :
    Z.chart z i ∈ ⋃ i, (fun w => Z.chart w i) '' s)
  refine ⟨(Y (bound r k)).chart.symm a,?_⟩
  apply Z.chart.injective
  simp only [embed,ContinuousMap.coe_mk,Equiv.apply_symm_apply,Homeomorph.apply_symm_apply]
  exact funext ha

abbrev into (k : ℕ) : BasedMap (stageObj Y k).val (whole Z).val :=
  TheoriesSpec.plusMap (A := TopCat.of (Y (bound r k)).X.X) (X := Z.X) (embed Z Y k)

lemma into_comp (k : ℕ) : (into Z Y (k+1)).comp (stepMap Y k) = into Z Y k := by
  ext z
  cases z with
  | inr => rfl
  | inl z =>
    change Sum.inl (embed Z Y (k+1) (inclusionMap _ _ (up r k) z)) =
      (Sum.inl (embed Z Y k z) : Z.X ⊕ (PUnit : Type))
    apply congrArg Sum.inl
    apply Z.chart.injective
    funext l
    simp only [embed,ContinuousMap.coe_mk,Equiv.apply_symm_apply,FinitePowers.inclusion_chart]
    rfl

lemma stageComplete [CWStructure Z.X] (rep : Represented E)
    (sur : ∀ q k, Function.Surjective (E.pull q (X := stageObj Y k)
      (Y := stageObj Y (k+1)) (stepMap Y k))) :
    Complete E (stageObj Y) (whole Z) (stepMap Y) (into Z Y) := by
  apply complete rep _ _ _ _ (into_comp Z Y) _ _ _ sur
  · intro k
    letI := stageCompact Y k
    letI : CompactSpace (stageObj Y k).val := inferInstanceAs (CompactSpace ((Y (bound r k)).X.X ⊕ (PUnit : Type)))
    letI : T2Space (whole Z).val := inferInstanceAs (T2Space (Z.X ⊕ (PUnit : Type)))
    apply (into Z Y k).hom.continuous.isClosedEmbedding
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (embed_inj Z Y k (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · rintro (z|z)
    · obtain ⟨k,h⟩ := coverCompact Z Y {z} isCompact_singleton
      obtain ⟨a,rfl⟩ := h (mem_singleton z)
      exact ⟨k,.inl a,rfl⟩
    · exact ⟨0,.inr z,rfl⟩
  · intro s hs
    apply isClosed_sum_iff.mpr
    refine ⟨(CWStructure.weak_topology _).mpr ?_,Set.toFinite _ |>.isClosed⟩
    intro n c
    let f := characteristic Z.X n c
    obtain ⟨k,hk⟩ := coverCompact Z Y _ (isCompact_range f.continuous)
    letI := stageCompact Y k
    have h := (isClosed_sum_iff.mp (hs k)).1
    let t := Sum.inl ⁻¹' s
    have closed : IsClosed (embed Z Y k '' (embed Z Y k ⁻¹' t)) :=
      (embed Z Y k).continuous.isClosedMap _ h
    have eq : f ⁻¹' t = f ⁻¹' (embed Z Y k '' (embed Z Y k ⁻¹' t)) := by
      rw [image_preimage_eq_inter_range,preimage_inter,preimage_eq_univ_iff.mpr hk,inter_univ]
    rw [← show f ⁻¹' t = characteristic Z.X n c ⁻¹' (Sum.inl ⁻¹' s) from rfl,eq]
    exact closed.preimage f.continuous

theorem coordinate : CoordinateSpec.coordinate := by
  intro M E rep R hc x r hr hr'
  obtain ⟨Y,T,h,ht⟩ := FinitePowers.calculation M E R hc x r hr hr'
  have hp := fun n => (h n).1
  obtain ⟨Z,⟨cw⟩⟩ := products r
  letI := cw
  have sur := fun q k => (trunc hp ht q (k := k)).1
  have H := stageComplete Z Y rep sur
  choose eval he using seriesEquiv hp ht (into_comp Z Y) H
  refine ⟨Y,T,hp,ht,Z,into Z Y,stepMap Y,fun _ _ => rfl,into_comp Z Y,
    fun q => solve (A := fun k => ↥(E.H q (stageObj Y k))) _ (sur q),
    eval,smashDiagonal _,smashDiagonal _,fun _ => rfl,fun _ => rfl,fun k q => he q k,?_⟩
  intro k q u c d
  obtain ⟨f,g,hf,hg,hm⟩ := (hp (bound r k)).2.2.2.1
  have ef : f = smashDiagonal (stageObj Y k) := by ext z; exact hf z
  have eg : g = smashDiagonal (pointCW M) := by ext z; exact hg z
  subst f g
  have nat := R.natural (smashDiagonal (stageObj Y k)) (smashDiagonal (whole Z))
    (into Z Y k) (into Z Y k) (into Z Y k)
    (fun z a b e => smashCongr (into Z Y k) (into Z Y k) (x := z) (y := z) e)
    rfl (eval q c) (eval u d)
  rw [nat,he,he]
  simp only [evaluate,map_sum,AddMonoidHom.finsetSum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact hm (powers a) (powers b) q _ u _ (sub_add_cancel _ _).symm (sub_add_cancel _ _).symm (c (powers a)) (d (powers b))

end IndexGeometry.TOP05.Coordinate
