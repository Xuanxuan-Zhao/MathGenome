import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDeckHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDiskCopies
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace JointTopology.OneLayer
open CategoryTheory Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation

lemma orbitBasis {I G M : Type} [Group G] [AddCommGroup M] [Module ℤ M]
    [Module (MonoidAlgebra ℤ G) M] (v : I → M)
    (e : (I × G →₀ ℤ) ≃ₗ[ℤ] M)
    (he : ∀ i g, e (Finsupp.single (i,g) 1) = MonoidAlgebra.single g (1 : ℤ) • v i) :
    ∃ b : Module.Basis I (MonoidAlgebra ℤ G) M, ∀ i, b i = v i := by
  let R := MonoidAlgebra ℤ G
  let u : (I →₀ R) ≃ₗ[ℤ] (I × G →₀ ℤ) :=
    (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ)).trans
      (Finsupp.curryLinearEquiv ℤ).symm
  let f := Finsupp.linearCombination R v
  have hs (i : I) (g : G) : f (Finsupp.single i (MonoidAlgebra.single g 1)) =
      e (u (Finsupp.single i (MonoidAlgebra.single g 1))) := by
    have h : u (Finsupp.single i (MonoidAlgebra.single g 1)) = Finsupp.single (i,g) 1 := by
      change Finsupp.uncurry (Finsupp.mapRange (MonoidAlgebra.coeffLinearEquiv ℤ)
        (map_zero _) (Finsupp.single i (MonoidAlgebra.single g 1))) = _
      rw [Finsupp.mapRange_single]
      exact Finsupp.uncurry_single i g (1 : ℤ)
    rw [h,he]
    exact Finsupp.linearCombination_single R _ _
  have eq : ⇑f = ⇑(u.trans e) := by
    funext x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single i r =>
      change MonoidAlgebra ℤ G at r
      induction r using MonoidAlgebra.induction_linear with
      | zero => rw [Finsupp.single_zero,map_zero,map_zero]
      | add x y hx hy => rw [Finsupp.single_add,map_add,map_add,hx,hy]
      | single g z =>
        have h : MonoidAlgebra.single g z = z • MonoidAlgebra.single g (1 : ℤ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h,← Finsupp.smul_single,map_zsmul,map_zsmul]
        exact congrArg (z • ·) (hs i g)
  let d := LinearEquiv.ofBijective f (eq.symm ▸ (u.trans e).bijective : Function.Bijective ⇑f)
  refine ⟨Module.Basis.ofRepr d.symm,fun i => ?_⟩
  change Finsupp.linearCombination R v (Finsupp.single i 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

variable {B E : Type} [TopologicalSpace E] {p : E → B} {V A C : Set B}

def inc (p : E → B) (A : Set B) (h : C ⊆ V) : liftedPair p C A ⟶ liftedPair p V A :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val,h x.property⟩,continuous_subtype_val.subtype_mk _⟩,fun _ hx => hx⟩

lemma incIso (ha : A ⊆ C) (h : C ⊆ V)
    {K : unitInterval × fullLift p V → fullLift p V}
    (hk : CoreData.Strong {x | p x.val ∈ C} K) (n : ℤ) :
    IsIso (pushH n (inc p A h)) := by
  let f := inc p A h
  let r : liftedPair p V A ⟶ liftedPair p C A :=
    ⟨TopCat.ofHom ⟨fun x => ⟨(K (1,x)).val,hk.2.2.1 x⟩,
      (continuous_subtype_val.comp (hk.1.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
      fun x hx => by
        change p (K (1,x)).val ∈ A
        rw [hk.2.2.2 1 x (ha hx)]
        exact hx⟩
  have left : f ≫ r = 𝟙 _ := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (K (1,f.map x)).val = x.val
    rw [hk.2.2.2 1 _ x.property]
    rfl
  let Ht : P202Specs.PrismHomotopy.PairHomotopy (𝟙 _) (r ≫ f) :=
    ⟨⟨⟨K,hk.1⟩,hk.2.1,fun _ => rfl⟩,fun t x => by
      change p (K (t,x.val)).val ∈ A
      rw [hk.2.2.2 t _ (ha x.property)]
      exact x.property⟩
  refine ⟨pushH n r,?_,?_⟩
  · change (relativeHomologyFunctor ℤ ℤ n).map f ≫ _ = _
    unfold pushH
    rw [← Functor.map_comp,left,(relativeHomologyFunctor ℤ ℤ n).map_id]
  · change (relativeHomologyFunctor ℤ ℤ n).map r ≫ _ = _
    unfold pushH
    rw [← Functor.map_comp,← (Singular.relativeHomology_conditional ℤ ℤ Ht n).1,(relativeHomologyFunctor ℤ ℤ n).map_id]

def uncoord (k : ℕ) (x : HandleData.Disk k) : disk k :=
  ⟨x.val,by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property⟩

lemma closedTest {I : Type} {k : ℕ} (ha : A ⊆ C) (hv : C ⊆ V)
    (c : I → HandleData.Disk k → E)
    (hc : ∀ i x, c i x ∈ fullLift p C)
    (test : ∀ T : Set E, T ⊆ fullLift p C →
      ((∃ U, IsClosed U ∧ T = U ∩ fullLift p V) ↔
        (∃ U, IsClosed U ∧ T ∩ fullLift p A = U ∩ fullLift p A) ∧
        ∀ i, IsClosed (c i ⁻¹' T)))
    (S : Set (fullLift p C))
    (hS : IsClosed ((Subtype.val : (liftedPair p C A).sub → fullLift p C) ⁻¹' S))
    (hD : ∀ i, IsClosed ((fun x => (⟨c i x,hc i x⟩ : fullLift p C)) ⁻¹' S)) :
    IsClosed S := by
  let T := Subtype.val '' S
  have ht : T ⊆ fullLift p C := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have h (x : fullLift p C) : x.val ∈ T ↔ x ∈ S :=
    ⟨fun ⟨y,hy,e⟩ => Subtype.val_injective e ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  let a : (liftedPair p C A).sub → E := fun x => x.val.val
  have ai : IsInducing a := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  obtain ⟨U,hu,eu⟩ := ai.isClosed_iff.mp hS
  have e : T ∩ fullLift p A = U ∩ fullLift p A := by
    ext y
    by_cases hy : y ∈ fullLift p A
    · let x : (liftedPair p C A).sub := ⟨⟨y,ha hy⟩,hy⟩
      have ex : y ∈ U ↔ x.val ∈ S := Set.ext_iff.mp eu x
      exact and_congr_left fun _ => (h x.val).trans ex.symm
    · simp [hy]
  obtain ⟨W,hw,ew⟩ := (test T ht).mpr ⟨⟨U,hu,e⟩,fun i => by
    rw [show c i ⁻¹' T = (fun x => (⟨c i x,hc i x⟩ : fullLift p C)) ⁻¹' S from
      Set.ext fun x => h ⟨_,hc i x⟩]
    exact hD i⟩
  have eq : S = Subtype.val ⁻¹' W := by
    ext x
    rw [← h,ew]
    exact and_iff_left (show x.val ∈ fullLift p V from hv x.property)
  rw [eq]
  exact hw.preimage continuous_subtype_val

lemma makeAttachment {I : Type} {k : ℕ} (ha : A ⊆ C) (hv : C ⊆ V)
    (c : I → HandleData.Disk k → E) (cc : ∀ i, Continuous (c i))
    (inj : ∀ i j x y, c i x = c j y → i = j ∧ x = y)
    (wall : ∀ i x, c i x ∈ fullLift p A ↔ ‖x.val‖ = 1)
    (cover : ∀ y, y ∈ fullLift p C ↔ y ∈ fullLift p A ∨ ∃ i, y ∈ range (c i))
    (test : ∀ T : Set E, T ⊆ fullLift p C →
      ((∃ U, IsClosed U ∧ T = U ∩ fullLift p V) ↔
        (∃ U, IsClosed U ∧ T ∩ fullLift p A = U ∩ fullLift p A) ∧
        ∀ i, IsClosed (c i ⁻¹' T))) :
    ∃ f : disks I k ⟶ liftedPair p C A, DiskCopies.Attachment f ∧
      ∀ i x, (f.map ⟨i,x⟩).val = c i (coord k x) := by
  have hc (i x) : c i x ∈ fullLift p C := (cover _).mpr (.inr ⟨i,x,rfl⟩)
  let Q := liftedPair p C A
  let F : (Σ _ : I, disk k) → fullLift p C :=
    fun z => ⟨c z.1 (coord k z.2),hc _ _⟩
  have cf : Continuous F := continuous_sigma_iff.mpr fun i =>
    ((cc i).comp (show Continuous (coord k) from continuous_subtype_val.subtype_mk _)).subtype_mk _
  let f : disks I k ⟶ Q := ⟨TopCat.ofHom ⟨F,cf⟩,fun x h => (wall _ _).mpr h⟩
  refine ⟨f,⟨?_,?_,fun x => wall _ _,?_⟩,fun _ _ => rfl⟩
  · apply closedTest ha hv c hc test
    · rw [show (Subtype.val : Q.sub → fullLift p C) ⁻¹' Q.subspace = univ from
        Set.eq_univ_of_forall fun x => x.property]
      exact isClosed_univ
    · intro i
      rw [show (fun x => (⟨c i x,hc i x⟩ : fullLift p C)) ⁻¹' Q.subspace =
          {x | ‖x.val‖ = 1} from Set.ext (wall i)]
      exact isClosed_eq continuous_subtype_val.norm continuous_const
  · apply isQuotientMap_iff_isClosed.mpr
    constructor
    · intro y
      rcases (cover y.val).mp y.property with h|⟨i,x,hx⟩
      · exact ⟨.inl ⟨y,h⟩,rfl⟩
      · exact ⟨.inr ⟨i,uncoord k x⟩,Subtype.ext hx⟩
    · intro S
      refine ⟨fun hs => hs.preimage (continuous_sumElim.mpr ⟨continuous_subtype_val,cf⟩),fun hs =>
        closedTest ha hv c hc test S (hs.preimage continuous_inl) ?_⟩
      intro i
      have cu : Continuous (uncoord k) := continuous_subtype_val.subtype_mk _
      exact ((hs.preimage continuous_inr).preimage (continuous_sigmaMk (i := i))).preimage cu
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ h
    obtain ⟨rfl,e⟩ := inj i j (coord k x) (coord k y) (congrArg Subtype.val h)
    exact congrArg (Sigma.mk i) (show x = y from Subtype.ext (congrArg (fun z : HandleData.Disk k => z.val) e))

variable [TopologicalSpace B] [T2Space B] [ConnectedSpace E]

lemma liftedDisks (hp : regularCover p) {d k q : ℕ} {L : Closed.{0} d}
    {W Y : Body (d+1)} {F : Face W L} {f : W.X → Y.X}
    {ms : List (Mark L Y k q)} (hm : marked F f ms)
    {j : Y.X → B} (hj : IsEmbedding j)
    (l : {m // m ∈ ms} → Handle k q → E)
    (hl : ∀ m, Continuous (l m) ∧ p ∘ l m = j ∘ m.val.2) :
    let I := {m // m ∈ ms}
    let Q := liftedPair p (j '' cells (W := W) f ms) (j '' range f)
    ∃ u : disks (I × deckGroup p) k ⟶ Q, DiskCopies.Attachment u ∧
      ∀ (i : I × deckGroup p) x, (u.map ⟨i,x⟩).val =
        i.2.val (l i.1 (axis k q (coord k x))) := by
  let I := {m // m ∈ ms}
  let c : I × deckGroup p → HandleData.Disk k → E :=
    fun i => i.2.val ∘ l i.1 ∘ axis k q
  have pc (m : I) (g : deckGroup p) x :
      p (c (m,g) x) = j (m.val.2 (axis k q x)) :=
    (g.property _).trans (congrFun (hl m).2 _)
  have cc (i : I × deckGroup p) : Continuous (c i) :=
    i.2.val.continuous.comp ((hl i.1).1.comp
      (show Continuous (axis k q) from continuous_id.prodMk continuous_const))
  have inj : ∀ i j x y, c i x = c j y → i = j ∧ x = y := by
    rintro ⟨a,g⟩ ⟨b,h⟩ x y e
    have eq := hj.injective (((pc a g x).symm.trans (congrArg p e)).trans (pc b h y))
    have ab : a = b := by
      by_contra ne
      let : Std.Symm (fun a b : Mark L Y k q => Disjoint (range a.2) (range b.2)) :=
        ⟨fun _ _ hd => hd.symm⟩
      have hd := hm.2.2.forall a.property b.property (fun he => ne (Subtype.ext he))
      exact Set.disjoint_left.mp hd ⟨_,eq⟩ ⟨_,rfl⟩
    subst b
    have ha := (hm.2.1 a.val a.property).1
    have xy : x = y := congrArg Prod.fst (ha.injective eq)
    have hs := (LayerLift.copies hp (hj.comp ha.isEmbedding)).2 (l a) (hl a).1 (hl a).2
    have uniq := hs.2.2.1 (c (a,h) y) ⟨axis k q y,(pc a h y).symm⟩
    have gh : g = h := uniq.unique ⟨axis k q x,e⟩ ⟨axis k q y,rfl⟩
    exact ⟨congrArg (Prod.mk a) gh,xy⟩
  obtain ⟨wall,cover,test⟩ := LayerLift.attachment hp hm hj l hl
  refine makeAttachment (image_mono subset_union_left) (image_subset_range j _)
    c cc inj (fun i => wall i.1 i.2) ?_ ?_
  · intro y
    refine (cover y).trans ?_
    exact or_congr_right
      ⟨fun ⟨m,g,h⟩ => ⟨(m,g),h⟩,fun ⟨⟨m,g⟩,h⟩ => ⟨m,g,h⟩⟩
  · intro T ht
    rw [test T ht]
    exact and_congr_right fun _ => ⟨fun h i => h i.1 i.2,fun h m g => h (m,g)⟩

/-- Pass from the cell union to the whole stage by an inclusion fixing
the lower space. Its composites with translated disk maps are the actual
translated cores in the whole stage. -/
lemma calculate {B E : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace E]
    [ConnectedSpace E] {p : E → B} (hp : regularCover p)
    {d k q : ℕ} {L : Closed.{0} d} {W X Y : Body (d+1)}
    {F : Face W L} {f : W.X → X.X} {ms : List (Mark L X k q)}
    (hm : marked F f ms) {s : X.X → Y.X} (hs : IsEmbedding s)
    {h : Y.X → B} (hh : IsEmbedding h)
    {H0} (h0 : CoreData.Strong (s '' cells (W := W) f ms) H0) :
    calculation (W := W) p f ms (h ∘ s) (range h) := by
  let j := h ∘ s
  have hj : IsEmbedding j := hh.comp hs
  let I := {m // m ∈ ms}
  let V := range h
  let A := j '' range f
  let C := j '' cells (W := W) f ms
  let Q := liftedPair p V A
  let R := liftedPair p C A
  have ha : A ⊆ C := image_mono subset_union_left
  have hv : C ⊆ V := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨s x,rfl⟩
  obtain ⟨_,K,_,_,hk,_⟩ := LayerLift.motion hp hh h0
  rw [Set.image_image] at hk
  let t := inc p A hv
  have iso (n : ℤ) : IsIso (pushH n t) := incIso ha hv hk n
  have hs (i : I) := LayerLift.copies hp (hj.comp (hm.2.1 i.val i.property).1.isEmbedding)
  choose l₀ hl₀ using fun i => (hs i).1
  refine ⟨?_,⟨l₀,hl₀⟩,?_⟩
  · intro n hn
    obtain ⟨u,hu,_⟩ := liftedDisks hp hm hj l₀ hl₀
    have hz : Subsingleton (H R n) := (DiskCopies.copies _ _ _ u hu).2.1 n hn
    let e : H R n ≃ₗ[ℤ] H Q n := (asIso (pushH n t)).toLinearEquiv
    exact ⟨fun x y => e.symm.injective (hz.elim _ _)⟩
  intro l hl
  refine ⟨fun i => ((hs i).2 (l i) (hl i).1 (hl i).2).1,?_⟩
  intro o ho
  let J := I × deckGroup p
  obtain ⟨u,hu,eu⟩ := liftedDisks hp hm hj l hl
  obtain ⟨_,_,bij,gen⟩ := DiskCopies.copies J k R u hu
  obtain ⟨w,hw,gw,e,he⟩ := gen (fun a => o a.1) (fun a => ho a.1)
  let z := fun i : I => w (i,1)
  let c : I → (diskPair k ⟶ Q) := fun i => summand J k (i,1) ≫ u ≫ t
  obtain ⟨m,hmul⟩ := Surgery.SDeckHomology.deckModule p
    (MonoidHom.id (deckGroup p)) V A k
  refine ⟨z,c,fun i => ⟨gw (i,1),hw (i,1)⟩,fun i x => eu (i,1) x,m,?_⟩
  let := m
  refine ⟨fun r x => (hmul r x).1,?_⟩
  let v : I → H Q k := fun i => pushH k (c i) (z i)
  have trans (i : I) (g : deckGroup p) :
      MonoidAlgebra.single g (1 : ℤ) • v i =
        pushH k (c i ≫ (pairAction p V A g).asHom) (z i) := by
    rw [(hmul 0 (v i)).2 g]
    unfold pushH
    rw [CategoryTheory.Functor.map_comp]
    rfl
  let d' : H R k ≃ₗ[ℤ] H Q k := (asIso (pushH k t)).toLinearEquiv
  have orb (i : I) (g : deckGroup p) :
      (e.trans d') (Finsupp.single (i,g) 1) = MonoidAlgebra.single g (1 : ℤ) • v i := by
    have eq : (summand J k (i,g) ≫ u) ≫ t = c i ≫ (pairAction p V A g).asHom := by
      apply PairMap.ext
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      exact (eu (i,g) x).trans (congrArg g.val (eu (i,1) x).symm)
    have wz : w (i,g) = z i := bij.1 ((hw (i,g)).trans (hw (i,1)).symm)
    rw [LinearEquiv.trans_apply,he,wz,trans,← eq]
    unfold pushH
    rw [CategoryTheory.Functor.map_comp (relativeHomologyFunctor ℤ ℤ (k : ℤ))
      (summand J k (i,g) ≫ u) t]
    rfl
  obtain ⟨b,hb⟩ := orbitBasis (G := deckGroup p) (M := H Q k) v (e.trans d') orb
  exact ⟨b,hb,fun i g => by rw [hb]; exact trans i g⟩

theorem diskCell : statement := by
  intro B E _ _ _ _ p hp d k q L M W Y F G P cut j hj
  obtain ⟨hm,_,H0,h0⟩ := LayerRetract.layerMotion P cut
  exact calculate hp hm (s := id) IsEmbedding.id hj (H0 := H0) (by
    rw [Set.image_id]
    exact h0)

theorem retainedDiskCell : retainedStatement := by
  intro B E _ _ _ _ p hp d k q L M W X Y F G G' f ms hm Z _ r φ hφ D U a ha hq meet s ex cut j hj
  obtain ⟨_,hc⟩ := LayerRetract.outward hm Z r φ hφ a ha hq meet
  obtain ⟨hs,_,extend⟩ := LayerRetract.stripMotion ex cut
  obtain ⟨H,hH⟩ := extend _ hc
  exact calculate hp hm hs.isEmbedding hj hH

end JointTopology.OneLayer
