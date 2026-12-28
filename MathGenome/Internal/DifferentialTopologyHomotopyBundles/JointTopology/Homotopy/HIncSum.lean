import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HIncSum
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains

noncomputable section
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
namespace JointTopology.Incidence.Splitting
universe u
set_option maxHeartbeats 120000
variable {A B : Pair.{u}} {k : ℤ}

lemma exactAt (A : Pair.{u}) (k : ℤ) :
    Function.Injective (inc A k) ∧
    (∀ y, proj A k y = 0 → ∃ x, inc A k x = y) ∧ Function.Surjective (proj A k) :=
  (P202.ChainLES.module_hypothesis (sequence K A)).mp
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ A) k

lemma liftClass (A : Pair.{u}) (k : ℤ) (z : relativeHomology ℤ ℤ A k) :
    ∃ x, Represents A k x z := by
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective ((ordinary ℤ ℤ A).homologyπ k)).mp
    inferInstance z
  obtain ⟨x,hx⟩ := (exactAt A k).2.2 ((ordinary ℤ ℤ A).iCycles k a)
  exact ⟨x,a,hx.symm,ha⟩

lemma Represents.boundary {x : C A.space k} {z : relativeHomology ℤ ℤ A k}
    (h : Represents A k x z) : ∃ b, bd A.space k x = inc A _ b := by
  obtain ⟨a,ha,_⟩ := h
  have e : proj A (k-1) (bd A.space k x) = 0 := by
    change ((projection K A).f (k-1)) ((K.obj A.space).d k (k-1) x) = 0
    rw [← ModuleCat.comp_apply, ← Hom.comm, ModuleCat.comp_apply]
    change (ordinary ℤ ℤ A).d k (k-1) (proj A k x) = 0
    rw [← ha, ← ModuleCat.comp_apply, iCycles_d]
    rfl
  obtain ⟨b,hb⟩ := (exactAt A _).2.1 _ e
  exact ⟨b,hb.symm⟩

lemma Represents.push {x : C A.space k} {z : relativeHomology ℤ ℤ A k}
    (h : Represents A k x z) (f : A ⟶ B) :
    Represents B k ((K.map f.map).f k x) (homologyMap (relativeMap K f) k z) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨cyclesMap (relativeMap K f) k a,?_,?_⟩
  · rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply,ha]
    exact congrArg (fun t => t.f k x) (projection_map K f)
  · rw [← ModuleCat.comp_apply, ← homologyπ_naturality, ModuleCat.comp_apply]

lemma adjust (X : TopCat.{u}) (U V : Set X)
    (z : relativeHomology ℤ ℤ ⟨X,U⟩ k) (h : U ⊆ V)
    (x : C X k)
    (hx : Represents ⟨X,V⟩ k x
      (homologyMap (relativeMap K (show (⟨X,U⟩ : Pair) ⟶ ⟨X,V⟩ from ⟨𝟙 _,h⟩)) k z)) :
    ∃ r, Represents ⟨X,U⟩ k (x + inc ⟨X,V⟩ k r) z := by
  let P : Pair := ⟨X,U⟩
  let Q : Pair := ⟨X,V⟩
  let f : P ⟶ Q := ⟨𝟙 _,h⟩
  obtain ⟨y,hy⟩ := liftClass P k z
  have hy' := hy.push f
  change Represents Q k ((K.map (𝟙 X)).f k y) _ at hy'
  rw [K.map_id] at hy'
  obtain ⟨a,ha,ea⟩ := hy'
  obtain ⟨b,hb,eb⟩ := hx
  let L := ordinary ℤ ℤ Q
  have he : L.homologyπ k (a-b) = 0 := by rw [map_sub,ea,eb]; exact sub_self _
  obtain ⟨w,hw⟩ := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    (L.sc k) (a-b)).mp he
  let j := (ComplexShape.down ℤ).prev k
  change L.d j k w = L.iCycles k (a-b) at hw
  rw [map_sub,ha,hb] at hw
  obtain ⟨v,hv⟩ := (exactAt Q j).2.2 w
  have ed : proj Q k ((K.obj X).d j k v) = proj Q k y - proj Q k x := by
    rw [← ModuleCat.comp_apply, ← Hom.comm, ModuleCat.comp_apply,hv]
    exact hw
  have e : proj Q k (y - (K.obj X).d j k v - x) = 0 := by
    rw [map_sub,map_sub,ed]; abel
  obtain ⟨r,hr⟩ := (exactAt Q _).2.1 _ e
  obtain ⟨c,hc,ec⟩ := hy
  let T := ordinary ℤ ℤ P
  refine ⟨r,c - T.toCycles j k (proj P j v),?_,?_⟩
  · change T.iCycles k _ = proj P k (x + inc Q k r)
    rw [hr,show x + (y - (K.obj X).d j k v - x) = y - (K.obj X).d j k v by abel,
      map_sub,map_sub,hc,← ModuleCat.comp_apply,toCycles_i]
    exact congrArg (fun t => proj P k y - t v) ((projection K P).comm j k)
  · change T.homologyπ k _ = _
    rw [map_sub,ec,← ModuleCat.comp_apply,toCycles_comp_homologyπ]
    exact sub_zero _

lemma weighted {n : ℕ} (s : Fin n → ℤ) (x : Fin n → C A.space k)
    (z : Fin n → relativeHomology ℤ ℤ A k) (h : ∀ i, Represents A k (x i) (z i)) :
    Represents A k (∑ i, s i • x i) (∑ i, s i • z i) := by
  unfold Represents at h
  choose a ha using h
  refine ⟨∑ i, s i • a i,?_,?_⟩
  · simp only [map_sum,map_zsmul,fun i => (ha i).1]
  · simp only [map_sum,map_zsmul,fun i => (ha i).2]

lemma cycle {X : TopCat.{u}} (x : C X k) (hx : bd X k x = 0) :
    ∃ a : (K.obj X).cycles k, (K.obj X).iCycles k a = x := by
  have e : (ComplexShape.down ℤ).next k = k-1 := by simp
  exact ⟨(K.obj X).cyclesMk (i := k) x (k-1) e hx,
    (K.obj X).i_cyclesMk (i := k) x (k-1) e hx⟩

lemma natural {X Y : TopCat.{u}} (f : X ⟶ Y) (x : C X k) :
    bd Y k ((K.map f).f k x) = (K.map f).f (k-1) (bd X k x) :=
  CategoryTheory.congr_fun ((K.map f).comm k (k-1)) x

lemma vanish {Y : TopCat.{u}} (f g : A.space ⟶ Y)
    (h : A.inclusion ≫ f = A.inclusion ≫ g) (r : C A.sub k) :
    (K.map f).f k (inc A k r) = (K.map g).f k (inc A k r) := by
  have e : K.map A.inclusion ≫ K.map f = K.map A.inclusion ≫ K.map g := by
    rw [← K.map_comp,← K.map_comp,h]
  exact congrArg (fun t => t.f k r) e

lemma cancel {n : ℕ} (s : Fin n → ℤ) (y : Fin n → C A.space k)
    (r : C A.sub k) (hy : ∀ i, ∃ v, bd A.space k (y i) = inc A _ v)
    (ht : bd A.space k ((∑ i, s i • y i) + inc A k r) = 0) :
    ∃ b : Fin n → (K.obj A.sub).cycles (k-1),
      (∀ i, inc A _ ((K.obj A.sub).iCycles _ (b i)) = bd A.space k (y i)) ∧
      (∑ i, s i • (K.obj A.sub).homologyπ _ (b i)) = 0 := by
  choose v hv using hy
  have hcy (i) : bd A.sub (k-1) (v i) = 0 := by
    apply (exactAt A _).1
    rw [map_zero]
    change (K.map A.inclusion).f _ _ = _
    rw [← natural]
    change bd A.space _ (inc A _ (v i)) = _
    rw [← hv]
    exact CategoryTheory.congr_fun ((K.obj A.space).d_comp_d k (k-1) (k-1-1)) (y i)
  choose b hb using fun i => cycle (v i) (hcy i)
  refine ⟨b,fun i => by rw [hb,hv],?_⟩
  let L := K.obj A.sub
  have e : (∑ i, s i • b i) = -(L.toCycles k (k-1) r) := by
    apply (ModuleCat.mono_iff_injective (L.iCycles (k-1))).mp inferInstance
    rw [map_neg,← ModuleCat.comp_apply,toCycles_i]
    apply (exactAt A _).1
    simp only [map_sum,L,map_zsmul,hb,← hv,map_neg]
    rw [map_add,map_sum] at ht
    simp only [map_zsmul] at ht
    have hr : inc A _ (L.d k (k-1) r) = bd A.space k (inc A k r) :=
      (natural A.inclusion r).symm
    rw [hr]
    exact eq_neg_of_add_eq_zero_left ht
  have he := congrArg (fun t => L.homologyπ (k-1) t) e
  simp only [map_sum,map_zsmul,map_neg] at he
  rw [he,← ModuleCat.comp_apply,toCycles_comp_homologyπ]
  exact neg_zero

private lemma distribute {G : Type*} [AddCommGroup G] (s : ℤ) (x y : G) :
    s • x - s • y = s • (x-y) := (smul_sub s x y).symm

lemma difference {n : ℕ} (s : Fin n → ℤ) (y : Fin n → C A.space k)
    (r : C A.sub k) (hy : ∀ i, ∃ v, bd A.space k (y i) = inc A _ v)
    (a : (K.obj A.space).cycles k)
    (ha : (K.obj A.space).iCycles k a = (∑ i, s i • y i) + inc A k r)
    (Y : TopCat.{u}) (f g : A.space ⟶ Y) (h : A.inclusion ≫ f = A.inclusion ≫ g) :
    ∃ glue : Fin n → (K.obj Y).cycles k,
      (∀ i, (K.obj Y).iCycles k (glue i) =
        (K.map f).f k (y i) - (K.map g).f k (y i)) ∧
      homologyMap (K.map f) k ((K.obj A.space).homologyπ k a) -
        homologyMap (K.map g) k ((K.obj A.space).homologyπ k a) =
        ∑ i, s i • (K.obj Y).homologyπ k (glue i) := by
  have hz (i) : bd Y k ((K.map f).f k (y i) - (K.map g).f k (y i)) = 0 := by
    obtain ⟨v,hv⟩ := hy i
    rw [map_sub,natural,natural,hv,vanish f g h v,sub_self]
  choose b hb using fun i => cycle _ (hz i)
  refine ⟨b,hb,?_⟩
  have e : cyclesMap (K.map f) k a - cyclesMap (K.map g) k a = ∑ i, s i • b i := by
    apply (ModuleCat.mono_iff_injective ((K.obj Y).iCycles k)).mp inferInstance
    rw [map_sub,← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,
      ← ModuleCat.comp_apply (cyclesMap (K.map g) k),cyclesMap_i,ModuleCat.comp_apply,ha]
    simp only [map_add,map_sum,map_zsmul,hb,
      vanish f g h r,add_sub_add_right_eq_sub]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact distribute _ _ _
  have he := congrArg (fun t => (K.obj Y).homologyπ k t) e
  simp only [map_sub,map_sum,map_zsmul] at he
  rw [← ModuleCat.comp_apply,← homologyπ_naturality,ModuleCat.comp_apply,
    ← ModuleCat.comp_apply (cyclesMap (K.map g) k),← homologyπ_naturality,
    ModuleCat.comp_apply] at he
  exact he

lemma decompose {m n : ℕ} {P : Pair.{0}} (D : Family P m n) (s : Fin n → ℤ)
    (o : (H.{u} m).obj (upPair P) ≃ₗ[ℤ] (H m).obj (disk m)) (ho : Oriented D s o)
    (z : (H m).obj (upPair.{u} P)) (x : C (disk.{u} m).space m)
    (hx : Represents (disk m) m x (o z)) :
    ∃ r : C (restPair.{u} D).sub m, Represents (upPair P) m
      ((∑ i, s i • (K.map (enter D i)).f m x) +
        (show C (upPair.{u} P).space m from inc (restPair D) m r)) z := by
  obtain ⟨hi,hd,eq⟩ := ho
  let S := upPair.{u} P
  let N := restPair.{u} D
  let a : S ⟶ N := ⟨𝟙 _,fun _ h => hi h⟩
  let q (i : Fin n) : disk.{u} m ⟶ N := ⟨enter (P := P) D i,fun y h => hd i y.down h⟩
  have e : homologyMap (relativeMap K a) (m : ℤ) z =
      ∑ i, s i • homologyMap (relativeMap K (q i)) (m : ℤ) (o z) := eq z
  have rep := weighted (A := N) s (fun i => (K.map (q i).map).f m x)
    (fun i => homologyMap (relativeMap K (q i)) (m : ℤ) (o z)) (fun i => hx.push (q i))
  rw [← e] at rep
  exact adjust S.space S.subspace N.subspace z a.mapsTo _ rep

theorem chains : chainsType.{u} := by
  intro m n P D s o ho z
  obtain ⟨x,hx⟩ := liftClass (disk m) m (o z)
  obtain ⟨r,hr⟩ := decompose D s o ho z x hx
  exact ⟨x,r,hx,hr,hr.boundary⟩


theorem sphere : sphereType.{u} := by
  intro m n D s o ho z
  let P := spherePair m
  let S := upPair.{u} P
  let N := restPair.{u} D
  obtain ⟨x,r,hx,hr,v,hv⟩ := chains D s o ho z
  obtain ⟨_,hd,_⟩ := ho
  let q (i : Fin n) : disk.{u} m ⟶ N :=
    ⟨enter (P := spherePair m) D i,fun y h => hd i y.down h⟩
  let y (i : Fin n) : C N.space m := (K.map (q i).map).f m x
  have hy (i) : ∃ w, bd N.space m (y i) = inc N _ w := (hx.push (q i)).boundary
  let t : C N.space m := (∑ i, s i • y i) + inc N m r
  have ht : bd N.space m t = 0 := by
    let _ : IsEmpty S.sub := ⟨fun a => a.property⟩
    have hzero := ModuleCat.subsingleton_of_isZero
      (P202.SingularDegreeZero.emptyOrdinaryX ℤ ℤ S.sub ((m : ℤ)-1))
    have ev : v = 0 := hzero.elim v 0
    rw [ev,map_zero] at hv
    exact hv
  obtain ⟨a,ha⟩ := cycle t ht
  obtain ⟨b,hb,eb⟩ := cancel (A := N) s y r hy ht
  refine ⟨x,a,b,hx,?_,hb,eb,?_⟩
  · change Represents S m ((K.obj N.space).iCycles m a) z
    rw [ha]
    exact hr
  · exact difference (A := N) s y r hy a ha

end JointTopology.Incidence.Splitting
