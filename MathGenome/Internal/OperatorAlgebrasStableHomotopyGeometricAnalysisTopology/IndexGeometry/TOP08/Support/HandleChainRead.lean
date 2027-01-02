import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleChainRead
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellChains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDiskCopies

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace IndexGeometry.TOP08.HandleChainRead
open CategoryTheory HomologicalComplex P202.Cellular JointTopology
open JointTopology.CellChains JointTopology.CellComparison JointTopology.CellQuotients
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Homotopy
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass.Triple
open P202Specs.SingularChains P202Specs.ChainLES P202Specs.Topology
open P202Specs.SpheresDisks P202Specs.LocalOrientation P202Specs.CompactOrientation
open SimpleMaps HandleSimple HandleHomology DeckSpec
open scoped MonoidAlgebra

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y]
variable (A : Subcomplex X) (n : ℕ)
lemma inj : Function.Injective (projectStage A n) :=
  (ModuleCat.mono_iff_injective (proj A ℤ ℤ n)).mp inferInstance

lemma closed_proj (z : H (stagePair A (n+1)) n) : Closed A n (projectStage A n z) :=
  by
    change ((proj A ℤ ℤ n ≫ (window A ℤ ℤ n).g) z) = 0
    rw [proj_zero]
    rfl

lemma lift_closed {x} (hx : Closed A n x) : ∃ z, projectStage A n z = x :=
  (ShortComplex.moduleCat_exact_iff _).mp (proj_exact A ℤ ℤ n) x hx

lemma read_proj (z) : read A n (projectStage A n z) = pushH n (toUnion A (n+1)) z := by
  unfold read
  rw [Function.leftInverse_invFun (inj A n) z]

lemma advance_union : advance A ℤ ℤ n ≫ pushH n (toUnion A (n+2)) =
    pushH n (toUnion A (n+1)) := by
  unfold advance pushH
  rw [← Functor.map_comp]
  rfl

lemma onto (u : H (total A) n) : ∃ x, Closed A n x ∧ read A n x = u := by
  have := stabilization ℤ ℤ A (n+2) n le_rfl
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective
    (advance A ℤ ℤ n ≫ (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
      (toUnion A (n+2)))).mp inferInstance u
  exact ⟨_,closed_proj A n z,(read_proj A n z).trans
    ((congrArg (fun f => f z) (advance_union A n).symm).trans hz)⟩

lemma same {x y} (hx : Closed A n x) (hy : Closed A n y) :
    read A n x = read A n y ↔ ∃ w, bd A n w = x - y := by
  obtain ⟨a,rfl⟩ := lift_closed A n hx
  obtain ⟨b,rfl⟩ := lift_closed A n hy
  erw [read_proj,read_proj,← sub_eq_zero,← map_sub (pushH n (toUnion A (n+1))).hom a b,← map_sub (projectStage A n).hom a b,← advance_union]
  have := stabilization ℤ ℤ A (n+2) n le_rfl
  have hi := (ModuleCat.mono_iff_injective
    ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (toUnion A (n+2)))).mp inferInstance
  change pushH n (toUnion A (n+2)) (advance A ℤ ℤ n (a-b)) = 0 ↔ _
  rw [map_eq_zero_iff _ hi]
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (link_exact A ℤ ℤ n)
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (he (a-b)).mp h
    exact ⟨w,(congrArg (fun f => f w) (link_proj A ℤ ℤ n).symm).trans
      (congrArg (projectStage A n) hw)⟩
  · rintro ⟨w,hw⟩
    exact (he (a-b)).mpr ⟨w,inj A n ((congrArg (fun f => f w)
      (link_proj A ℤ ℤ n)).trans hw)⟩

theorem natural : naturalSpec := by
  intro X _ _ A n
  refine ⟨?_,onto A n,fun _ _ => same A n,?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a,rfl⟩ := lift_closed A n hx
      exact ⟨a,rfl,fun _ h => inj A n h⟩
    · rintro ⟨a,rfl,_⟩
      exact closed_proj A n a
  · intro x y hx hy
    obtain ⟨a,rfl⟩ := lift_closed A n hx
    obtain ⟨b,rfl⟩ := lift_closed A n hy
    erw [← map_add (projectStage A n).hom a b,read_proj,read_proj,read_proj,map_add (pushH n (toUnion A (n+1))).hom a b]
    rfl
  · intro Y _ _ B f h x hx
    obtain ⟨a,rfl⟩ := lift_closed A n hx
    have e : layerPush A B f h n (projectStage A n a) =
        projectStage B n (pushH n (onStage A B f h (n+1)) a) :=
      congrArg (fun g => g a) (proj_nat A B ℤ ℤ f h n).symm
    rw [e]
    refine ⟨closed_proj _ _ _,?_⟩
    rw [read_proj,read_proj]
    exact congrArg (fun g => g a) (show pushH n (onStage A B f h (n+1)) ≫
        pushH n (toUnion B (n+1)) = pushH n (toUnion A (n+1)) ≫ pushH n (onTotal A B f h) by
      unfold pushH
      rw [← Functor.map_comp,← Functor.map_comp]
      rfl)

theorem orientation : orientationSpec := by
  intro X _ _ A k o ho
  have center : IsIso (pushH k (intoLocal k)) := by
    have := DiskProduct.diskToLocal ℤ k
    exact (quasiIsoAt_iff_isIso_homologyMap _ (k : ℤ)).mp (by infer_instance :
      QuasiIsoAt (relativeMap (ordinaryFunctor ℤ ℤ) (intoLocal k)) (k : ℤ))
  let L := (asIso (pushH k (intoLocal k))).toLinearEquiv
  exact ⟨L.symm o,⟨pullGenerator L o ho,L.apply_symm_apply o,fun f => onto A k _⟩,
    fun y hy => L.injective (hy.2.1.trans (L.apply_symm_apply o).symm)⟩

open SimpleMaps.Transport
theorem coefficient : coefficientSpec := by
  intro X _ _ _ b
  obtain ⟨hs,hr,e,he⟩ := (Covering.cw X).2.2.2 b
  refine ⟨hs,hr,e,he,?_⟩
  intro Y _ _ f _ A ω l L U E n g
  refine ⟨?_,?_,?_,coordBoundary E n⟩
  · intro q
    rw [L.acts,he]
    rfl
  · intro x
    change GeometryRows.readRows _ (L.coord n _) = _ • GeometryRows.readRows _ (L.coord n x)
    rw [L.equivariant,map_smul]
  · intro j
    change GeometryRows.readRows _ (L.coord n _) = _
    erw [L.gen]
    exact GeometryRows.readRows_single _ _

abbrev K := ChainComplex (ModuleCat.{0} ℤ) ℤ
section
variable {S : ShortComplex K} {L N : K} {i j : ℤ}

lemma prescribe (hs : S.ShortExact) (h : (ComplexShape.down ℤ).Rel i j)
    (x : S.X₃.homology i) (u : S.X₁.cycles j)
    (hu : hs.δ i j h x = S.X₁.homologyπ j u) :
    ∃ (v : S.X₂.X i) (z : S.X₃.cycles i),
      S.g.f i v = S.X₃.iCycles i z ∧ S.X₂.d i j v = S.f.f j (S.X₁.iCycles j u) ∧
      S.X₃.homologyπ i z = x := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (S.X₃.homologyπ i)).mp inferInstance x
  let Z : ModuleCat.of ℤ ℤ ⟶ S.X₃.cycles i := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z)
  let U : ModuleCat.of ℤ ℤ ⟶ S.X₁.cycles j := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ u)
  have hz : Z 1 = z := LinearMap.toSpanSingleton_apply_one ℤ _ z
  have hv : U 1 = u := LinearMap.toSpanSingleton_apply_one ℤ _ u
  have hh : Z ≫ S.X₃.homologyπ i ≫ hs.δ i j h = U ≫ S.X₁.homologyπ j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change hs.δ i j h (S.X₃.homologyπ i (Z 1)) = S.X₁.homologyπ j (U 1)
    rw [hz,hv,hu]
  let : Projective (ModuleCat.of ℤ ℤ) := ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  obtain ⟨v,a,b⟩ := CellComparison.correct hs h Z U hh
  refine ⟨v 1,z,?_,?_,rfl⟩
  · rw [← hz]
    exact congrArg (fun f => f 1) a
  · rw [← hv]
    exact congrArg (fun f => f 1) b

lemma cyc_i (f : L ⟶ N) (z : L.cycles i) :
    N.iCycles i (cyclesMap f i z) = f.f i (L.iCycles i z) :=
  congrArg (fun g => g z) (cyclesMap_i f i)
lemma cyc_h (f : L ⟶ N) (z : L.cycles i) :
    N.homologyπ i (cyclesMap f i z) = homologyMap f i (L.homologyπ i z) :=
  congrArg (fun g => g z) (homologyπ_naturality f i).symm

lemma sq {A B C D : K} (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ C) (d : C ⟶ D)
    (e : a ≫ b = c ≫ d) (x : A.X i) : b.f i (a.f i x) = d.f i (c.f i x) :=
  congrArg (fun g => g.f i x) e

lemma commute_d (a : L ⟶ N) (x : L.X i) :
    N.d i j (a.f i x) = a.f j (L.d i j x) := congrArg (fun g => g x) (a.comm i j)

/-- Correct in the smaller skeletal pair before mapping to either target. -/
lemma diagram {T : ShortComplex K} {R : K}
    (hs : S.ShortExact) (h : (ComplexShape.down ℤ).Rel i j)
    (a : L ⟶ S.X₁) (b : S.X₂ ⟶ N) (c : S.X₃ ⟶ R) (d : N ⟶ R)
    (l : L ⟶ T.X₁) (m : S.X₂ ⟶ T.X₂) (r : N ⟶ T.X₃)
    (zero : a ≫ S.f ≫ b = 0) (comm : b ≫ d = S.g ≫ c)
    (left : a ≫ S.f ≫ m = l ≫ T.f) (right : m ≫ T.g = b ≫ r)
    (x : S.X₃.homology i) (y : L.homology j)
    (eq : hs.δ i j h x = homologyMap a j y) :
    ∃ w : N.homology i, homologyMap d i w = homologyMap c i x ∧
    ∃ (v : T.X₂.X i) (z : T.X₃.cycles i) (u : T.X₁.cycles j),
      T.g.f i v = T.X₃.iCycles i z ∧ T.f.f j (T.X₁.iCycles j u) = T.X₂.d i j v ∧
      T.X₃.homologyπ i z = homologyMap r i w ∧ T.X₁.homologyπ j u = homologyMap l j y := by
  obtain ⟨u,rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ j)).mp inferInstance y
  obtain ⟨v,z,hz,hv,rfl⟩ := prescribe hs h x (cyclesMap a j u) (eq.trans (cyc_h a u).symm)
  rw [cyc_i] at hv
  have hb : N.d i j (b.f i v) = 0 := by
    rw [commute_d,hv]
    exact congrArg (fun g => g.f j (L.iCycles j u)) zero
  let t := N.cyclesMk (b.f i v) j ((ComplexShape.down ℤ).next_eq' h) hb
  have ht : N.iCycles i t = b.f i v := N.i_cyclesMk _ _ _ _
  refine ⟨N.homologyπ i t,?_,m.f i v,cyclesMap r i t,cyclesMap l j u,?_,?_,cyc_h _ _,cyc_h _ _⟩
  · rw [← cyc_h,← cyc_h]
    apply congrArg (R.homologyπ i) 
    apply (ModuleCat.mono_iff_injective (R.iCycles i)).mp inferInstance
    rw [cyc_i,cyc_i,ht,sq b d S.g c comm,hz]
  · rw [cyc_i,ht,sq m T.g b r right]
  · rw [cyc_i,commute_d,hv]
    exact congrArg (fun g => g.f j (L.iCycles j u)) left.symm
end
open private JointTopology.CellQuotients.flatten from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellQuotients

abbrev rc := relativeFunctor (ordinaryFunctor.{0,0,0} ℤ ℤ)
lemma compPush {P Q R : Pair.{0}} (i : ℤ) (f : P ⟶ Q) (g : Q ⟶ R) (x : H P i) :
    pushH i (f ≫ g) x = pushH i g (pushH i f x) := by
  unfold pushH
  rw [Functor.map_comp]
  rfl

set_option maxHeartbeats 3000000 in
theorem triple : tripleSpec := by
  intro X Y Z _ _ _ _ _ A B D h i hi ib U V uv f a b n x y hy dx
  obtain ⟨w,rfl⟩ := lift_closed D n hy
  let k : ℤ := ↑(n+1 : ℕ)
  let e := JointTopology.CellQuotients.flatten A (n+1)
  let j := onStage D A i hi (n+1)
  let idX := CellularMap.id X
  let q := onStage A B idX h (n+2)
  let s := onLayer A B idX h (n+1)
  let d := tripleProjection (base B (n+1))
  let u := tripleInclusion (stagePair A (n+2)).subspace (layer A (n+1)).subspace
  let v := tripleProjection (base A (n+1))
  let t : total B ⟶ P202Specs.RelativeFundamentalClass.boundaryPair Z V :=
    ⟨TopCat.ofHom f,b⟩
  let t' : total A ⟶ P202Specs.RelativeFundamentalClass.boundaryPair Z U :=
    ⟨TopCat.ofHom f,a⟩
  let o : total D ⟶ subspacePair U V :=
    ⟨TopCat.ofHom ⟨fun y => ⟨f (i.map y),b (ib y)⟩,
      (f.continuous.comp i.map.continuous).subtype_mk _⟩,fun _ hy => a (hi hy)⟩
  let α := j ≫ e.inv
  let l := toUnion D (n+1) ≫ o
  let m := toUnion A (n+2) ≫ t'
  let r := toUnion B (n+2) ≫ t
  have eq : delta A ℤ ℤ n x = pushH n α w := by
    apply (ModuleCat.mono_iff_injective (pushH n e.hom)).mp inferInstance
    apply inj A n
    have p : projectStage A n (pushH n j w) =
        layerPush D A i hi n (projectStage D n w) :=
      congrArg (fun g => g w) (proj_nat D A ℤ ℤ i hi n)
    have eq' : pushH n e.hom (pushH n α w) = pushH n j w := by
      rw [← compPush]
      dsimp only [α]
      rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [eq',p,← dx]
    exact congrArg (fun g => g x) (link_proj A ℤ ℤ n)
  have zero : rc.map α ≫ rc.map u ≫ rc.map q = 0 := by
    rw [← Functor.map_comp,← Functor.map_comp]
    exact P202.Homology.CellularDegrees.relativeMap_zero_of_range_in_subspace (α ≫ u ≫ q)
      (fun z => ib z.val) _
  have comm : rc.map q ≫ rc.map d = rc.map v ≫ rc.map s := by
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  have left : rc.map α ≫ rc.map u ≫ rc.map m = rc.map l ≫ rc.map (tripleInclusion U V) := by
    rw [← Functor.map_comp,← Functor.map_comp,← Functor.map_comp]
    rfl
  have right : rc.map m ≫ rc.map (tripleProjection uv) = rc.map q ≫ rc.map r := by
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  obtain ⟨z,hz,Hw⟩ := diagram (T := seq U V uv) (ses A ℤ ℤ (n+1))
    (i := k) (j := n) (by simp [k]) (rc.map α) (rc.map q) (rc.map s) (rc.map d)
    (rc.map l) (rc.map m) (rc.map r) zero comm left right x w eq
  change projectStage B (n+1) z = layerPush A B (CellularMap.id X) h (n+1) x at hz
  change Witness uv n (pushH k t (read B (n+1) _)) (pushH n o (read D n _))
  rw [← hz,read_proj,read_proj]
  erw [← compPush k (toUnion B (n+2)) t z,← compPush (n : ℤ) (toUnion D (n+1)) o w]
  exact Hw

lemma invariant {x y : Row A n} (w : Row A (n+1)) (h : bd A n w = x-y) :
    read A n x = read A n y := by
  have e : Closed A n x ↔ Closed A n y := by
    have eq : (window A ℤ ℤ n).g x = (window A ℤ ℤ n).g y := by
      apply sub_eq_zero.mp
      erw [← map_sub ((window A ℤ ℤ n).g).hom x y,← h]
      have z : (window A ℤ ℤ n).f = bd A n := by
        change (complex A ℤ ℤ).d (n+1) n = _
        simp only [CellChains.complex,ChainComplex.of_d]
      rw [← z]
      exact congrArg (fun f => f w) (window A ℤ ℤ n).zero
    exact iff_of_eq (congrArg (fun t => t = 0) eq)
  by_cases hx : Closed A n x
  · exact (same A n hx (e.mp hx)).mpr ⟨w,h⟩
  have neg (t) (ht : ¬ Closed A n t) : ¬ ∃ z, projectStage A n z = t := by
    rintro ⟨z,rfl⟩
    exact ht (closed_proj _ _ _)
  unfold read
  rw [Function.invFun_neg (neg x hx),Function.invFun_neg (neg y (mt e.mpr hx))]

variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
  {P : Presentation B} {p : D → B} {T : Chains (deckGroup p)} {F : Filtration T}

lemma cut_cycle (R : Realization P p F) (n j : ℕ) (x : T.V (↑(j+1 : ℕ)))
    (hx : T.d j x ∈ F.part (n+1) j) :
    letI := R.cw n
    Closed (R.A n) j (R.cut n j (T.d j x)) := by
  let := R.cw n
  cases j with
  | zero =>
    unfold Closed
    rw [(CCell _).shape 0 _ (by simp)]
    rfl
  | succ j =>
    unfold Closed
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (j+1) j by simp)]
    simp only [CCell,CellChains.complex,ChainComplex.of_d]
    change bd (R.A n) j _ = _
    rw [R.chain n j _ hx]
    erw [T.dd,map_zero]

theorem filtered : filteredSpec := by
  intro B D _ _ P p T F R n
  let := R.cw n
  let := R.cw (n+1)
  constructor
  · rintro x y _ ⟨u,hu,he⟩
    have h := R.kill n n _ he
    rw [map_sub,map_sub,sub_eq_zero] at h
    unfold Realization.value
    exact congrArg _ (invariant (R.A n) n (R.cut n (n+1) u)
      ((R.chain n n u hu).trans h.symm))
  intro x hx hd
  have uv : stageSet p (P.F (n+2)) (P.F n) ⊆ stageSet p (P.F (n+2)) (P.F (n+1)) :=
    fun _ h => P.mono (Nat.le_succ n) h
  have sub : (R.M n).carrier ⊆ (R.A (n+1)).carrier :=
    (R.prev n).le.trans (uv.trans (R.carrier (n+1)).ge)
  have hi : Set.MapsTo (R.inc n).map (R.A n).carrier (R.M n).carrier := by
    intro y hy
    apply (R.prev n).ge
    change p ((R.inc n).map y).val ∈ P.F n
    rw [R.incl]
    exact (R.carrier n).le hy
  have ib (y) : (R.inc n).map y ∈ (R.A (n+1)).carrier := by
    apply (R.carrier (n+1)).ge
    change p ((R.inc n).map y).val ∈ P.F (n+1)
    rw [R.incl]
    exact y.property
  have W := triple (R.M n) (R.A (n+1)) (R.A n) sub (R.inc n) hi ib uv
    (ContinuousMap.id _) (R.prev n).le (R.carrier (n+1)).le n _ _
    (cut_cycle R n n x hd) (R.restrict n x hx hd hi)
  rw [R.project n x hx sub] at W
  obtain ⟨v,z,u,hv,hu,hz,hw⟩ := W
  refine ⟨v,z,u,hv,hu,hz,?_⟩
  let o : total (R.A n) ⟶ subspacePair (stageSet p (P.F (n+2)) (P.F n))
      (stageSet p (P.F (n+2)) (P.F (n+1))) :=
    ⟨TopCat.ofHom ⟨fun y => ⟨(R.inc n).map y,(R.carrier (n+1)).le (ib y)⟩,
      (R.inc n).map.continuous.subtype_mk _⟩,fun _ h => (R.prev n).le (hi h)⟩
  have eo : o ≫ dropOuter P p n =
      (show total (R.A n) ⟶ Q P p n from ⟨𝟙 _,fun _ h => (R.carrier n).le h⟩) := by
    apply PairMap.ext
    ext y
    exact Subtype.ext (R.incl n y)
  change _ = pushH n o _ at hw
  unfold Realization.value
  erw [hw,← compPush (n : ℤ) o (dropOuter P p n),eo]

open private CylinderTracks.skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

theorem sectionLift : sectionSpec := by
  intro X Y Z _ _ _ _ _ p b _ A ω l L D k hk s hs
  let i : CellularMap Y (DeckSpec.Space p b) := ⟨s,by
    intro d y hy
    apply (CylinderTracks.skeletal L d _).mpr
    rw [hs]
    exact k.skeletal d hy⟩
  have h : Set.MapsTo i.map D.carrier L.B.carrier := by
    intro y hy
    rw [L.carrier]
    change (s y).val.1 ∈ A.carrier
    rw [hs]
    exact hk hy
  exact ⟨i,h,rfl,fun n => (natural D n).2.2.2.2 L.B i h⟩

lemma read_smul (m : ℤ) {x : Row A n} (hx : Closed A n x) :
    Closed A n (m • x) ∧ read A n (m • x) = m • read A n x := by
  obtain ⟨z,rfl⟩ := lift_closed A n hx
  erw [← map_zsmul (projectStage A n).hom m z]
  refine ⟨closed_proj _ _ _,?_⟩
  erw [read_proj,read_proj]
  exact map_zsmul (pushH n (toUnion A (n+1))).hom m z

theorem transport : transportSpec := by
  intro X Y _ _ _ b p e he f _ A ω l L U E V W t ht n x hx r
  dsimp only
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    have ce : coord E n (leftC L.action g n x) =
        MonoidAlgebra.single g (1 : ℤ) • coord E n x := by
      change GeometryRows.readRows _ (L.coord n _) = _ • GeometryRows.readRows _ (L.coord n x)
      rw [L.equivariant,map_smul]
    rw [MonoidAlgebra.of_apply,← ce,AddEquiv.symm_apply_apply,
      MonoidAlgebra.mapDomainRingEquiv_single,Representation.asAlgebraHom_single_one]
    let a := onTotal L.B L.B (L.action.act g) (L.action.stable g)
    let d := (pairAction p V W (e g)).asHom
    have eq : a ≫ t = t ≫ d := by
      apply PairMap.ext
      apply ConcreteCategory.hom_ext
      intro q
      apply Subtype.ext
      change (t.map ((L.action.act g).map q)).val = (e g).val (t.map q).val
      rw [ht,ht,L.acts,he]
      rfl
    obtain ⟨hc,hr⟩ := (natural L.B n).2.2.2.2 L.B (L.action.act g) (L.action.stable g) x hx
    refine ⟨hc,?_⟩
    change read L.B n (leftC L.action g n x) = pushH n a (read L.B n x) at hr
    rw [hr,← compPush,eq,compPush]
    rfl
  | add r s hr hs =>
    rw [add_smul,map_add]
    have hc : Closed L.B n ((coord E n).symm (r • coord E n x) +
        (coord E n).symm (s • coord E n x)) := by
      unfold Closed
      erw [map_add,hr.1,hs.1,zero_add]
    refine ⟨hc,?_⟩
    rw [(natural L.B n).2.2.2.1 _ _ hr.1 hs.1]
    erw [map_add (pushH n t).hom,hr.2,hs.2,map_add,map_add]
    rfl
  | smul m r hr =>
    rw [smul_assoc,map_zsmul]
    obtain ⟨hc,eq⟩ := read_smul L.B n m hr.1
    refine ⟨hc,?_⟩
    rw [eq]
    erw [map_zsmul (pushH n t).hom,hr.2,map_zsmul,map_zsmul]
    rfl
end IndexGeometry.TOP08.HandleChainRead
