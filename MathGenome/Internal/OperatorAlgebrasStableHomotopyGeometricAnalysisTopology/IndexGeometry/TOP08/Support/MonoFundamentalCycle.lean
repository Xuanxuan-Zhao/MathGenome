import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoFundamentalCycle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellularCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_8

noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202Specs.LocalOrientation
open JointTopology JointTopology.Homotopy HCover.Spec HCellularCover
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open Top03Specs.LocalSystem (fiber transport)
namespace IndexGeometry.TOP08.MonoCells
open CycleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X : Type} [TopologicalSpace X] [CWStructure X] {k : ℕ} {A : Subcomplex X}

private theorem edge_span (h : Adapted k A) [Fintype (Relative A (k+1))]
    (D : AddSubgroup (Relative A (k+1) → ZMod 2))
    (edges : ∀ d : Relative A k,
      (fun c => open Classical in if Incident k A d c then (1 : ZMod 2) else 0) ∈ D)
    (f : Relative A (k+1) → ZMod 2) (hf : ∑ c, f c = 0) : f ∈ D := by
  classical
  let δ (a : Relative A (k+1)) : Relative A (k+1) → ZMod 2 := fun c => if c = a then 1 else 0
  have step {a b} (hab : Adjacent k A a b) : δ a - δ b ∈ D := by
    by_cases e : a = b
    · simp [e]
    obtain ⟨d,ha,hb⟩ := hab
    obtain ⟨u,v,_,huv⟩ := h.two d
    have eq : δ a - δ b = fun c => if Incident k A d c then 1 else 0 := by
      ext c
      have ic : Incident k A d c ↔ c = a ∨ c = b := by
        rw [huv] at ha hb ⊢
        grind
      simp only [δ, Pi.sub_apply,  ic]
      split_ifs <;> first | decide | grind
    rw [eq]
    exact edges d
  have path (a b) : δ a - δ b ∈ D := by
    induction h.dual a b with
    | refl => simp
    | tail _ hz ih => simpa using D.add_mem ih (step hz)
  cases isEmpty_or_nonempty (Relative A (k+1)) with
  | inl he =>
    rw [show f = 0 from funext fun i => isEmptyElim i]
    exact D.zero_mem
  | inr he =>
    obtain ⟨b⟩ := he
    have hr (a) : f a • (δ a - δ b) ∈ D := by
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (f a) with h0|h1
      · simp [h0]
      simpa [h1] using path a b
    have hd := D.sum_mem (t := Finset.univ) (fun a _ => hr a)
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hf,zero_smul,sub_zero] at hd
    convert hd using 1
    ext c
    simp [Finset.sum_apply,δ]

variable {b : X} [CWStructure (Total b)] {R : Lifted A b}
    {L : LocalSystems.integral.{0,0} X}

private def sheets (h : Adapted k A) (R : Lifted A b) (n : ℕ) :
    Relative A n ≃ Index R.sub n :=
  haveI := h.simplyConnected
  letI : Unique (Pi1 X b) := ⟨⟨1⟩,fun _ => Subsingleton.elim _ _⟩
  (Equiv.prodUnique (Relative A n) (Pi1 X b)).symm.trans (R.label n)

private theorem sheets_eq (h : Adapted k A) (R : Lifted A b) (n) (c) :
    sheets h R n c = R.label n (c,1) := by
  rfl

private theorem trivialTransport (L : LocalSystems.integral.{0,0} X) (y : fiber L b) :
    (transport L (pathClass (1 : Pi1 X b))).symm y = y := by
  apply (transport L (pathClass (1 : Pi1 X b))).injective
  rw [LinearEquiv.apply_symm_apply]
  change y = L.map (𝟙 (FundamentalGroupoid.mk b)) y
  rw [L.map_id]
  rfl



private theorem basisData (h : Adapted k A) (R : Lifted A b) (e : Orientation.{0} (k+1)) :
    ∃ (o : ∀ n, Orientation.{0} n)
      (B : ∀ n, Module.Basis (Relative A n) ℤ (C3_7.C R n)), o (k+1) = e ∧
      (∀ n i, B n i = (homol ℤ n).map (diskMap R.sub n (R.label n (i,1))) (o n 1)) ∧
      ∀ n g c, leftC R.act g n c = c := by
  classical
  haveI := h.simplyConnected
  obtain ⟨_,_,ori,comp⟩ := HCellularCover.comparison R
  let o := Function.update (fun n => (ori n).some) (k+1) e
  obtain ⟨B,hB,mv,_⟩ := comp o
  let T (n : ℕ) := (B n).reindex (sheets h R n).symm
  refine ⟨o,T,Function.update_self ..,?_,?_⟩
  · intro n i
    simp only [T,Module.Basis.reindex_apply,Equiv.symm_symm,sheets_eq,hB]
  intro n g c
  have eq : (leftC R.act g n).hom = LinearMap.id := by
    apply (T n).ext
    intro i
    simp only [T,Module.Basis.reindex_apply,Equiv.symm_symm,sheets_eq]
    exact (mv n i g 1).trans (by rw [Subsingleton.elim (g*1) (1 : Pi1 X b)]; rfl)
  exact DFunLike.congr_fun eq c

private def readCochain (W : C3_7.Model R L) (χ : fiber L b ≃+ ZMod 2) (n : ℕ)
    (B : Module.Basis (Relative A n) ℤ (C3_7.C R n)) :
    W.dual.X n →+ (Relative A n → ZMod 2) where
  toFun z c := χ ((W.h n z).val (B c))
  map_zero' := by ext c; simp
  map_add' := by intros; ext c; simp

private theorem read_injective (W : C3_7.Model R L) (χ : fiber L b ≃+ ZMod 2) (n : ℕ)
    (B : Module.Basis (Relative A n) ℤ (C3_7.C R n)) :
    Function.Injective (readCochain W χ n B) := by
  intro x y eq
  apply (W.h n).injective
  apply Subtype.ext
  exact B.ext fun c => χ.injective (congrFun eq c)

private theorem even_of_entries (h : Adapted k A) (R : Lifted A b)
    (B : ∀ n, Module.Basis (Relative A n) ℤ (C3_7.C R n))
    (entries : ∀ d c, ((B k).repr (boundary R.sub ℤ ℤ k (B (k+1) c)) d : ZMod 2) =
      open Classical in if Incident k A d c then 1 else 0) :
    letI := topFinite h
    ∃ w, boundary R.sub ℤ ℤ k (∑ c, B (k+1) c) = w + w := by
  classical
  letI := topFinite h
  let x := boundary R.sub ℤ ℤ k (∑ c, B (k+1) c)
  let v := (B k).repr x
  have hv (d) : 2 ∣ v d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    obtain ⟨a,b,ne,inc⟩ := h.two d
    simp only [v,x,map_sum,Finsupp.finsetSum_apply,Int.cast_sum,entries,inc]
    have split (i : Relative A (k+1)) :
        (if i = a ∨ i = b then (1 : ZMod 2) else 0) =
          (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
      split_ifs <;> simp_all
    simp only [split,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    decide
  let u := v.mapRange (fun a => a / 2) (by decide)
  refine ⟨(B k).repr.symm u, (B k).repr.injective ?_⟩
  rw [map_add,LinearEquiv.apply_symm_apply]
  ext d
  change v d = v d / 2 + v d / 2
  have := hv d
  omega

private theorem detect_of_entries (h : Adapted k A)
    (W : C3_7.Model R L) (χ : fiber L b ≃+ ZMod 2)
    (B : ∀ n, Module.Basis (Relative A n) ℤ (C3_7.C R n))
    (triv : ∀ n g c, leftC R.act g n c = c)
    (entries : ∀ d c, ((B k).repr (boundary R.sub ℤ ℤ k (B (k+1) c)) d : ZMod 2) =
      open Classical in if Incident k A d c then 1 else 0)
    (z : W.dual.X (k+1)) :
    letI := topFinite h
    (LinearMap.range (W.dual.d k (k+1)).hom).mkQ z = 0 ↔
      χ ((W.h (k+1) z).val (∑ c, B (k+1) c)) = 0 := by
  classical
  letI := topFinite h
  haveI := h.simplyConnected
  refine (Submodule.Quotient.mk_eq_zero (p := LinearMap.range (W.dual.d k (k+1)).hom) (x := z)).trans ?_
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨w,hw⟩ := even_of_entries h R B entries
    change χ ((W.h (k+1) (W.dual.d k (k+1) y)).val _) = 0
    rw [W.dh, hw, map_add, map_add]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
  intro hz
  let ρ := readCochain W χ (k+1) (B (k+1))
  let D := LinearMap.range (W.dual.d k (k+1)).hom
  have he (d : Relative A k) :
      (fun c => if Incident k A d c then (1 : ZMod 2) else 0) ∈
        D.toAddSubgroup.map ρ := by
    let v := χ.symm.toIntLinearEquiv.toLinearMap.comp
      ((Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap.comp ((B k).coord d))
    have hv : v ∈ C3_7.equivariant R L k := by
      intro g c
      rw [triv,Subsingleton.elim g (1 : Pi1 X b),trivialTransport]
    let y := (W.h k).symm ⟨v,hv⟩
    refine ⟨W.dual.d k (k+1) y,⟨y,rfl⟩,?_⟩
    funext c
    change χ ((W.h (k+1) (W.dual.d k (k+1) y)).val (B (k+1) c)) = _
    rw [W.dh, show W.h k y = ⟨v,hv⟩ from (W.h k).apply_symm_apply _]
    change χ (χ.symm (((B k).repr _ d : ℤ) : ZMod 2)) = _
    rw [χ.apply_symm_apply,entries]
  have hsum : ∑ c, ρ z c = 0 := by
    rw [map_sum,map_sum] at hz
    exact hz
  obtain ⟨w,hw,eq⟩ := edge_span h _ he _ hsum
  exact read_injective W χ _ (B (k+1)) eq ▸ (show w ∈ D from hw)
open P202.Homology.CellularDegrees.ConnectingBridge
open Set Topology HomologicalComplex CategoryTheory.Limits P202Specs.SingularChains
open P202.Homology.CellularDegrees
open private P202.Topology.closedCell_subset_cell_union_skeleton from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

private theorem outside {n : ℕ} (d : Relative A n) {x : X} (hx : x ∈ openCell X n d.val) :
    x ∉ stage A n := by
  rintro (ha|hs)
  · obtain ⟨m,c,hc⟩ := mem_iUnion₂.mp ha
    have e : (⟨m,c.val⟩ : Σ j, Cell X j) = ⟨n,d.val⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x hc hx
    obtain ⟨c,hc2⟩ := c
    cases e
    exact d.property hc2
  obtain ⟨m,hm,hc⟩ := mem_iUnion₂.mp hs
  obtain ⟨c,hc⟩ := mem_iUnion.mp hc
  have e : (⟨m,c⟩ : Σ j, Cell X j) = ⟨n,d.val⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x hc hx
  cases e
  exact lt_irrefl _ hm

private theorem offDisk {n : ℕ} (d : Relative A n) {x : X} (hx : x ∈ openCell X n d.val)
    (m : ℕ) (c : Cell X m) (hm : m ≤ n) (hd : (⟨m,c⟩ : Σ i, Cell X i) ≠ ⟨n,d.val⟩) :
    x ∉ closedCell X m c := by
  intro hc
  rcases P202.Topology.closedCell_subset_cell_union_skeleton m c hc with ho|hs
  · exact hd (CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x ho hx)
  obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp hs
  exact outside d hx (Or.inr (mem_iUnion₂.mpr ⟨j,hj.trans_le hm,hc⟩))

private theorem openPatch (h : Adapted k A) (d : Relative A k) :
    IsOpen {x : stage A (k+1) | x.val ∈ openCell X k d.val} := by
  haveI := h.finite
  let I := {p : Σ i, Cell X i // p.1 ≤ k ∧ p ≠ ⟨k,d.val⟩}
  let U := A.carrier ∪ ⋃ p : I, closedCell X p.val.1 p.val.2
  have hu : IsClosed U := by
    apply IsClosed.union (CWTopology.closed A)
    exact isClosed_iUnion_of_finite fun p =>
      (isCompact_range (characteristic X p.val.1 p.val.2).continuous).isClosed
  have eq : {x : stage A (k+1) | x.val ∈ openCell X k d.val} = Subtype.val ⁻¹' Uᶜ := by
    ext x
    constructor
    · intro hx
      rintro (ha|hs)
      · exact outside d hx (.inl ha)
      obtain ⟨p,hp⟩ := mem_iUnion.mp hs
      exact offDisk d hx _ _ p.property.1 p.property.2 hp
    intro hx
    rcases x.property with ha|hs
    · exact False.elim (hx (.inl ha))
    obtain ⟨m,hm,hc⟩ := mem_iUnion₂.mp hs
    obtain ⟨c,hc⟩ := mem_iUnion.mp hc
    by_cases e : (⟨m,c⟩ : Σ i, Cell X i) = ⟨k,d.val⟩
    · cases e; exact hc
    obtain ⟨z,hz⟩ := hc
    exact False.elim (hx (.inr (mem_iUnion.mpr
      ⟨⟨⟨m,c⟩,Nat.le_of_lt_succ hm,e⟩,interiorInclusion m z,hz⟩)))
  rw [eq]
  exact hu.isOpen_compl.preimage continuous_subtype_val

section
variable (K : Type) [CommRing K]
open JointTopology.Incidence.Local (atPoint restrict)
private theorem pointIso {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] (f : C(Y,Z)) (hf : IsEmbedding f) (x : Y)
    (U : Set Y) (ho : IsOpen U) (hx : x ∈ U) (himg : IsOpen (f '' U)) (m : ℕ) :
    IsIso ((homol K m).map (atPoint f hf x)) := by
  let z : U := ⟨x,hx⟩
  let e := hf.homeomorphImage U
  let a := P202Specs.LocalOrientation.openLocalInclusion U z
  let b := P202Specs.LocalOrientation.openLocalInclusion (f '' U) (e z)
  have ha : IsIso ((homol K m).map a) := P202.LocalOrientation.openLocalInclusion_isIso K U ho z m
  have hb : IsIso ((homol K m).map b) := P202.LocalOrientation.openLocalInclusion_isIso K _ himg _ m
  have sq : a ≫ atPoint f hf x = (P202.LocalOrientation.localPairIsoOfHomeomorph e z).hom ≫ b :=
    PairMap.ext _ _ rfl
  have h : IsIso ((homol K m).map a ≫ (homol K m).map (atPoint f hf x)) := by
    rw [← CategoryTheory.Functor.map_comp,sq,CategoryTheory.Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left ((homol K m).map a) _

private theorem sphereProjection (P : Pair.{0}) [ContractibleSpace P.sub] (m : ℕ) (hm : 1 ≤ m) :
    IsIso (homologyMap (projection (ordinaryFunctor K K) P) (m : ℤ)) := by
  let S := sequence (ordinaryFunctor K K) P
  have hS := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (P202.RelativeSingularChains.sequence_shortExact (ordinaryFunctor K K) P)
  obtain ⟨x,⟨h⟩⟩ := (contractible_iff_id_nullhomotopic P.sub).mp inferInstance
  let r : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ x)
  have mono (j : ℤ) : Mono (homologyMap S.f j) := by
    let F := P202Specs.SingularChains.homologyFunctor K K j
    have eq : F.map P.inclusion ≫ F.map r = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp,← F.map_id]
      exact (P202.PrismHomotopy.homology K K (f := 𝟙 P.sub) (g := P.inclusion ≫ r) h j).1.symm
    change Mono (F.map P.inclusion)
    exact mono_of_mono_fac eq
  have hz : IsZero (S.X₁.homology (m : ℤ)) :=
    (P202.SingularDegreeZero.reducedPositiveIso K K P.sub m hm).isZero_iff.mp
      (P202.PrismHomotopy.contractible K K P.sub _)
  have hmono : Mono (homologyMap S.g (m : ℤ)) :=
    (hS.homology_exact₂ _).mono_g (hz.eq_of_src _ _)
  have hepi : Epi (homologyMap S.g (m : ℤ)) := by
    have rel : (ComplexShape.down ℤ).Rel (m : ℤ) ((m : ℤ)-1) := by simp
    exact (hS.homology_exact₃ _ _ rel).epi_f
      ((hS.homology_exact₁ _ _ rel).mono_g_iff.mp (mono _))
  exact Balanced.isIso_of_mono_of_epi (homologyMap S.g (m : ℤ))

open P202Specs.RelativeFundamentalClass.Disk
private theorem diskRestriction (n : ℕ) (x : (referenceDiskPair.{0} n).space)
    (hx : x ∉ (referenceDiskPair.{0} n).subspace) :
    IsIso ((homol K n).map (restrict (referenceDiskPair n) x hx)) := by
  have hlt : ‖x.down.val‖ < 1 := lt_of_le_of_ne
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using x.down.property) hx
  let f : C((referenceDiskPair.{0} n).space, Eucl n) :=
    ⟨fun z => z.down.val,continuous_subtype_val.comp continuous_uliftDown⟩
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.comp (referenceDiskHomeomorph n).isEmbedding
  let U := f ⁻¹' Metric.ball 0 1
  have ho : IsOpen (f '' U) := by
    have eq : f '' U = Metric.ball 0 1 := Set.image_preimage_eq_of_subset fun z hz =>
      ⟨ULift.up ⟨z,Metric.ball_subset_closedBall hz⟩,rfl⟩
    rw [eq]; exact Metric.isOpen_ball
  letI : T2Space (referenceDiskPair.{0} n).space := emb.t2Space
  have hi := pointIso K f emb x U (Metric.isOpen_ball.preimage f.continuous)
    (by change x.down.val ∈ Metric.ball 0 1; simpa using hlt) ho n
  let e : referenceDiskPair.{0} n ≅ unitPair (Eucl n) :=
    ⟨⟨TopCat.ofHom ⟨ULift.down,continuous_uliftDown⟩,fun _ h => h⟩,
     ⟨TopCat.ofHom ⟨ULift.up,continuous_uliftUp⟩,fun _ h => h⟩,
     PairMap.ext _ _ rfl, PairMap.ext _ _ rfl⟩
  have hc : IsIso ((homol K n).map (restrict (referenceDiskPair n) x hx) ≫
      (homol K n).map (atPoint f emb x)) := by
    rw [← CategoryTheory.Functor.map_comp]
    change IsIso ((homol K n).map (e.hom ≫ toLocalAt (Eucl n) x.down.val hlt))
    have hu : IsIso ((homol K n).map (toLocalAt (Eucl n) x.down.val hlt)) := P202.RelativeFundamentalClass.Disk.toLocalAt_isIso (Eucl n) K x.down.val hlt n
    rw [CategoryTheory.Functor.map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ ((homol K n).mapIso e).isIso_hom hu
  exact IsIso.of_isIso_comp_right _ ((homol K n).map (atPoint f emb x))

private theorem diskPoint (h : Adapted k A) {n : ℕ} (d : Relative A n)
    (ho : IsOpen {x : stage A (n+1) | x.val ∈ openCell X n d.val})
    (x : stage A (n+1)) (hx : x.val ∈ openCell X n d.val) :
    IsIso ((homol K n).map (diskMap A n d ≫ restrict (layer A n) x (outside d hx))) := by
  let f := (diskMap A n d).map.hom
  have emb : IsEmbedding f := IsEmbedding.of_comp f.continuous continuous_subtype_val
    ((h.regular n d.val).comp (referenceDiskHomeomorph n).isEmbedding)
  let U := {z : (referenceDiskPair.{0} n).space | ‖z.down.val‖ < 1}
  have hu : IsOpen U := isOpen_lt (continuous_subtype_val.comp continuous_uliftDown).norm continuous_const
  have eq : f '' U = {y : stage A (n+1) | y.val ∈ openCell X n d.val} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z.down.val,by rw [Metric.mem_ball,dist_zero_right]; exact hz⟩,rfl⟩
    rintro ⟨z,hz⟩
    refine ⟨ULift.up (interiorInclusion n z),?_,Subtype.ext hz⟩
    change ‖z.val‖ < 1
    simpa only [Metric.mem_ball,dist_zero_right] using z.property
  obtain ⟨z,hz,rfl⟩ := show x ∈ f '' U by rw [eq]; exact hx
  have hd := diskRestriction K n z (ne_of_lt (show ‖z.down.val‖ < 1 from hz))
  letI : T2Space (referenceDiskPair.{0} n).space := (referenceDiskHomeomorph n).isEmbedding.t2Space
  letI : T2Space (layer A n).space := inferInstanceAs (T2Space (stage A (n+1)))
  have he := pointIso K f emb z U hu hz (eq.symm ▸ ho) n
  have sq : diskMap A n d ≫ restrict (layer A n) (f z) (outside d hx) =
      restrict (referenceDiskPair n) z (ne_of_lt (show ‖z.down.val‖ < 1 from hz)) ≫
        atPoint f emb z := PairMap.ext _ _ rfl
  rw [sq,CategoryTheory.Functor.map_comp]
  infer_instance

private abbrev attaching (c : Relative A (k+1)) :=
  (diskMap A (k+1) c).restrict ≫ lower A (k+1)

private def bdHomeo (n : ℕ) : (referenceDiskPair.{0} (n+1)).sub ≃ₜ ↥(Sphere (n+1)) :=
  (referenceBoundarySphereHomeomorph n).trans Homeomorph.ulift

private theorem attachPoint (h : Adapted k A) (hk : 3 ≤ k)
    (d : Relative A k) (c : Relative A (k+1)) (hc : Incident k A d c)
    (x : stage A (k+1)) (hx : x.val ∈ openCell X k d.val) :
    IsIso ((homologyFunctor K K (k : ℤ)).map (attaching c) ≫
      homologyMap (projection (ordinaryFunctor K K) (localPair (stage A (k+1)) x)) (k : ℤ)) := by
  let f := (attaching c).hom
  have eb : IsEmbedding (boundaryInclusion (k+1)) := IsEmbedding.of_comp
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val IsEmbedding.subtypeVal
  have emb : IsEmbedding f := IsEmbedding.of_comp f.continuous continuous_subtype_val
    ((h.regular _ c.val).comp (eb.comp (bdHomeo k).isEmbedding))
  let U := (bdHomeo k) ⁻¹' (boundaryMap X (k+1) c.val ⁻¹' openCell X k d.val)
  obtain ⟨ho,hr⟩ := h.patch d c hc
  have hu : IsOpen U := ho.preimage (bdHomeo k).continuous
  have eq : f '' U = {y : stage A (k+1) | y.val ∈ openCell X k d.val} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    intro hy
    obtain ⟨w,hw⟩ := hr hy
    obtain ⟨z,rfl⟩ := (bdHomeo k).surjective w
    exact ⟨z,show boundaryMap X (k+1) c.val (bdHomeo k z) ∈ openCell X k d.val by
      rw [hw]; exact hy,Subtype.ext hw⟩
  obtain ⟨z,hz,rfl⟩ := show x ∈ f '' U by rw [eq]; exact hx
  letI : T2Space (referenceDiskPair.{0} (k+1)).sub := (bdHomeo k).isEmbedding.t2Space
  letI : T2Space (layer A k).space := inferInstanceAs (T2Space (stage A (k+1)))
  have hi := pointIso K f emb z U hu hz (by rw [eq]; exact openPatch h d) k
  let Q := localPair (referenceDiskPair.{0} (k+1)).sub z
  let e := (bdHomeo k).trans (SmoothManifolds.SphereCohomology.metricSphereHomeomorph k).symm
  let a : Q.sub ≃ₜ Eucl k :=
    (e.subtype (fun y => (show y ≠ z ↔ e y ≠ e z from e.injective.ne_iff.symm))).trans
      (SmoothManifolds.SphereCohomology.PoleTopology.puncturedHomeomorph k (e z))
  letI : ContractibleSpace Q.sub := a.contractibleSpace
  have hs := sphereProjection K Q k (by omega)
  let p := atPoint f emb z
  have hp := congrArg (fun a => homologyMap a (k : ℤ)) (projection_map (ordinaryFunctor K K) p)
  simp only [homologyMap_comp] at hp
  exact hp ▸ (show IsIso (homologyMap (projection (ordinaryFunctor K K) Q) (k : ℤ) ≫
    (homol K k).map p) by infer_instance)

private theorem localBoundary (c : Relative A (k+1)) (x : stage A (k+1)) (hx : x.val ∉ stage A k) :
    (homol K (k+1)).map (diskMap A (k+1) c) ≫ boundary A K K k ≫
        (homol K k).map (restrict (layer A k) x hx) =
    pairConnecting K K (referenceDiskPair (k+1)) k ≫
      (homologyFunctor K K (k : ℤ)).map (attaching c) ≫
        homologyMap (projection (ordinaryFunctor K K) (localPair (stage A (k+1)) x)) (k : ℤ) := by
  let p := diskMap A (k+1) c
  let q := restrict (layer A k) x hx
  have hp := congrArg (fun a => homologyMap a (k : ℤ)) (projection_map (ordinaryFunctor K K) q)
  simp only [homologyMap_comp] at hp
  have hq : homologyMap (projection (ordinaryFunctor K K) (layer A k)) (k : ℤ) ≫
      (homol K k).map q = homologyMap (projection (ordinaryFunctor K K)
        (localPair (stage A (k+1)) x)) (k : ℤ) := by
    change _ ≫ homologyMap (relativeMap _ q) _ = _
    rw [hp,show q.map = 𝟙 _ from rfl,CategoryTheory.Functor.map_id, homologyMap_id,Category.id_comp]
    rfl
  have hd : pairConnecting K K _ k ≫ (homologyFunctor K K (k : ℤ)).map p.restrict =
    (homol K (k+1)).map p ≫ pairConnecting K K _ k := P202.Homology.pairConnecting_natural K K p k
  simp only [CellChains.boundary,attaching,Category.assoc,CategoryTheory.Functor.map_comp]
  rw [hq,← Category.assoc,← hd,Category.assoc]

private theorem localEntry (h : Adapted k A) (hk : 3 ≤ k)
    (d : Relative A k) (c : Relative A (k+1)) (x : stage A (k+1))
    (hx : x.val ∈ openCell X k d.val) :
    let m := (homol K (k+1)).map (diskMap A (k+1) c) ≫ CellChains.boundary A K K k ≫
      (homol K k).map (restrict (layer A k) x (outside d hx))
    (Incident k A d c → IsIso m) ∧ (¬ Incident k A d c → m = 0) := by
  dsimp only
  rw [localBoundary]
  constructor
  · intro hi
    have hc := reference_pairConnecting_isIso.{0,0,0} K K k (by omega)
    have ha := attachPoint K h hk d c hi x hx
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hc ha
  intro hn
  let Q := localPair (stage A (k+1)) x
  have hzero := absolute_projection_zero_of_range_in_subspace (Q := Q) (attaching c)
    (fun z e => hn ⟨bdHomeo k z, show boundaryMap X (k+1) c.val (bdHomeo k z) ∈ openCell X k d.val by
      change ((attaching c) z).val ∈ _
      change (attaching c) z = x at e
      rw [e]; exact hx⟩) (ordinaryFunctor K K)
  change _ ≫ homologyMap ((ordinaryFunctor K K).map (attaching c)) (k : ℤ) ≫ _ = _
  rw [← homologyMap_comp,hzero,homologyMap_zero,comp_zero]

private abbrev OriK (n : ℕ) := K ≃ₗ[K] (homol K n).obj (referenceDiskPair.{0} n)
private theorem basisDown (A : Subcomplex X) (n : ℕ) (o : OriK K n) :
    ∃ B : Module.Basis (Relative A n) K (group A K K n),
      ∀ i, B i = (homol K n).map (diskMap A n i) (o 1) := by
  obtain ⟨r,hr⟩ := CellQuotients.diskSum K K A n n
  let B : Module.Basis (Relative A n) K (group A K K n) :=
    .ofRepr (r.symm.trans (Finsupp.mapRange.linearEquiv o.symm))
  refine ⟨B,fun i => B.repr.injective ?_⟩
  rw [Module.Basis.repr_self,← hr i (o 1)]
  change _ = Finsupp.mapRange.linearEquiv o.symm (r.symm (r _))
  rw [LinearEquiv.symm_apply_apply,Finsupp.mapRange.linearEquiv_apply,
    Finsupp.mapRange_single,LinearEquiv.symm_apply_apply]

private theorem oneEntry (φ : K →+* ZMod 2) {V W Z : ModuleCat.{0} K}
    (a : K ≃ₗ[K] V) (b : K ≃ₗ[K] W) (f : V ⟶ Z) (g : W ⟶ Z) [IsIso g]
    (r : K) (eq : f (a 1) = r • g (b 1)) (p : Prop) [Decidable p]
    (hf : (p → IsIso f) ∧ (¬p → f = 0)) :
    φ r = if p then 1 else 0 := by
  have inj : Function.Injective (fun t : K => t • g (b 1)) := by
    intro s t hst
    dsimp only at hst
    rw [← map_smul,← map_smul,← map_smul,← map_smul,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hst
    exact b.injective ((asIso g).toLinearEquiv.injective hst)
  split
  next hp =>
    have hi := hf.1 hp
    obtain ⟨u,hu⟩ := (asIso f).toLinearEquiv.surjective (g (b 1))
    obtain ⟨s,rfl⟩ := a.surjective u
    change f (a s) = _ at hu
    have he : s * r = 1 := inj (by
      dsimp only
      rw [mul_smul,← eq,← map_smul,← map_smul,smul_eq_mul,mul_one,one_smul,hu])
    have hu := congrArg φ he
    rw [map_mul,map_one] at hu
    exact (show ∀ x y : ZMod 2, x * y = 1 → y = 1 by decide) _ _ hu
  next hp =>
    have he : r = 0 := inj (by dsimp only; rw [← eq,hf.2 hp,zero_smul]; rfl)
    rw [he,map_zero]

private theorem diskOff {n : ℕ} (d i : Relative A n) (ne : i ≠ d)
    (x : stage A (n+1)) (hx : x.val ∈ openCell X n d.val) :
    (homol K n).map (diskMap A n i ≫ restrict (layer A n) x (outside d hx)) = 0 := by
  apply CellChains.killed
  intro z he
  change (diskMap A n i).map z = x at he
  have en : (⟨n,i.val⟩ : Σ j, Cell X j) ≠ ⟨n,d.val⟩ := by
    intro e
    exact ne (Subtype.ext (eq_of_heq (Sigma.mk.inj e).2))
  exact offDisk d hx n i.val le_rfl en ⟨z.down,congrArg Subtype.val he⟩

private theorem entriesDown (φ : K →+* ZMod 2) (h : Adapted k A) (hk : 3 ≤ k)
    (o : OriK K k) (e : OriK K (k+1))
    (B : Module.Basis (Relative A k) K (group A K K k))
    (hb : ∀ i, B i = (homol K k).map (diskMap A k i) (o 1))
    (d : Relative A k) (c : Relative A (k+1)) :
    φ (B.repr (CellChains.boundary A K K k
      ((homol K (k+1)).map (diskMap A (k+1) c) (e 1))) d) =
      open Classical in if Incident k A d c then 1 else 0 := by
  classical
  let z : OpenDisk k := ⟨0,by simp⟩
  let x : stage A (k+1) := (diskMap A k d).map (ULift.up (interiorInclusion k z))
  have hx : x.val ∈ openCell X k d.val := ⟨z,rfl⟩
  let q := restrict (layer A k) x (outside d hx)
  let g := (homol K k).map (diskMap A k d ≫ q)
  have hi : IsIso g := diskPoint K h d (openPatch h d) x hx
  have heq : ((homol K k).map q).hom = (B.coord d).smulRight (g (o 1)) := by
    apply B.ext
    intro i
    rw [LinearMap.smulRight_apply,Module.Basis.coord_apply,Module.Basis.repr_self,
      Finsupp.single_apply,hb]
    change ((homol K k).map (diskMap A k i) ≫ (homol K k).map q) (o 1) = _
    rw [← CategoryTheory.Functor.map_comp]
    by_cases ne : i = d
    · subst i; rw [ite_eq_left rfl,one_smul]
    rw [ite_eq_right ne,zero_smul,diskOff K d i ne x hx]
    rfl
  refine oneEntry K φ e o _ g _ ?_ _ (localEntry K h hk d c x hx)
  exact DFunLike.congr_fun heq _
end

private theorem entriesUp (h : Adapted k A) (hk : 3 ≤ k)
    (R : Lifted A b) (o : ∀ n, Orientation.{0} n)
    (B : ∀ n, Module.Basis (Relative A n) ℤ (C3_7.C R n))
    (hb : ∀ n i, B n i = (homol ℤ n).map (diskMap R.sub n (R.label n (i,1))) (o n 1))
    (d : Relative A k) (c : Relative A (k+1)) :
    ((B k).repr (CellChains.boundary R.sub ℤ ℤ k (B (k+1) c)) d : ZMod 2) =
      open Classical in if Incident k A d c then 1 else 0 := by
  haveI := h.connected
  have hp : IsCoveringMap (π b) := P202.Topology.covering_to_library (HCellCover.deckOrbit b).1
  let f : CellularMap (Total b) X :=
    ⟨⟨π b,hp.continuous⟩,fun n => by rw [R.sk]; exact fun _ h => h⟩
  have hf : MapsTo f.map R.sub.carrier A.carrier := by rw [R.full]; exact fun _ h => h
  let P (n : ℕ) := layerPush R.sub A f hf n
  have disk (n) (i : Relative A n) :
      P n (B n i) = (homol ℤ n).map (diskMap A n i) (o n 1) := by
    have eq : diskMap R.sub n (R.label n (i,1)) ≫ onLayer R.sub A f hf n = diskMap A n i := by
      apply PairMap.ext
      ext t
      exact Subtype.ext (R.projects n i 1 t.down)
    rw [hb]
    change ((homol ℤ n).map _ ≫ (homol ℤ n).map (onLayer R.sub A f hf n)) _ = _
    rw [← CategoryTheory.Functor.map_comp,eq]
  obtain ⟨T,ht⟩ := basisDown ℤ A k (o k)
  have repr : T.repr.toLinearMap.comp (P k).hom = (B k).repr.toLinearMap := by
    apply (B k).ext
    intro i
    change T.repr (P k (B k i)) = (B k).repr (B k i)
    have e1 : P k (B k i) = T i := (disk k i).trans (ht i).symm
    rw [e1,Module.Basis.repr_self,Module.Basis.repr_self]
  have com : P (k+1) ≫ CellChains.boundary A ℤ ℤ k =
      CellChains.boundary R.sub ℤ ℤ k ≫ P k :=
    CellChains.commute ℤ ℤ (onLayer R.sub A f hf (k+1)) (onLayer R.sub A f hf k)
      (lower R.sub (k+1)) (lower A (k+1)) rfl k
  have eq := entriesDown ℤ (Int.castRingHom (ZMod 2)) h hk (o k) (o (k+1)) T ht d c
  have er (x) : T.repr (P k x) = (B k).repr x := DFunLike.congr_fun repr x
  have eq1 : P k (CellChains.boundary R.sub ℤ ℤ k (B (k+1) c)) =
      CellChains.boundary A ℤ ℤ k ((homol ℤ (k+1)).map (diskMap A (k+1) c) (o (k+1) 1)) :=
    (congrArg (fun m => m (B (k+1) c)) com.symm).trans
      (congrArg (CellChains.boundary A ℤ ℤ k) (disk (k+1) c))
  rw [← er,eq1]
  exact eq

theorem evenBoundary : CycleSpec.evenBoundary := by
  intro X _ _ k hk A h b _ R e
  obtain ⟨o,B,he,hb,_⟩ := basisData h R e
  have ent := entriesUp h hk R o B hb
  have eq : liftedSum h R e = (letI := topFinite h; ∑ c, B (k+1) c) := by
    simp only [liftedSum,hb,he]
  rw [eq]
  exact even_of_entries h R B ent

theorem detection : CycleSpec.detection := by
  intro X _ _ k hk A h b _ R e L W χ z
  obtain ⟨o,B,he,hb,triv⟩ := basisData h R e
  have ent := entriesUp h hk R o B hb
  have eq : liftedSum h R e = (letI := topFinite h; ∑ c, B (k+1) c) := by
    simp only [liftedSum,hb,he]
  rw [eq]
  exact detect_of_entries h W χ B triv ent z


private abbrev F₂ := ZMod 2
private abbrev topDisk (A : Subcomplex X) (n : ℕ) (e : OriK F₂ n) (c : Relative A n) :=
  (homol F₂ n).map (diskMap A n c) (e 1)

private theorem topCycle (h : Adapted k A) (hk : 3 ≤ k) (e : OriK F₂ (k+1)) :
    letI := topFinite h
    CellChains.boundary A F₂ F₂ k (∑ c, topDisk A (k+1) e c) = 0 := by
  classical
  letI := topFinite h
  obtain ⟨o⟩ := (CellChains.columns F₂ F₂ A k).2.1
  obtain ⟨B,hB⟩ := basisDown F₂ A k o
  have entry (d : Relative A k) (c : Relative A (k+1)) :
      B.repr (CellChains.boundary A F₂ F₂ k (topDisk A (k+1) e c)) d =
      if Incident k A d c then 1 else 0 := entriesDown F₂ (RingHom.id _) h hk o e B hB d c
  apply B.repr.injective
  ext d
  obtain ⟨a,b,ne,inc⟩ := h.two d
  simp only [map_sum,Finsupp.finsetSum_apply,entry,inc,map_zero,Finsupp.zero_apply]
  have split (i : Relative A (k+1)) :
      (if i = a ∨ i = b then (1 : F₂) else 0) =
        (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
    split_ifs <;> simp_all
  simp only [split,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  decide

private theorem topLift (h : Adapted k A) (hk : 3 ≤ k) (e : OriK F₂ (k+1)) :
    letI := topFinite h
    ∃ u, (homol F₂ (k+1)).map (CycleSpec.project A (k+1)) u = ∑ c, topDisk A (k+1) e c := by
  letI := topFinite h
  apply (ShortComplex.moduleCat_exact_iff _).mp (CellChains.proj_exact A F₂ F₂ (k+1))
  change (CellChains.complex A F₂ F₂).d (k+1) ((ComplexShape.down ℕ).next (k+1)) _ = 0
  rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (k+1) k by simp)]
  simpa only [CellChains.complex,ChainComplex.of_d] using topCycle h hk e

private theorem generatorMap {V W : ModuleCat.{0} F₂} (f : V ⟶ W) [IsIso f] (v : V) :
    IsGenerator F₂ (f v) ↔ IsGenerator F₂ v := by
  have eq : (fun t : F₂ => t • f v) = (asIso f).toLinearEquiv ∘ (fun t : F₂ => t • v) := by
    funext t
    exact (map_smul f.hom t v).symm
  unfold IsGenerator
  rw [eq]
  exact Function.Bijective.of_comp_iff' (asIso f).toLinearEquiv.bijective _

private theorem stageOpen (h : Adapted k A) : IsOpen (stage A (k+2)) := by
  have eq : stage A (k+2) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨m,c,hc⟩ := mem_iUnion₂.mp (show x ∈ ⋃ n, ⋃ c, openCell X n c by
      rw [CWStructure.cover]; exact mem_univ _)
    exact Or.inr (mem_iUnion₂.mpr ⟨m,Nat.lt_succ_of_le (h.dimension m ⟨c⟩),mem_iUnion.mpr ⟨c,hc⟩⟩)
  rw [eq]; exact isOpen_univ

open JointTopology.Incidence.Local (restrict)
private theorem onCell (h : Adapted k A) (e : OriK F₂ (k+1))
    (u : (homol F₂ (k+1)).obj (stagePair A (k+2)))
    (hu : letI := topFinite h
          (homol F₂ (k+1)).map (CycleSpec.project A (k+1)) u = ∑ c, topDisk A (k+1) e c)
    (d : Relative A (k+1)) (x : X) (hx : x ∈ openCell X (k+1) d.val) (ha : x ∉ A.carrier) :
    IsGenerator F₂ ((homol F₂ (k+1)).map (toUnion A (k+2) ≫ pointRestriction A x ha) u) := by
  classical
  letI := topFinite h
  let y : stage A (k+2) :=
    ⟨x,Or.inr (mem_iUnion₂.mpr ⟨k+1,lt_add_one _,mem_iUnion.mpr ⟨d.val,hx⟩⟩)⟩
  let q := restrict (layer A (k+1)) y (outside d hx)
  let j := openLocalInclusion (stage A (k+2)) y
  let F := homol F₂ (k+1)
  have hj : IsIso (F.map j) := P202.LocalOrientation.openLocalInclusion_isIso F₂ _ (stageOpen h) y _
  have hd : IsIso (F.map (diskMap A (k+1) d ≫ q)) :=
    diskPoint F₂ h d ((h.topOpen d).preimage continuous_subtype_val) y hx
  have eq : toUnion A (k+2) ≫ pointRestriction A x ha =
      (CycleSpec.project A (k+1) ≫ q) ≫ j := PairMap.ext _ _ rfl
  have val : F.map (CycleSpec.project A (k+1) ≫ q) u =
      F.map (diskMap A (k+1) d ≫ q) (e 1) := by
    rw [F.map_comp,ModuleCat.comp_apply,hu,map_sum,Finset.sum_eq_single d]
    · rw [F.map_comp]; rfl
    · intro i _ ne
      change (F.map (diskMap A (k+1) i) ≫ F.map q) (e 1) = 0
      rw [← F.map_comp,diskOff F₂ d i ne y hx]
      rfl
    simp
  change IsGenerator F₂ (F.map _ u)
  rw [eq,F.map_comp,ModuleCat.comp_apply,generatorMap,val,generatorMap]
  have ee : (fun t : F₂ => t • e 1) = e := by
    funext t
    rw [← map_smul,smul_eq_mul,mul_one]
  unfold IsGenerator
  rw [ee]
  exact e.bijective

private theorem supportBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (c : OpenPartialHomeomorph X E) (x : X) (hx : x ∈ c.source)
    (ha : x ∉ A.carrier) (n : ℕ) :
    ∃ K : Set X, K ∈ 𝓝 x ∧ Disjoint K A.carrier ∧
      ∀ y (hy : y ∈ K), IsIso ((homol F₂ n).map (pointMap hy)) := by
  let U := c.target ∩ c.symm ⁻¹' A.carrierᶜ
  have ho : IsOpen U := c.symm.isOpen_inter_preimage (CWTopology.closed A).isOpen_compl
  have hm : c x ∈ U := ⟨c.map_source hx,by simpa only [mem_preimage,mem_compl_iff,c.left_inv hx] using ha⟩
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hm)
  let L := Metric.closedBall (c x) r
  let K := c.symm '' L
  have hl : L ⊆ c.target := fun _ h => (sub h).1
  have hk : K ⊆ c.source := image_subset_iff.mpr fun _ h => c.map_target (hl h)
  have ck : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hl)).isClosed
  have eq (z : X) (hz : z ∈ c.source) : z ∈ K ↔ c z ∈ L := by
    rw [show K = c.source ∩ c ⁻¹' L from c.symm_image_eq_source_inter_preimage hl]
    exact and_iff_right hz
  refine ⟨K,?_,?_,?_⟩
  · have nh := c.continuousAt hx (Metric.closedBall_mem_nhds (c x) hr)
    exact Filter.mem_of_superset (Filter.inter_mem (c.open_source.mem_nhds hx) nh)
      (fun z hz => (eq z hz.1).mpr hz.2)
  · apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact (sub hz).2
  intro y hy
  apply (P202.LocalOrientation.partialHomeomorph_pointMap_isIso_iff F₂ c K ck hk L
    Metric.isClosed_closedBall hl eq hy n).mpr
  exact P202.LocalOrientation.closedBall_pointMap_isIso F₂ F₂ ((eq y (hk hy)).mp hy) n

private theorem fundamentalOfCharts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : Adapted k A) (hk : 3 ≤ k)
    (charts : ∀ x : X, x ∉ A.carrier → ∃ c : OpenPartialHomeomorph X E, x ∈ c.source) :
    Fundamental h := by
  letI := topFinite h
  obtain ⟨e⟩ := (CellChains.columns F₂ F₂ A (k+1)).2.1
  obtain ⟨u,hu⟩ := topLift h hk e
  refine ⟨e,u,hu,?_⟩
  intro x ha
  obtain ⟨c,hc⟩ := charts x ha
  obtain ⟨K,hK,hdis,iso⟩ := supportBall c x hc ha (k+1)
  obtain ⟨m,i,hi⟩ := mem_iUnion₂.mp (show x ∈ ⋃ n, ⋃ i, openCell X n i by
    rw [CWStructure.cover]; exact mem_univ _)
  obtain ⟨d,hd⟩ := h.pure m i
  have hx : x ∈ closure (openCell X (k+1) d.val) := by
    rw [P202.Topology.closureOpenCell]
    apply hd
    rw [← P202.Topology.closureOpenCell]
    exact subset_closure hi
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx K hK
  let q : total A ⟶ supportedPair X K :=
    ⟨𝟙 _,fun _ h h' => disjoint_left.mp hdis h' h⟩
  let F := homol F₂ (k+1)
  let v := F.map (toUnion A (k+2) ≫ q) u
  have point (z : X) (hz : z ∈ K) (ha : z ∉ A.carrier) :
      IsGenerator F₂ (F.map (toUnion A (k+2) ≫ pointRestriction A z ha) u) ↔
      IsGenerator F₂ v := by
    have eq : toUnion A (k+2) ≫ pointRestriction A z ha =
        (toUnion A (k+2) ≫ q) ≫ pointMap hz := PairMap.ext _ _ rfl
    have hi := iso z hz
    rw [eq,F.map_comp,ModuleCat.comp_apply]
    exact generatorMap _ _
  have ya : y ∉ A.carrier := disjoint_left.mp hdis hy
  exact (point x (mem_of_mem_nhds hK) ha).mpr
    ((point y hy ya).mp (onCell h e u hu d y hy' ya))

private theorem subtypeChart {Y : Type} [TopologicalSpace Y] {S U : Set Y}
    (ho : IsOpen U) (hs : U ⊆ S) (x : S) (hx : x.val ∈ U) :
    ∃ c : OpenPartialHomeomorph S Y, x ∈ c.source ∧ c x = x.val := by
  letI : Nonempty S := ⟨x⟩
  let T : Set S := Subtype.val ⁻¹' U
  let f : S → Y := Subtype.val
  let p := (show InjOn f T from Subtype.val_injective.injOn).toPartialEquiv f T
  have emb : IsOpenEmbedding (T.domRestrict f) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
    have eq : range (T.domRestrict f) = U := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩; exact z.property
      intro hy
      exact ⟨⟨⟨y,hs hy⟩,hy⟩,rfl⟩
    rw [eq]; exact ho
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict p
    continuous_subtype_val.continuousOn emb.isOpenMap (ho.preimage continuous_subtype_val),hx,rfl⟩

private theorem sphereChart (n : ℕ) (x : Sphere (n+1)) :
    ∃ c : OpenPartialHomeomorph (↥(Sphere (n+1))) (Eucl n), x ∈ c.source := by
  letI : Fact (Module.finrank ℝ (Eucl (n+1)) = n+1) := ⟨by simp [Eucl]⟩
  refine ⟨stereographic' n (-x),?_⟩
  rw [stereographic'_source]
  intro he
  have eq : x.val = -x.val := congrArg Subtype.val (show x = -x from he)
  have h0 : x.val = 0 := by
    have h : (2 : ℝ) • x.val = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact eq
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hn : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.property
  simp [h0] at hn

theorem fundamentalClass : CycleSpec.fundamentalClass := by
  intro k hk
  constructor
  · intro _ A ha h
    apply fundamentalOfCharts (E := ℝ × Eucl k) h hk
    intro x hx
    rw [ha] at hx
    have ht : x.1.val ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne x.1.property.1 (fun e => hx (Or.inl (Subtype.ext e.symm))),
        lt_of_le_of_ne x.1.property.2 (fun e => hx (Or.inr (Subtype.ext e)))⟩
    obtain ⟨e,he,_⟩ := subtypeChart isOpen_Ioo Ioo_subset_Icc_self x.1 ht
    obtain ⟨g,hg⟩ := sphereChart k x.2
    exact ⟨e.prod g,he,hg⟩
  intro b H _ A ha h
  apply fundamentalOfCharts (E := Eucl (k+1)) h hk
  intro x hx
  rw [ha] at hx
  let U := ⋂ i, {y | H.radius i < dist y (H.pole i)}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hs : U ⊆ H.domain := fun _ hy i => le_of_lt (mem_iInter.mp hy i)
  have hu : x.val ∈ U := mem_iInter.mpr fun i =>
    lt_of_le_of_ne (x.property i) (fun he => hx ⟨i,he.symm⟩)
  obtain ⟨c,hc,eq⟩ := subtypeChart ho hs x hu
  obtain ⟨e,he⟩ := sphereChart (k+1) x.val
  refine ⟨c.trans e,?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hc,show c x ∈ e.source by rw [eq]; exact he⟩


/-- Projection and reduction in top degree. The formula on disk generators
determines the map uniquely since all sheets coincide. It applies to any
choice of the mod-two orientation in the fundamental class theorem. -/
theorem reduceTop (h : Adapted k A) (R : Lifted A b) (e : Orientation.{0} (k+1))
    (o : ZMod 2 ≃ₗ[ZMod 2] (homol (ZMod 2) (k+1)).obj (referenceDiskPair.{0} (k+1))) :
    letI := topFinite h
    ∃! p : C3_7.C R (k+1) →ₗ[ℤ] group A (ZMod 2) (ZMod 2) (k+1),
      (∀ c g, p ((homol ℤ (k+1)).map (diskMap R.sub (k+1) (R.label _ (c,g))) (e 1)) =
        (homol (ZMod 2) (k+1)).map (diskMap A (k+1) c) (o 1)) ∧
      p (liftedSum h R e) =
        ∑ c : Relative A (k+1), (homol (ZMod 2) (k+1)).map (diskMap A (k+1) c) (o 1) := by
  letI := topFinite h
  haveI := h.simplyConnected
  obtain ⟨a,B,he,hb,_⟩ := basisData h R e
  let v (c : Relative A (k+1)) := (homol (ZMod 2) (k+1)).map (diskMap A (k+1) c) (o 1)
  let p := (B (k+1)).constr ℤ v
  have gen (c : Relative A (k+1)) (g : Pi1 X b) :
      (homol ℤ (k+1)).map (diskMap R.sub (k+1) (R.label _ (c,g))) (e 1) = B (k+1) c := by
    rw [hb,he,Subsingleton.elim g (1 : Pi1 X b)]
  refine ⟨p,⟨?_,?_⟩,?_⟩
  · intro c g
    rw [gen]
    exact (B (k+1)).constr_basis ℤ v c
  · simp only [liftedSum,map_sum,gen]
    exact Finset.sum_congr rfl fun c _ => (B (k+1)).constr_basis ℤ v c
  intro q hq
  apply (B (k+1)).ext
  intro c
  have eq := hq.1 c 1
  rw [gen] at eq
  exact eq.trans ((B (k+1)).constr_basis ℤ v c).symm

end IndexGeometry.TOP08.MonoCells
