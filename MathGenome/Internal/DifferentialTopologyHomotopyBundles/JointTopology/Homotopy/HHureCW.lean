import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAttConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHureCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHureLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellChains
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202.Cellular
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
open P202Specs.RelativeFundamentalClass.Triple P202Specs.ChainLES
open JointTopology.CellQuotients
namespace JointTopology.Homotopy.HHureCW
open HDiskClass.Spec HRel.Spec C1_2.Spec C1_9.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private JointTopology.CellQuotients.stageSubcomplex from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellQuotients
open private JointTopology.CWTopology.layer from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
open P202.Topology.HomotopyExtension
variable {X : Type u} [TopologicalSpace X]

section
variable [CWStructure X] (A : Subcomplex X)

lemma noCells {m i : ℕ} (ha : skeletonLT X m ⊆ A.carrier) (hi : i < m) :
    IsEmpty (Index A i) := by
  refine ⟨fun c => c.property (selected_of_openCell_mem A c.val
    ⟨⟨0,Metric.mem_ball_self one_pos⟩,rfl⟩ (ha ?_))⟩
  exact Set.mem_iUnion₂.mpr ⟨i,hi,Set.mem_iUnion.mpr ⟨c.val,⟨_,rfl⟩⟩⟩

lemma vanishes {m i : ℕ} (ha : skeletonLT X m ⊆ A.carrier) (hi : i < m) :
    Subsingleton ((R i).obj (boundaryPair X A.carrier)) := by
  have := noCells A ha hi
  obtain ⟨e,_⟩ := diskSum ℤ ℤ A i i
  have hz : IsZero (CellChains.group A ℤ ℤ i) :=
    ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun a b => e.symm.injective (Finsupp.ext fun c => isEmptyElim c)⟩
  obtain ⟨f,_⟩ := CellChains.comparison.{0,0,u} ℤ ℤ
  exact ModuleCat.isZero_iff_subsingleton.mp ((f A i).isZero_iff.mp
    (ShortComplex.isZero_homology_of_isZero_X₂ ((CellChains.complex A ℤ ℤ).sc i) hz))

lemma connected {m : ℕ} (hm : 1 ≤ m) (ha : skeletonLT X m ⊆ A.carrier) :
    relativeConnected (m-1) A.carrier := by
  obtain ⟨L,_,he⟩ := CWTopology.relativeStages A
  apply HAttConn.connectivity hm
  refine ⟨L,fun i hi => ?_⟩
  obtain ⟨e,_⟩ := he i
  exact ⟨fun c => (noCells A ha hi).false (e.symm c)⟩

lemma lowBase {W : Set X} (s : A.carrier ⊆ W) (x : A.carrier)
    (hv : ∀ k : ℕ, k < 2 → skeleton X k = {x.val}) :
    ∃ _ : CWStructure (inside A.carrier W),
      ∀ k : ℕ, k < 2 → skeleton (inside A.carrier W) k = {point s x} := by
  obtain ⟨C,e,he⟩ := CWTopology.induced A
  let i : A.carrier ≃ₜ inside A.carrier W :=
    { toFun := point s
      invFun := fun a => ⟨a.val.val,a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨D,hD⟩ := HCWCylinder.transfer i
  refine ⟨D,fun k hk => Set.ext fun y => ?_⟩
  obtain ⟨a,rfl⟩ := i.surjective y
  obtain ⟨⟨m,c⟩,z,hz⟩ := HCells.selectCell a
  obtain ⟨b,rfl⟩ := (e m).surjective c
  obtain ⟨d,hd⟩ := HCWCylinder.charts hD m (e m b)
  have hy : i a ∈ openCell (inside A.carrier W) m d :=
    ⟨z,(hd _).trans (congrArg i hz)⟩
  have hx : a.val ∈ openCell X m b.val :=
    ⟨z,(he m b _).symm.trans (congrArg Subtype.val hz)⟩
  constructor
  · intro h
    obtain ⟨l,hl,t⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨f,hf⟩ := Set.mem_iUnion.mp t
    have eq : (⟨m,d⟩ : Σ j, Cell (inside A.carrier W) j) = ⟨l,f⟩ :=
      CWStructure.disjoint_interiors.elim_set (Set.mem_univ _) (Set.mem_univ _) _ hy hf
    have : m = l := congrArg Sigma.fst eq
    have ha : a.val ∈ skeleton X k :=
      Set.mem_iUnion₂.mpr ⟨m,by omega,Set.mem_iUnion.mpr ⟨b.val,hx⟩⟩
    rw [hv k hk] at ha
    exact congrArg i (Subtype.ext ha)
  · intro h
    have heq : a = x := i.injective h
    have h0 : a.val ∈ skeleton X 0 := by
      rw [heq,show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,hv 0 (by decide)]
      rfl
    have hm := HCWCylinder.vertexDim h0 hx
    exact Set.mem_iUnion₂.mpr ⟨m,by omega,Set.mem_iUnion.mpr ⟨d,hy⟩⟩

end

/-- View the attachment inside its upper stage, retaining its parametrized disks. -/
def internalLayer {U V : Set X} {m : ℕ} (L : CellAttachment U V m) :
    CellAttachment (inside U V) Set.univ m where
  le := Set.subset_univ _
  Index := L.Index
  attach c := ⟨fun t => point L.le (L.attach c t),
    ((continuous_subtype_val.comp (L.attach c).continuous).subtype_mk _).subtype_mk _⟩
  disk c := ⟨fun t => ⟨L.disk c t,trivial⟩,(L.disk c).continuous.subtype_mk _⟩
  boundary c t := Subtype.ext (L.boundary c t)
  interior_distinct := fun _ _ h => L.interior_distinct (congrArg Subtype.val h)
  interior_new := L.interior_new
  quotient_map := by
    let i : inside U V ≃ₜ U :=
      { toFun := fun a => ⟨a.val.val,a.property⟩
        invFun := point L.le
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let j := Homeomorph.sumCongr i (Homeomorph.refl (Σ _ : L.Index, Disk m))
    convert (Homeomorph.Set.univ V).symm.isQuotientMap.comp
      (L.quotient_map.comp j.isQuotientMap) using 1
    funext a
    cases a <;> rfl

lemma basisCriterion {G I M : Type*} [Group G] [AddCommGroup M]
    (e : G ≃ (I →₀ ℤ)) (em : ∀ a b, e (a*b) = e a + e b)
    (f : (I →₀ ℤ) ≃+ M) (h : G → M) (hm : ∀ a b, h (a*b) = h a + h b)
    (hg : ∀ i, h (e.symm (Finsupp.single i 1)) = f (Finsupp.single i 1)) :
    Function.Bijective h := by
  let g : (I →₀ ℤ) →+ M := AddMonoidHom.mk' (h ∘ e.symm) (by
    intro a b
    have hh : e.symm (a+b) = e.symm a * e.symm b := by
      apply e.injective
      rw [em, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    simp only [Function.comp_apply,hh,hm])
  have eq (a) : g a = f a := by
    induction a using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add a b ia ib => rw [map_add,map_add,ia,ib]
    | single i k =>
      have h1 : g (Finsupp.single i 1) = f (Finsupp.single i 1) := hg i
      have hk : Finsupp.single i k = k • Finsupp.single i (1 : ℤ) := by
        classical
        ext j
        by_cases hji : i = j <;> simp [hji]
      rw [hk,map_zsmul,map_zsmul,h1]
  have he : h = f ∘ e := by
    ext a
    exact (congrArg h (e.symm_apply_apply a)).symm.trans (eq (e a))
  rw [he]
  exact f.bijective.comp e.bijective

open HMarkedDisk.Spec
variable {A : Set X} {n : ℕ}

lemma movingMap {x y : A} {p : Path x y} {a : relativeCube n A x}
    {b : relativeCube n A y} (F : C1_3.Spec.Moving p a b) :
    (R (n+1)).map (rep a) = (R (n+1)).map (rep b) := by
  apply (JointTopology.Singular.relativeHomology_conditional ℤ ℤ
    (f := rep a) (g := rep b) ?_ ((n+1 : ℕ) : ℤ)).1
  refine ⟨{ toFun := fun z => F.toHomotopy (z.1,z.2.down)
            continuous_toFun := F.continuous.comp
              (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
            map_zero_left := fun z => F.apply_zero z.down
            map_one_left := fun z => F.apply_one z.down }, ?_⟩
  intro t z
  change F.toHomotopy (t,z.val.down) ∈ A
  rcases z.property with hj | ht
  · exact ((F.trace t).1 _ hj).symm ▸ (p t).property
  · exact (F.trace t).2 ht

open P202Specs.CellularChains
abbrev chart (n : ℕ) := (HMarkedDisk.charts n).choose

/-- The moving basepoint and marked homotopies preserve the pushforward of the disk class. -/
lemma generator (L : CellAttachment A Set.univ (n+2)) (x : A) (c : L.Index)
    (b : relativePi (n+1) A x)
    (hb : HHureLayer.Spec.represents L x (chart (n+1)) c b)
    (f : referenceDiskPair.{u} (n+2) ⟶ boundaryPair X A)
    (hf : ∀ t, f.map (ULift.up t) = HHureLayer.Spec.characteristic L c t)
    {z : ∀ j, Volume.{u} (j+1)} {h : Family.{u}} (hform : formula z h) :
    h n X A x b =
      (R (n+2)).map f ((R (n+2)).map (HDiskClass.diskIso (n+1)).hom (z n)) := by
  obtain ⟨y,a,p,E,⟨F⟩,hp,rfl⟩ := hb
  obtain ⟨b,⟨G⟩⟩ := (C1_3.existence.2 X A y x p (n+1)).2 a
  rw [hp a b G,hform,← movingMap G,← ModuleCat.comp_apply,← Functor.map_comp]
  apply congrArg (fun k : Volume.{u} (n+1) ⟶ (R (n+2)).obj (boundaryPair X A) => k (z n))
  symm
  let d := chart (n+1)
  apply (JointTopology.Singular.relativeHomology_conditional ℤ ℤ
    (f := (HDiskClass.diskIso (n+1)).hom ≫ f) (g := rep a) ?_ ((n+2 : ℕ) : ℤ)).1
  refine ⟨{ toFun := fun w => F (w.1,d w.2.down)
            continuous_toFun := F.continuous.comp (continuous_fst.prodMk
              (d.continuous.comp (continuous_uliftDown.comp continuous_snd)))
            map_zero_left := fun w => (F.apply_zero _).trans (hf _).symm
            map_one_left := fun w => (F.apply_one _).trans
              (congrArg a.val (d.symm_apply_apply w.down)) }, ?_⟩
  intro t w
  exact (F.prop t).2 ((HMarkedDisk.charts (n+1)).choose_spec _ |>.mpr w.property)

section
variable [CWStructure X] (B : Subcomplex X)

theorem layerBijective (n : ℕ) (v : stage B (n+2))
    (hc : ∃ _ : CWStructure (inside (stage B (n+2)) (stage B (n+3))),
      ∀ k : ℕ, k < 2 → skeleton (inside (stage B (n+2)) (stage B (n+3))) k =
        {point (JointTopology.CWTopology.layer B (n+2)).le v})
    {z : ∀ j, Volume.{u} (j+1)} {h : Family.{u}} (hform : formula z h)
    (ha : additive h) (hz : ∃ e : Volume.{u} (n+1) ≃ₗ[ℤ] ℤ, e (z n) = 1) :
    Function.Bijective (h n (stage B (n+3)) _
      (point (JointTopology.CWTopology.layer B (n+2)).le v)) := by
  obtain ⟨C,hC⟩ := hc
  let L := internalLayer (JointTopology.CWTopology.layer B (n+2))
  let x : inside (stage B (n+2)) (stage B (n+3)) := point (JointTopology.CWTopology.layer B (n+2)).le v
  obtain ⟨G,hG,_⟩ := C1_2.groups _ _ x n
  obtain ⟨e,em,eg⟩ := HHureLayer.layer (stage B (n+3)) (inside (stage B (n+2)) (stage B (n+3))) x hC n L (chart (n+1))
    (HMarkedDisk.charts _).choose_spec G hG
  obtain ⟨f,hf⟩ := diskSum ℤ ℤ B (n+2) (n+2)
  obtain ⟨a,az⟩ := hz
  let g := a.symm.toAddEquiv.trans
    ((R (n+2)).mapIso (HDiskClass.diskIso (n+1))).toLinearEquiv.toAddEquiv
  let F := (Finsupp.mapRange.addEquiv (ι := Index B (n+2)) g).trans ({ toEquiv := f.toEquiv, map_add' := map_add f })
  apply basisCriterion e em F _ (ha n _ _ x G hG)
  intro i
  have hi := (eg i _).mpr (e.apply_symm_apply (Finsupp.single i 1))
  refine (generator L x i _ hi (diskMap B (n+2) i) (fun _ => rfl) hform).trans ?_
  change _ = f (Finsupp.mapRange g g.map_zero (Finsupp.single i 1))
  rw [Finsupp.mapRange_single,hf]
  have he : a.symm 1 = z n := a.symm_apply_eq.mpr az.symm
  change _ = (R (n+2)).map (diskMap B (n+2) i) ((R (n+2)).map (HDiskClass.diskIso (n+1)).hom (a.symm 1))
  rw [he]
  rfl
end

section
variable {W : Set X} (s : A ⊆ W) (x : A) (n : ℕ) {h : Family.{u}}

lemma naturalExtend (hn : natural h)
    (a : relativePi (n+1) (inside A W) (point s x)) :
    h n X A x (extend s x (n+1) a) =
      (R (n+2)).map (tripleInclusion A W) (h n W _ (point s x) a) :=
  hn n W X _ A (point s x) x ⟨Subtype.val,continuous_subtype_val⟩ (fun _ ha => ha) rfl a

lemma surjTriple (hn : natural h)
    (hb : Function.Surjective (h n W _ (point s x)))
    (hz : Subsingleton ((R (n+2)).obj (boundaryPair X W))) :
    Function.Surjective (h n X A x) := by
  have hse := shortExact_of_degreewise_shortExact (tripleSequence K s)
    (Singular.tripleHomology ℤ ℤ X A W s).1.1
  have hz' := ModuleCat.isZero_iff_subsingleton.mpr hz
  have epi : Epi ((R (n+2)).map (tripleInclusion A W)) :=
    (hse.homology_exact₂ ((n+2 : ℕ) : ℤ)).epi_f (hz'.eq_zero_of_tgt _)
  intro y
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp epi y
  obtain ⟨a,rfl⟩ := hb b
  exact ⟨_,naturalExtend s x n hn a⟩

/-- Lift a relation by homology exactness, realize it by a cube, and use homotopy exactness. -/
lemma injTriple (hn : natural h) (ha : additive h) (hc : compatible h)
    (hb : Function.Injective (h n W _ (point s x)))
    (hs : Function.Surjective (h (n+1) X W (inW s x)))
    (hz : Subsingleton (relativePi (n+1) W (inW s x))) :
    Function.Injective (h n X A x) := by
  obtain ⟨G,hG,h1,_⟩ := C1_2.groups X A x n
  have ker (a : relativePi (n+1) A x) (he : h n X A x a = 0) : a = 1 := by
    obtain ⟨b,rfl⟩ := (C1_9.secondExact s x n a).mpr (Subsingleton.elim _ _)
    rw [naturalExtend s x n hn] at he
    obtain ⟨d,hd⟩ := hc n X A W s x
    have hse := shortExact_of_degreewise_shortExact (tripleSequence K s) d
    obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (hse.homology_exact₁ ((n+3 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ) (by simp; omega))
        (h n W _ (point s x) b) he
    obtain ⟨u,rfl⟩ := hs y
    obtain ⟨a,rfl⟩ := Quotient.exists_rep u
    obtain ⟨t,ht,ht'⟩ := hd a
    have eq : cls t = b := hb (ht'.symm.trans hy)
    refine ((C1_9.firstExact s x n b).mp ⟨cls a,?_⟩).trans h1
    change cls (C1_2.restrictCube (point s x) (topFace a)) = b
    exact (congrArg cls (Subtype.ext (ContinuousMap.ext fun p => (ht p).symm))).trans eq
  intro a b he
  have hz1 : h n X A x 1 = 0 := by
    have e := ha n X A x G hG 1 1
    rw [one_mul] at e
    exact add_left_cancel ((add_zero _).trans e) |>.symm
  apply mul_inv_eq_one.mp
  apply ker
  rw [ha n X A x G hG,he,← ha n X A x G hG,mul_inv_cancel,hz1]
end

section
variable [CWStructure X] {z : ∀ j, Volume.{u} (j+1)} {h : Family.{u}}
  (hz : ∀ j, ∃ e : Volume.{u} (j+1) ≃ₗ[ℤ] ℤ, e (z j) = 1)
  (hf : formula z h) (ha : additive h) (hn : natural h)

include hz hf ha in
lemma bottom (B : Subcomplex X) (x : B.carrier) (n : ℕ)
    (hv : ∀ k : ℕ, k < 2 → skeleton X k = {x.val})
    (hl : skeletonLT X (n+2) ⊆ B.carrier) :
    ∃ (W : Subcomplex X) (s : B.carrier ⊆ W.carrier),
      skeletonLT X (n+3) ⊆ W.carrier ∧
      Function.Bijective (h n W.carrier _ (point s x)) := by
  obtain ⟨W,hw,_⟩ := JointTopology.CellQuotients.stageSubcomplex B (n+3)
  refine ⟨W,?_⟩
  rw [hw]
  have s : B.carrier ⊆ stage B (n+3) := Set.subset_union_left
  refine ⟨s,Set.subset_union_right,?_⟩
  have eq : B.carrier = stage B (n+2) := (Set.union_eq_self_of_subset_right hl).symm
  have base := lowBase B s x hv
  suffices aux : ∀ (U : Set X) (t : U ⊆ stage B (n+3)) (y : U), U = stage B (n+2) →
      (∃ _ : CWStructure (inside U (stage B (n+3))),
        ∀ k : ℕ, k < 2 → skeleton (inside U (stage B (n+3))) k = {point t y}) →
      Function.Bijective (h n (stage B (n+3)) _ (point t y)) from
    aux _ s x eq base
  intro U t y hu hc
  subst U
  exact layerBijective B n y hc hf ha (hz n)

include hz hf ha hn in
lemma surjective (B : Subcomplex X) (x : B.carrier) (n : ℕ)
    (hv : ∀ k : ℕ, k < 2 → skeleton X k = {x.val})
    (hl : skeletonLT X (n+2) ⊆ B.carrier) :
    Function.Surjective (h n X B.carrier x) := by
  obtain ⟨W,s,hw,hb⟩ := bottom hz hf ha B x n hv hl
  exact surjTriple s x n hn hb.2 (vanishes W hw (Nat.lt_succ_self _))

end

/-- Apply the triple with the entire tail of cells above the bottom layer.
Only surjectivity in the next degree is needed to lift a homology relation.
This follows from the same bottom-layer argument with the enlarged base. -/
theorem cw : Spec.cw.{u} := by
  obtain ⟨z,h,f,hz,hf,hn,ha,hc,hs,hsp⟩ := HDiskClass.construction.{u}
  refine ⟨z,h,f,hz,hf,hn,ha,hc,hs,hsp,?_⟩
  intro X _ _ B x n hv hl
  refine ⟨⟨?_,surjective hz hf ha hn B x n hv hl⟩,fun _ hi => vanishes B hl hi⟩
  obtain ⟨W,s,hw,hb⟩ := bottom hz hf ha B x n hv hl
  apply injTriple s x n hn ha hc hb.1
  · exact surjective hz hf ha hn W (inW s x) (n+1) hv hw
  · exact (connected W (by omega) hw).2 (n+1) (by omega) (inW s x)

end JointTopology.Homotopy.HHureCW
