import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuasifibrationExcision
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RealizationPushoutComparison
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RealizationPushoutComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeCubeLifting
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
import Mathlib.Topology.Homotopy.Product
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PowerRealization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.WeakEquivalenceThroughSkeleta

noncomputable section
open CategoryTheory Limits Opposite KTheoryFoundations.ReducedBarSpec
open JointTopology.Homotopy.HPi.Spec
open scoped Simplicial unitInterval

namespace IndexGeometry.TOP05.PowerRealization

variable (X : SimplicialSpace.{0})

abbrev Chart (n : SimplexCategory) := kProd (X.obj (op n)) (simplex.obj n)

def stage (d : ℕ) : Set (realize X) :=
  {z | ∃ n : SimplexCategory, n.len ≤ d ∧ ∃ p : Chart X n, characteristic X n p = z}

theorem stage_mono : Monotone (stage X) := by
  rintro i j h z ⟨n,hn,p,rfl⟩
  exact ⟨n,hn.trans h,p,rfl⟩

theorem stage_exhaust (z : realize X) : ∃ d, z ∈ stage X d := by
  let : TopologicalSpace Prop := ⊤
  let F : realize X ⟶ TopCat.of Prop := TopCat.ofHom
    ⟨fun y => ∃ d, y ∈ stage X d, continuous_top⟩
  let G : realize X ⟶ TopCat.of Prop := TopCat.ofHom (ContinuousMap.const _ True)
  have h : F = G := by
    apply coend.hom_ext
    intro n
    ext p : 1
    exact propext ⟨fun _ => trivial, fun _ => ⟨n.len,n,le_rfl,p,rfl⟩⟩
  change F z
  rw [h]
  exact trivial

theorem continuous_realize {Z : Type} [TopologicalSpace Z] (g : realize X → Z)
    (h : ∀ n, Continuous (fun p : Chart X n => g (characteristic X n p))) :
    Continuous g := by
  let a : ∀ n : SimplexCategory, (realizationDiagram X |>.obj (op n)).obj n ⟶ TopCat.of Z :=
    fun n => @TopCat.ofHom (Chart X n) Z (Chart X n).str _ ⟨_,h n⟩
  let b : realize X ⟶ TopCat.of Z := coend.desc (F := realizationDiagram X) a (by
    intro i j f
    ext p : 1
    exact congrArg g (characteristic_relation X f p.1 p.2))
  have e : (fun z => b z) = g := by
    funext z
    obtain ⟨_,n,_,p,rfl⟩ := stage_exhaust X z
    change (coend.ι (realizationDiagram X) n ≫ b) p = _
    unfold b
    erw [coend.ι_desc]
    rfl
  exact e ▸ (show Continuous (fun z => b z) from b.hom.continuous)

theorem compact_stage (ht : ∀ d, T1Space (stage X d))
    (K : Set (realize X)) (hK : IsCompact K) : ∃ d, K ⊆ stage X d := by
  classical
  by_contra! h
  choose z hz hn using fun d => Set.not_subset.mp (h d)
  let U := fun i : ℕ => (z '' Set.Ici i)ᶜ
  have ho (i : ℕ) : IsOpen (U i) := by
    apply (continuous_Prop (p := fun x => x ∈ U i)).mp
    apply continuous_realize
    intro n
    apply continuous_Prop.mpr
    let c : Chart X n → stage X n.len :=
      fun p => ⟨characteristic X n p,n,le_rfl,p,rfl⟩
    have hc : Continuous c := (characteristic X n).hom.continuous.subtype_mk _
    have ht' : T1Space (stage X n.len) := ht _
    have fin : (Subtype.val ⁻¹' (z '' Set.Ici i) : Set (stage X n.len)).Finite := by
      apply Set.Finite.subset ((Set.finite_Iio n.len).image z |>.preimage
        (f := @Subtype.val _ (stage X n.len)) Subtype.val_injective.injOn)
      rintro x ⟨j,hj,he⟩
      refine ⟨j,?_,he⟩
      exact lt_of_not_ge fun hj' => hn j (he.symm ▸ stage_mono X hj' x.property)
    exact (fin.isClosed.preimage hc).isOpen_compl
  have cover : K ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨d,hd⟩ := stage_exhaust X x
    refine Set.mem_iUnion.mpr ⟨d,?_⟩
    rintro ⟨j,hj,rfl⟩
    exact hn j (stage_mono X hj hd)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U ho cover
  obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (hs (hz (s.sup id)))
  exact hu ⟨_,Finset.le_sup (f := id) hi,rfl⟩

variable {X} {Y : SimplicialSpace.{0}} (f : X ⟶ Y)

theorem stage_maps (d : ℕ) : Set.MapsTo (realizeMap f) (stage X d) (stage Y d) := by
  rintro _ ⟨n,hn,p,rfl⟩
  exact ⟨n,hn,(f.app _ p.1,p.2),(realizeMap_characteristic f n p.1 p.2).symm⟩

def stageMap (d : ℕ) : C(stage X d, stage Y d) :=
  ⟨fun x => ⟨realizeMap f x,stage_maps f d x.property⟩,
    ((realizeMap f).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem weak_of_stages (hx : ∀ d, T1Space (stage X d)) (hy : ∀ d, T1Space (stage Y d))
    (hw : ∀ d, weakEquivalence (stageMap f d)) :
    weakEquivalence (realizeMap f).hom := by
  apply (KTheoryFoundations.Topology.whiteheadCompatibility _).mp
  apply KTheoryFoundations.Topology.isWeakEquivalence_of_stages (stage X) (stage Y)
    (realizeMap f).hom (stage_mono X) (stage_mono Y) (compact_stage X hx)
    (compact_stage Y hy) (stage_maps f)
  exact fun d => (KTheoryFoundations.Topology.whiteheadCompatibility (stageMap f d)).mpr (hw d)

open KTheoryFoundations.Topology hiding ReducedSimplicialBar SimplicialSpace
open P202.Cellular

/-- A closed subspace with homotopy extension for arbitrary targets in Type 0. -/
def ProperPair {Z : Type} [TopologicalSpace Z] (A : Set Z) : Prop :=
  IsClosed A ∧ ∀ (T : TopCat.{0}) (g : C(Z,T)) (h : C(I × A,T)),
    (∀ a : A, h (0,a) = g a) →
    ∃ H : C(I × Z,T), (∀ z, H (0,z) = g z) ∧ ∀ t (a : A), H (t,a.val) = h (t,a)

theorem subcomplex_proper {B : SSet.{0}} (R : B.Subcomplex) :
    ProperPair (Set.range (realization.map R.ι)) := by
  let := realizationCWStructure B
  refine ⟨(realizationSubcomplexClosedEmbedding R).isClosed_range,?_⟩
  rw [← realizationCWSubcomplex_carrier]
  intro T g h h0
  let A := realizationCWSubcomplex R
  let b : C(A,T) := ⟨fun x => h (1,x), h.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  let H : (g.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion A)).Homotopy b :=
    ⟨h,h0,fun _ => rfl⟩
  obtain ⟨_,K,hK⟩ := P202.Topology.cwHomotopyExtension (realization.obj B) T A g b H
  exact ⟨K.toContinuousMap,K.map_zero_left,hK⟩

variable {A B : SSet.{0}} {J : Type} (i : J → (A ⟶ B))

def imageUnion : B.Subcomplex where
  obj n := {a | ∃ j, ∃ b, (i j).app n b = a}
  map {n m} f := by
    rintro a ⟨j,b,rfl⟩
    exact ⟨j,A.map f b,congrArg (fun g => g b) ((i j).naturality f)⟩

theorem realized_imageUnion :
    Set.range (realization.map (imageUnion i).ι) =
      {x | ∃ j, x ∈ Set.range (realization.map (i j))} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨n,a,t,rfl⟩ := exists_simplexMap_eq _ z
    obtain ⟨j,b,hb⟩ := a.property
    refine ⟨j,simplexMap b t,?_⟩
    rw [← TopCat.comp_app, ← TopCat.comp_app, simplexMapNaturality, simplexMapNaturality]
    rw [hb]
    rfl
  · rintro ⟨j,z,rfl⟩
    obtain ⟨n,a,t,rfl⟩ := exists_simplexMap_eq _ z
    let b : (imageUnion i).toSSet.obj (op n) := ⟨(i j).app _ a,j,a,rfl⟩
    refine ⟨simplexMap b t,?_⟩
    rw [← TopCat.comp_app, ← TopCat.comp_app, simplexMapNaturality, simplexMapNaturality]
    rfl

theorem kify_realization_str (B : SSet.{0}) :
    (kifyFunctor.obj (realization.obj B)).str = (realization.obj B).str := by
  let := compactlyGeneratedRealization B
  apply le_antisymm
  · exact continuous_id_iff_le.mp (kifyForget.app (realization.obj B)).hom.continuous
  · exact continuous_id_iff_le.mp ((kificationContinuity (realization.obj B) (realization.obj B) id).mpr continuous_id)

theorem source_proper (D : ReducedSimplicialBar.{0}) (m : ℕ) (S : Fin (m+1) → Prop) :
    ProperPair {x |
      ∃ j, S j ∧ x ∈ Set.range ((realizedRows D).space.map (SimplexCategory.σ j).op)} := by
  let a := fun j : {j // S j} => D.rows.map (SimplexCategory.σ j.val).op
  have h := subcomplex_proper (imageUnion a)
  rw [realized_imageUnion] at h
  simp only [Subtype.exists, a, exists_prop] at h
  let B := D.rows.obj (op ⦋m+1⦌)
  change @ProperPair (realization.obj B) (kifyFunctor.obj (realization.obj B)).str
    {x | ∃ j, S j ∧ x ∈ Set.range (realization.map (D.rows.map (SimplexCategory.σ j).op))}
  rw [kify_realization_str]
  exact h

section NDR
variable {Z : Type} [TopologicalSpace Z] {L : Set Z}
  (u : C(Z,I)) (H : C(I × Z,Z))
  (hu : ∀ x, u x = 0 ↔ x ∈ L) (h0 : ∀ x, H (0,x) = x)
  (hf : ∀ t x, x ∈ L → H (t,x) = x) (he : ∀ x, u x < 1 → H (1,x) ∈ L)

private def speed (p : I × Z) : I :=
  ⟨min 1 (p.1.val / (2 * (u p.2).val)),
    le_min zero_le_one (div_nonneg p.1.property.1 (mul_nonneg (by norm_num) (u p.2).property.1)),
    min_le_left _ _⟩

include hu hf in
private theorem continuous_motion :
    Continuous (fun p : I × Z => H (speed u p,p.2)) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : u p.2 = 0
  · rw [continuousAt_def]
    intro W hW
    obtain ⟨V,hVW,hV,hp⟩ := mem_nhds_iff.mp hW
    change H (speed u p,p.2) ∈ V at hp
    rw [hf _ _ ((hu _).mp h)] at hp
    obtain ⟨a,b,_,hb,ha,hb',hab⟩ := generalized_tube_lemma
      (isCompact_univ (X := I)) (isCompact_singleton (x := p.2))
      (hV.preimage H.continuous) (by
        rintro ⟨s,x⟩ ⟨_,hx⟩
        change x = p.2 at hx
        change H (s,x) ∈ V
        rw [hx,hf _ _ ((hu _).mp h)]
        exact hp)
    apply Filter.mem_of_superset ((hb.preimage continuous_snd).mem_nhds
      (show p.2 ∈ b from hb' rfl))
    exact fun q hq => hVW (hab (show (speed u q,q.2) ∈ a ×ˢ b from ⟨ha trivial,hq⟩))
  · have h' : (u p.2).val ≠ 0 := fun e => h (Subtype.ext e)
    apply H.continuous.continuousAt.comp (f := fun q : I × Z => (speed u q,q.2))
    apply ContinuousAt.prodMk _ continuous_snd.continuousAt
    unfold speed
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    exact continuousAt_const.min (continuous_fst.subtype_val.continuousAt.div
      (continuous_const.mul (u.continuous.comp continuous_snd).subtype_val).continuousAt
      (mul_ne_zero (by norm_num) h'))

include hu hf h0 he in
theorem proper_of_ndr : ProperPair L := by
  classical
  have cl : IsClosed L := by
    rw [show L = u ⁻¹' {0} by ext x; exact (hu x).symm]
    exact isClosed_singleton.preimage u.continuous
  refine ⟨cl,?_⟩
  intro T g h hh
  let r := fun p : I × Z => 2 * (u p.2).val
  have cr : Continuous r := continuous_const.mul (u.continuous.comp continuous_snd).subtype_val
  let U : Set (I × Z) := {p | p.1.val ≤ r p}
  let V : Set (I × Z) := {p | r p ≤ p.1.val}
  have hV (p : I × Z) (hp : p ∈ V) : H (1,p.2) ∈ L := by
    apply he
    change 2 * (u p.2).val ≤ p.1.val at hp
    change (u p.2).val < (1 : ℝ)
    linarith [p.1.property.2]
  let time := fun p : I × Z => (⟨max 0 (p.1.val - r p), le_max_left _ _,
    max_le zero_le_one (sub_le_self _ (mul_nonneg (by norm_num) (u p.2).property.1)
      |>.trans p.1.property.2)⟩ : I)
  have ct : Continuous time :=
    (continuous_const.max (continuous_fst.subtype_val.sub cr)).subtype_mk _
  let G := fun p : I × Z => g (H (speed u p,p.2))
  let F := fun p : I × Z => if e : p ∈ V then h (time p,⟨H (1,p.2),hV p e⟩) else G p
  have left (p : I × Z) (hp : p ∈ U) : F p = G p := by
    unfold F
    split
    · rename_i e
      have eq := le_antisymm (show p.1.val ≤ r p from hp) (show r p ≤ p.1.val from e)
      rw [show time p = 0 by apply Subtype.ext; change max 0 (p.1.val - r p) = 0; simp [eq],hh]
      change g (H (1,p.2)) = g (H (speed u p,p.2))
      by_cases hz : u p.2 = 0
      · rw [hf _ _ ((hu _).mp hz),hf _ _ ((hu _).mp hz)]
      · have hr : r p ≠ 0 := mul_ne_zero (by norm_num) (fun e => hz (Subtype.ext e))
        rw [show speed u p = 1 by
          apply Subtype.ext
          change min 1 (p.1.val / r p) = (1 : ℝ)
          rw [eq,div_self hr,min_self]]
    · rfl
  have cu : ContinuousOn F U :=
    (g.continuous.comp (continuous_motion u H hu hf)).continuousOn.congr left
  have cv : ContinuousOn F V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have c : Continuous (fun p : V => h (time p.val,⟨H (1,p.val.2),hV _ p.property⟩)) :=
      h.continuous.comp ((ct.comp continuous_subtype_val).prodMk
        ((H.continuous.comp (continuous_const.prodMk
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
    exact c.congr fun p => by simp only [Set.domRestrict,F,dite_eq_left p.property]
  have cf := cu.union_of_isClosed cv (isClosed_le continuous_fst.subtype_val cr)
    (isClosed_le cr continuous_fst.subtype_val)
  rw [show U ∪ V = Set.univ from Set.eq_univ_of_forall fun p => le_total p.1.val (r p),continuousOn_univ] at cf
  refine ⟨⟨F,cf⟩,?_,?_⟩
  · intro z
    change F (0,z) = _
    rw [left _ (show ((0 : I),z) ∈ U from mul_nonneg (by norm_num) (u z).property.1)]
    change g (H (speed u (0,z),z)) = _
    rw [show speed u (0,z) = 0 by apply Subtype.ext; simp [speed],h0]
  · intro t z
    have ez := (hu _).mpr z.property
    have rz : r (t,z.val) = 0 := by simp [r,ez]
    have v : (t,z.val) ∈ V := rz.le.trans t.property.1
    change F (t,z.val) = _
    unfold F
    rw [dite_eq_left v]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      change max 0 (t.val - r (t,z.val)) = t.val
      rw [rz,sub_zero,max_eq_right t.property.1]
    · exact Subtype.ext (hf _ _ z.property)

end NDR

def ProperRows (W : SimplicialSpace.{0}) : Prop :=
  (∀ n, UCompactlyGeneratedSpace.{0} (W.obj n)) ∧
  (∀ n, T2Space (W.obj n)) ∧
  ∀ (m : ℕ) (S : Fin (m+1) → Prop), ProperPair
    {x | ∃ j, S j ∧ x ∈ Set.range (W.map (SimplexCategory.σ j).op)}

open private realizationT2 from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

theorem proper_rows (D : ReducedSimplicialBar.{0}) : ProperRows (realizedRows D).space := by
  refine ⟨fun n => ?_,fun n => ?_,source_proper D⟩
  · exact compactlyGeneratedKification (realization.obj (D.rows.obj n))
  · let B := D.rows.obj n
    change @T2Space (realization.obj B) (kifyFunctor.obj (realization.obj B)).str
    rw [kify_realization_str]
    exact realizationT2 B

section Skeleta
variable (W : SimplicialSpace.{0})

open private compactlyGenerated_prod_of_compact from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

theorem simplex_t2 (n : SimplexCategory) : T2Space (simplex.{0}.obj n) := by
  let B := Convexity.StdSimplex ℝ (Fin (n.len + 1))
  let : T2Space B := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let e : simplex.{0}.obj n ≃ₜ B := Homeomorph.ulift
  exact e.isEmbedding.t2Space

theorem simplex_compact (n : SimplexCategory) : CompactSpace (simplex.{0}.obj n) := by
  let B := Convexity.StdSimplex ℝ (Fin (n.len + 1))
  let e : simplex.{0}.obj n ≃ₜ B := Homeomorph.ulift
  exact e.symm.compactSpace

abbrev Piece (n : ℕ) := W.obj (op ⦋n⦌) × simplex.{0}.obj ⦋n⦌

def cell (n : ℕ) (p : Piece W n) : realize W := characteristic W ⦋n⦌ p

theorem cell_cont (hw : ProperRows W) (n : ℕ) : Continuous (cell W n) := by
  let := hw.1 (op ⦋n⦌)
  let := simplex_t2 ⦋n⦌
  let := simplex_compact ⦋n⦌
  let : CompactlyGeneratedSpace (Piece W n) := compactlyGenerated_prod_of_compact
  exact (characteristic W ⦋n⦌).hom.continuous.comp
    ((kificationContinuity (TopCat.of (Piece W n)) (TopCat.of (Piece W n)) id).mpr continuous_id)

abbrev underlying : SSet.{0} := W ⋙ forget TopCat

open private InteriorRepresentative InteriorRepresentative.dim InteriorRepresentative.simplex InteriorRepresentative.point InteriorRepresentative.mk reduceSimplex reduceSimplex_map reduceSimplex_reducesTo
  reduceSimplex_interior Positive exists_support_face positive_map_of_epi from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem normal_exists :
    ∃ r : realize W → InteriorRepresentative (underlying W),
      ∀ n (p : Piece W n), r (cell W n p) =
        reduceSimplex (X := underlying W) (n := ⦋n⦌) p.1 p.2.down := by
  let Z := InteriorRepresentative (underlying W)
  let : TopologicalSpace Z := ⊤
  let a : ∀ n : SimplexCategory, (realizationDiagram W |>.obj (op n)).obj n ⟶ TopCat.of Z :=
    fun n => @TopCat.ofHom (Chart W n) Z (Chart W n).str _ ⟨fun p =>
      reduceSimplex (X := underlying W) (n := n) p.1 p.2.down,continuous_top⟩
  let b : realize W ⟶ TopCat.of Z := coend.desc (F := realizationDiagram W) a (by
    intro i j f
    ext p : 1
    exact reduceSimplex_map (X := underlying W) f p.1 p.2.down)
  refine ⟨fun z => b z,fun n p => ?_⟩
  change (coend.ι (realizationDiagram W) ⦋n⦌ ≫ b) p = _
  unfold b
  erw [coend.ι_desc]
  rfl

private def normal := (normal_exists W).choose

def degree (z : realize W) := InteriorRepresentative.dim (normal W z)

theorem degree_le (n : ℕ) (p : Piece W n) : degree W (cell W n p) ≤ n := by
  unfold degree normal
  rw [(normal_exists W).choose_spec]
  obtain ⟨m,a,ha,b,hb,_⟩ :=
    reduceSimplex_reducesTo (X := underlying W) (n := ⦋n⦌) p.1 p.2.down
  exact (SimplexCategory.len_le_of_epi b).trans (SimplexCategory.len_le_of_mono a)

def regular (n : ℕ) (p : Piece W n) : Prop :=
  p.1 ∈ (underlying W).nonDegenerate n ∧ Positive (n := ⦋n⦌) p.2.down

private theorem normal_regular {n : ℕ} {p : Piece W n} (h : regular W n p) :
    normal W (cell W n p) =
      InteriorRepresentative.mk (X := underlying W) n ⟨p.1,h.1⟩ p.2.down h.2 := by
  unfold normal
  rw [(normal_exists W).choose_spec]
  exact reduceSimplex_interior (X := underlying W)
    (InteriorRepresentative.mk n ⟨p.1,h.1⟩ p.2.down h.2)

theorem degree_regular {n : ℕ} {p : Piece W n} (h : regular W n p) :
    degree W (cell W n p) = n := by
  unfold degree
  rw [normal_regular W h]

theorem cell_inj_regular (n : ℕ) : Set.InjOn (cell W n) {p | regular W n p} := by
  intro p hp q hq e
  have h := (normal_regular W hp).symm.trans ((congrArg (normal W) e).trans (normal_regular W hq))
  have h' := congrArg (fun z : InteriorRepresentative (underlying W) =>
    (⟨InteriorRepresentative.dim z, (InteriorRepresentative.simplex z).val,
      ULift.up (InteriorRepresentative.point z)⟩ : Σ m, Piece W m)) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h').2

abbrev Row (n : ℕ) := W.obj (op ⦋n⦌)
abbrev Delta (n : ℕ) := simplex.{0}.obj ⦋n⦌

open SimplexCategory (δ)

def degeneracies (n : ℕ) : Set (Row W (n+1)) :=
  ⋃ i : Fin (n+1), Set.range (W.map (SimplexCategory.σ i).op)

def boundary (n : ℕ) : Set (Delta (n+1)) :=
  ⋃ i : Fin (n+2), Set.range (simplex.map (δ i))

theorem face_retraction {n : ℕ} (i : Fin (n+2)) :
    ∃ b : ⦋n+1⦌ ⟶ ⦋n⦌, δ i ≫ b = 𝟙 _ := by
  cases i using Fin.lastCases with
  | last =>
    exact ⟨SimplexCategory.σ (Fin.last n),SimplexCategory.δ_comp_σ_succ (i := Fin.last n)⟩
  | cast i => exact ⟨SimplexCategory.σ i,SimplexCategory.δ_comp_σ_self⟩

theorem face_closed {n : ℕ} (i : Fin (n+2)) :
    Topology.IsClosedEmbedding (simplex.{0}.map (δ i)) := by
  let := simplex_t2 ⦋n+1⦌
  obtain ⟨b,hb⟩ := face_retraction i
  have h : Function.LeftInverse (simplex.{0}.map b) (simplex.map (δ i)) := by
    intro x
    rw [← TopCat.comp_app, ← Functor.map_comp,hb,simplex.map_id]
    rfl
  exact h.isClosedEmbedding (simplex.map b).hom.continuous (simplex.map (δ i)).hom.continuous

theorem degeneracy_closed (hw : ProperRows W) {n : ℕ} (i : Fin (n+1)) :
    Topology.IsClosedEmbedding (W.map (SimplexCategory.σ i).op) := by
  let := hw.2.1 (op ⦋n+1⦌)
  have h : Function.LeftInverse (W.map (δ i.castSucc).op) (W.map (SimplexCategory.σ i).op) := by
    intro x
    rw [← TopCat.comp_app,← Functor.map_comp,← op_comp,SimplexCategory.δ_comp_σ_self,
      op_id,W.map_id]
    rfl
  exact h.isClosedEmbedding (W.map _).hom.continuous (W.map _).hom.continuous

theorem boundary_iff {n : ℕ} (t : Delta (n+1)) :
    t ∈ boundary n ↔ ¬ Positive (n := ⦋n+1⦌) t.down := by
  constructor
  · intro h
    obtain ⟨i,⟨s⟩,rfl⟩ := Set.mem_iUnion.mp h
    intro ht
    apply (ht i).ne'
    change (s.map (δ i)).weights i = 0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j,hj⟩
    exact Fin.succAbove_ne i j hj
  · intro h
    obtain ⟨m,a,ha,s,hs,e⟩ := exists_support_face (n := ⦋n+1⦌) t.down
    have na : ¬ Function.Surjective a.toOrderHom := by
      intro hsur
      have : Epi a := SimplexCategory.epi_iff_surjective.mpr hsur
      apply h
      rw [← e]
      exact positive_map_of_epi a hs
    obtain ⟨i,b,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective a na
    refine Set.mem_iUnion.mpr ⟨i,simplex.map b (ULift.up s),?_⟩
    erw [← TopCat.comp_app,← Functor.map_comp]
    exact congrArg ULift.up e

theorem irregular_iff {n : ℕ} (p : Piece W (n+1)) :
    ¬ regular W (n+1) p ↔ p.1 ∈ degeneracies W n ∨ p.2 ∈ boundary n := by
  rw [boundary_iff,regular,not_and_or,← SSet.mem_degenerate_iff_notMem_nonDegenerate,
    SSet.degenerate_eq_iUnion_range_σ]
  rfl

theorem regular_zero (p : Piece W 0) : regular W 0 p := by
  constructor
  · rw [SSet.nonDegenerate_zero]
    trivial
  · intro i
    let t : Convexity.StdSimplex ℝ (Fin 1) := p.2.down
    change 0 < t.weights (show Fin 1 from i)
    have h : t = Convexity.StdSimplex.single (show Fin 1 from i) := Subsingleton.elim _ _
    rw [h]
    simp [Convexity.StdSimplex.single]


theorem irregular_lower {n : ℕ} {p : Piece W (n+1)} (hp : ¬ regular W (n+1) p) :
    ∃ q : Piece W n, cell W n q = cell W (n+1) p := by
  obtain ⟨x,t⟩ := p
  rcases (irregular_iff W _).mp hp with h|h
  · obtain ⟨i,y,hy⟩ := Set.mem_iUnion.mp h
    change W.map (SimplexCategory.σ i).op y = x at hy
    subst x
    exact ⟨(y,simplex.map (SimplexCategory.σ i) t),
      (characteristic_relation W (SimplexCategory.σ i) y t).symm⟩
  · obtain ⟨i,s,hs⟩ := Set.mem_iUnion.mp h
    change simplex.map (δ i) s = t at hs
    subst t
    exact ⟨(W.map (δ i).op x,s),characteristic_relation W (δ i) x s⟩

theorem degree_stage {d : ℕ} {z : realize W} (h : z ∈ stage W d) : degree W z ≤ d := by
  obtain ⟨⟨n⟩,hn,p,rfl⟩ := h
  exact (degree_le W n p).trans hn

theorem attaching_iff {n : ℕ} (p : Piece W (n+1)) :
    cell W (n+1) p ∈ stage W n ↔ ¬ regular W (n+1) p := by
  constructor
  · exact fun h hp => Nat.not_succ_le_self n ((degree_regular W hp).ge.trans (degree_stage W h))
  · intro h
    obtain ⟨q,hq⟩ := irregular_lower W h
    exact ⟨⦋n⦌,le_rfl,q,hq⟩

theorem closed_step (hw : ProperRows W) {n : ℕ} {A : Set (realize W)}
    (hc : IsClosed (cell W n ⁻¹' A)) (ha : A ⊆ stage W n) :
    IsClosed (cell W (n+1) ⁻¹' A) := by
  let D := fun i : Fin (n+1) => Prod.map (W.map (SimplexCategory.σ i).op) (id : Delta (n+1) → _)
  let E := fun i : Fin (n+1) => Prod.map (id : Row W n → _) (simplex.map (SimplexCategory.σ i))
  let F := fun i : Fin (n+2) => Prod.map (id : Row W (n+1) → _) (simplex.map (δ i))
  let G := fun i : Fin (n+2) => Prod.map (W.map (δ i).op) (id : Delta n → _)
  have hd (i : Fin (n+1)) (p : Row W n × Delta (n+1)) :
      cell W (n+1) (D i p) = cell W n (E i p) :=
    characteristic_relation W (SimplexCategory.σ i) p.1 p.2
  have hf (i : Fin (n+2)) (p : Row W (n+1) × Delta n) :
      cell W (n+1) (F i p) = cell W n (G i p) :=
    (characteristic_relation W (δ i) p.1 p.2).symm
  have eq : cell W (n+1) ⁻¹' A =
      (⋃ i, D i '' (E i ⁻¹' (cell W n ⁻¹' A))) ∪
      (⋃ i, F i '' (G i ⁻¹' (cell W n ⁻¹' A))) := by
    ext p
    constructor
    · intro hp
      have he := (irregular_iff W p).mp ((attaching_iff W p).mp (ha hp))
      rcases he with h|h
      · obtain ⟨i,x,hx⟩ := Set.mem_iUnion.mp h
        have e : D i (x,p.2) = p := Prod.ext hx rfl
        left
        refine Set.mem_iUnion.mpr ⟨i,(x,p.2),?_,e⟩
        change cell W n (E i (x,p.2)) ∈ A
        rw [← hd,e]
        exact hp
      · obtain ⟨i,t,ht⟩ := Set.mem_iUnion.mp h
        have e : F i (p.1,t) = p := Prod.ext rfl ht
        right
        refine Set.mem_iUnion.mpr ⟨i,(p.1,t),?_,e⟩
        change cell W n (G i (p.1,t)) ∈ A
        rw [← hf,e]
        exact hp
    · rintro (h|h)
      · obtain ⟨i,q,hq,rfl⟩ := Set.mem_iUnion.mp h
        change cell W (n+1) (D i q) ∈ A
        rw [hd]
        exact hq
      · obtain ⟨i,q,hq,rfl⟩ := Set.mem_iUnion.mp h
        change cell W (n+1) (F i q) ∈ A
        rw [hf]
        exact hq
  rw [eq]
  apply IsClosed.union <;> apply isClosed_iUnion_of_finite <;> intro i
  · have hD : Topology.IsClosedEmbedding (D i) :=
      (degeneracy_closed W hw i).prodMap .id
    have hE : Continuous (E i) := continuous_id.prodMap (simplex.map _).hom.continuous
    exact hD.isClosedMap _ (hc.preimage hE)
  · have hF : Topology.IsClosedEmbedding (F i) :=
      Topology.IsClosedEmbedding.id.prodMap (face_closed i)
    have hG : Continuous (G i) := (W.map _).hom.continuous.prodMap continuous_id
    exact hF.isClosedMap _ (hc.preimage hG)

def pad (n : ℕ) : Piece W n → Piece W (n+1) :=
  Prod.map (W.map (SimplexCategory.σ (0 : Fin (n+1))).op)
    (simplex.map (δ (Fin.castSucc (0 : Fin (n+1)))))

theorem cell_pad (n : ℕ) (p : Piece W n) : cell W (n+1) (pad W n p) = cell W n p := by
  unfold cell pad
  simp only [Prod.map]
  rw [characteristic_relation,← TopCat.comp_app,← Functor.map_comp,
    SimplexCategory.δ_comp_σ_self,simplex.map_id]
  rfl

theorem stage_range (d : ℕ) : stage W d = Set.range (cell W d) := by
  ext z
  constructor
  · rintro ⟨⟨m⟩,hm,p,rfl⟩
    change m ≤ d at hm
    induction d,hm using Nat.le_induction with
    | base => exact ⟨p,rfl⟩
    | succ n _ ih =>
      obtain ⟨q,hq⟩ := ih
      exact ⟨pad W n q,(cell_pad W n q).trans hq⟩
  · rintro ⟨p,rfl⟩
    exact ⟨⦋d⦌,le_rfl,p,rfl⟩

theorem closed_from_stage (hw : ProperRows W) {d : ℕ} {A : Set (realize W)}
    (ha : A ⊆ stage W d) (hc : IsClosed (cell W d ⁻¹' A)) : IsClosed A := by
  have all (n : ℕ) : IsClosed (cell W n ⁻¹' A) := by
    rcases le_total d n with h|h
    · induction n,h using Nat.le_induction with
      | base => exact hc
      | succ m hm ih => exact closed_step W hw ih (ha.trans (stage_mono W hm))
    · clear ha
      induction d,h using Nat.le_induction with
      | base => exact hc
      | succ m _ ih =>
        have cp : Continuous (pad W m) :=
          (W.map _).hom.continuous.prodMap (simplex.map _).hom.continuous
        have h' := hc.preimage cp
        rw [← Set.preimage_comp,show cell W (m+1) ∘ pad W m = cell W m from funext (cell_pad W m)] at h'
        exact ih h'
  rw [← isOpen_compl_iff]
  apply (continuous_Prop (p := fun x => x ∈ Aᶜ)).mp
  apply continuous_realize
  rintro ⟨n⟩
  apply continuous_Prop.mpr
  have cp : @Continuous (Piece W n) (Piece W n) (Chart W ⦋n⦌).str inferInstance id :=
    (kifyForget.app (TopCat.of (Piece W n))).hom.continuous
  exact @IsClosed.isOpen_compl (Piece W n) (Chart W ⦋n⦌).str _
    (@IsClosed.preimage (Piece W n) (Piece W n) (Chart W ⦋n⦌).str inferInstance id cp _ (all n))

theorem exists_regular (z : realize W) : ∃ n, ∃ p : Piece W n, regular W n p ∧ cell W n p = z := by
  obtain ⟨d,h⟩ := stage_exhaust W z
  induction d with
  | zero =>
    rw [stage_range] at h
    obtain ⟨p,hp⟩ := h
    exact ⟨0,p,regular_zero W p,hp⟩
  | succ n ih =>
    rw [stage_range] at h
    obtain ⟨p,rfl⟩ := h
    by_cases hp : regular W (n+1) p
    · exact ⟨_,p,hp,rfl⟩
    · exact ih ((attaching_iff W p).mpr hp)

theorem realization_t1 (hw : ProperRows W) : T1Space (realize W) := by
  constructor
  intro z
  obtain ⟨n,p,hp,rfl⟩ := exists_regular W z
  apply closed_from_stage W hw (d := n) (Set.singleton_subset_iff.mpr ⟨⦋n⦌,le_rfl,p,rfl⟩)
  have e : cell W n ⁻¹' {cell W n p} = {p} := by
    ext q
    constructor
    · intro h
      change cell W n q = cell W n p at h
      apply cell_inj_regular W n _ hp h
      change regular W n q
      cases n with
      | zero => exact regular_zero W q
      | succ m =>
        by_contra hq
        have a := degree_stage W ((attaching_iff W q).mpr hq)
        rw [h, degree_regular W hp] at a
        exact Nat.not_succ_le_self _ a
    · rintro rfl
      rfl
  erw [e]
  let := hw.2.1 (op ⦋n⦌)
  let := simplex_t2 ⦋n⦌
  exact isClosed_singleton


def projection (n : ℕ) (p : Piece W n) : stage W n := ⟨cell W n p,⦋n⦌,le_rfl,p,rfl⟩

theorem projection_quotient (hw : ProperRows W) (n : ℕ) :
    Topology.IsQuotientMap (projection W n) := by
  rw [Topology.isQuotientMap_iff_isClosed]
  constructor
  · rintro ⟨z,hz⟩
    rw [stage_range] at hz
    obtain ⟨p,rfl⟩ := hz
    exact ⟨p,rfl⟩
  intro s
  constructor
  · exact fun h => h.preimage ((cell_cont W hw n).subtype_mk _)
  · intro h
    have hh : IsClosed (Subtype.val '' s : Set (realize W)) := by
      apply closed_from_stage W hw (d := n)
      · exact fun _ ⟨x,_,e⟩ => e ▸ x.property
      · rwa [show cell W n ⁻¹' (Subtype.val '' s) = projection W n ⁻¹' s by
          ext x
          exact ⟨fun ⟨y,hy,e⟩ => show projection W n x ∈ s from (show y = projection W n x from Subtype.ext e) ▸ hy,
            fun hx => ⟨projection W n x,hx,rfl⟩⟩]
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      hh.preimage (continuous_subtype_val (p := fun x => x ∈ stage W n))

def attaching (n : ℕ) : Set (Piece W (n+1)) :=
  {p | p.1 ∈ degeneracies W n ∨ p.2 ∈ boundary n}

def attachInclusion (n : ℕ) : TopCat.of (attaching W n) ⟶ TopCat.of (Piece W (n+1)) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def attachMap (hw : ProperRows W) (n : ℕ) :
    TopCat.of (attaching W n) ⟶ TopCat.of (stage W n) :=
  TopCat.ofHom ⟨fun p => ⟨cell W (n+1) p.val,
    (attaching_iff W _).mpr ((irregular_iff W _).mpr p.property)⟩,
    ((cell_cont W hw _).comp continuous_subtype_val).subtype_mk _⟩

def nextStage (n : ℕ) : TopCat.of (stage W n) ⟶ TopCat.of (stage W (n+1)) :=
  TopCat.ofHom ⟨fun p => ⟨p.val, stage_mono W (Nat.le_succ _) p.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def chartMap (hw : ProperRows W) (n : ℕ) :
    TopCat.of (Piece W n) ⟶ TopCat.of (stage W n) :=
  TopCat.ofHom ⟨projection W n,(projection_quotient W hw n).continuous⟩

theorem skeleton_pushout (hw : ProperRows W) (n : ℕ) :
    IsPushout (attachInclusion W n) (attachMap W hw n)
      (chartMap W hw (n+1)) (nextStage W n) := by
  have hq : Topology.IsQuotientMap (chartMap W hw (n+1)).hom :=
    projection_quotient W hw (n+1)
  have fact (s : PushoutCocone (attachInclusion W n) (attachMap W hw n)) :
      Function.FactorsThrough s.inl.hom (chartMap W hw (n+1)).hom := by
    intro p q h
    have he : cell W (n+1) p = cell W (n+1) q :=
      congrArg (fun x : stage W (n+1) => x.val) h
    by_cases hp : cell W (n+1) p ∈ stage W n
    · have hr : cell W (n+1) q ∈ stage W n := he ▸ hp
      let a : attaching W n := ⟨p,(irregular_iff W p).mp ((attaching_iff W p).mp hp)⟩
      let b : attaching W n := ⟨q,(irregular_iff W q).mp ((attaching_iff W q).mp hr)⟩
      have hab : attachMap W hw n a = attachMap W hw n b := Subtype.ext he
      exact (CategoryTheory.congr_fun s.condition a).trans ((congrArg (fun z => s.inr z) hab).trans
        (CategoryTheory.congr_fun s.condition b).symm)
    · have hr : cell W (n+1) q ∉ stage W n := he ▸ hp
      exact congrArg s.inl.hom (cell_inj_regular W _ (not_not.mp (mt (attaching_iff W p).mpr hp))
        (not_not.mp (mt (attaching_iff W q).mpr hr)) he)
  refine IsPushout.of_isColimit' ⟨rfl⟩ ?_
  refine PushoutCocone.IsColimit.mk _ (fun s =>
    TopCat.ofHom (hq.lift s.inl.hom (fact s))) ?_ ?_ ?_
  · intro s
    exact TopCat.hom_ext (hq.lift_comp s.inl.hom (fact s))
  · intro s
    ext x : 1
    obtain ⟨p,hp⟩ := hq.surjective (nextStage W n x)
    have he : cell W (n+1) p = x.val := congrArg (fun z : stage W (n+1) => z.val) hp
    let a : attaching W n := ⟨p,(irregular_iff W p).mp
      ((attaching_iff W p).mp (he.symm ▸ x.property))⟩
    have ha : attachMap W hw n a = x := Subtype.ext he
    change hq.lift s.inl.hom (fact s) (nextStage W n x) = s.inr x
    rw [← hp,← ContinuousMap.comp_apply,hq.lift_comp]
    exact (CategoryTheory.congr_fun s.condition a).trans (congrArg (fun z => s.inr z) ha)
  · intro s g hg _
    ext x : 1
    obtain ⟨p,rfl⟩ := hq.surjective x
    exact (CategoryTheory.congr_fun hg p).trans
      (DFunLike.congr_fun (hq.lift_comp s.inl.hom (fact s)).symm p)

end Skeleta
open JointTopology.Homotopy.HWeakLaws
open KTheoryFoundations.Topology.RelativeCubeLifting

theorem weak_lift_iff {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (g : C(A,B)) :
    weakEquivalence g ↔ HasLift g :=
  (whiteheadCompatibility g).symm.trans (weakEquivalence_iff_hasRelativeCubeLifting g)

theorem weak_prod_id {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (g : C(A,B))
    (hg : weakEquivalence g) (T : Type) [TopologicalSpace T] :
    weakEquivalence (g.prodMap (ContinuousMap.id T)) := by
  apply (weak_lift_iff _).mpr
  intro n u v h
  obtain ⟨w,hw,⟨H⟩⟩ := (weak_lift_iff g).mp hg n
    (ContinuousMap.fst.comp u) (ContinuousMap.fst.comp v)
    (fun x => congrArg Prod.fst (h x))
  let t := ContinuousMap.snd.comp v
  exact ⟨w.prodMk t,fun x => Prod.ext (hw x) (congrArg Prod.snd (h x)).symm,
    ⟨H.prod (ContinuousMap.HomotopyRel.refl t _)⟩⟩

theorem weak_of_homeo {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (g : C(A,B)) (hg : IsHomeomorph g) : weakEquivalence g := by
  let e := hg.homeomorph g
  apply ofHomotopyInverse
  refine ⟨(e.symm : C(B,A)),?_,?_⟩
  · rw [show (e.symm : C(B,A)).comp g = ContinuousMap.id A by
      ext x; exact e.symm_apply_apply x]
  · rw [show g.comp (e.symm : C(B,A)) = ContinuousMap.id B by
      ext x; exact e.apply_symm_apply x]

def pieceMap (n : ℕ) : TopCat.of (Piece X n) ⟶ TopCat.of (Piece Y n) :=
  TopCat.ofHom ((f.app (op ⦋n⦌)).hom.prodMap (ContinuousMap.id (Delta n)))

theorem piece_natural (n : ℕ) (p : Piece X n) :
    realizeMap f (cell X n p) = cell Y n (pieceMap f n p) :=
  realizeMap_characteristic f ⦋n⦌ p.1 p.2

theorem piece_weak (hw : ∀ n, weakEquivalence (f.app n).hom) (n : ℕ) :
    weakEquivalence (pieceMap f n).hom :=
  weak_prod_id _ (hw (op ⦋n⦌)) (Delta n)

theorem zero_chart_weak (W : SimplicialSpace.{0}) (hw : ProperRows W) :
    weakEquivalence (chartMap W hw 0).hom := by
  apply weak_of_homeo
  apply isHomeomorph_iff_isQuotientMap_injective.mpr
  refine ⟨projection_quotient W hw 0,?_⟩
  intro p q he
  exact cell_inj_regular W 0 (regular_zero W p) (regular_zero W q)
    (congrArg (fun z : stage W 0 => z.val) he)

theorem zero_stage_weak (hx : ProperRows X) (hy : ProperRows Y)
    (hw : ∀ n, weakEquivalence (f.app n).hom) : weakEquivalence (stageMap f 0) := by
  apply (twoOfThree (chartMap X hx 0).hom _).2.2 (zero_chart_weak X hx)
  rw [show (stageMap f 0).comp (chartMap X hx 0).hom =
      (chartMap Y hy 0).hom.comp (pieceMap f 0).hom by
    apply ContinuousMap.ext
    intro p
    exact Subtype.ext (piece_natural f 0 p)]
  exact (twoOfThree _ _).1 (piece_weak f hw 0) (zero_chart_weak Y hy)


open KTheoryFoundations.RealizationPushoutSpec

/-- Weak comparison of ordinary pushouts along maps with HEP. -/
def PushoutGluing : Prop :=
  ∀ {A B C P A' B' C' P' : TopCat.{0}}
    {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ P} {l : C ⟶ P}
    {i' : A' ⟶ B'} {j' : A' ⟶ C'} {k' : B' ⟶ P'} {l' : C' ⟶ P'},
    IsPushout i j k l → IsPushout i' j' k' l' →
    HasHomotopyExtension i → HasHomotopyExtension i' →
    ∀ (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (p : P ⟶ P'),
    i ≫ b = a ≫ i' → j ≫ c = a ≫ j' → k ≫ p = b ≫ k' → l ≫ p = c ≫ l' →
    weakEquivalence a.hom → weakEquivalence b.hom → weakEquivalence c.hom →
    weakEquivalence p.hom

theorem proper_hep {A : Type} [TopologicalSpace A] {S : Set A} (hs : ProperPair S) :
    HasHomotopyExtension (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(S,A))) := by
  intro Z g b h
  obtain ⟨F,h0,hf⟩ := hs.2 Z g h.toContinuousMap h.map_zero_left
  let G : C(A,Z) := ⟨fun x => F (1,x), F.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  exact ⟨G,⟨F,h0,fun _ => rfl⟩,hf⟩

theorem piece_attaches (n : ℕ) : Set.MapsTo (pieceMap f (n+1))
    (attaching X n) (attaching Y n) := by
  intro p hp
  apply (irregular_iff Y _).mp
  apply (attaching_iff Y _).mp
  rw [← piece_natural]
  exact stage_maps f n ((attaching_iff X p).mpr ((irregular_iff X p).mpr hp))

def attachingMap (n : ℕ) : TopCat.of (attaching X n) ⟶ TopCat.of (attaching Y n) :=
  TopCat.ofHom ⟨fun p => ⟨pieceMap f (n+1) p.val,piece_attaches f n p.property⟩,
    ((pieceMap f (n+1)).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem stage_step (glue : PushoutGluing) (hx : ProperRows X) (hy : ProperRows Y)
    (hw : ∀ n, weakEquivalence (f.app n).hom) (n : ℕ)
    (ax : ProperPair (attaching X n)) (ay : ProperPair (attaching Y n))
    (ha : weakEquivalence (attachingMap f n).hom)
    (ih : weakEquivalence (stageMap f n)) : weakEquivalence (stageMap f (n+1)) := by
  refine glue (skeleton_pushout X hx n) (skeleton_pushout Y hy n)
    (proper_hep ax) (proper_hep ay) (attachingMap f n) (pieceMap f (n+1))
    (TopCat.ofHom (stageMap f n)) (TopCat.ofHom (stageMap f (n+1)))
    rfl ?_ ?_ rfl ha (piece_weak f hw _) ih
  · ext p : 1
    exact Subtype.ext (piece_natural f (n+1) p.val)
  · ext p : 1
    exact Subtype.ext (piece_natural f (n+1) p)

/-- Reduction to the finite skeletal comparison. -/
theorem of_finite_comparison
    (comparison : ∀ (W Z : SimplicialSpace.{0}) (g : W ⟶ Z),
      ProperRows W → ProperRows Z → (∀ n, weakEquivalence (g.app n).hom) →
      ∀ d, T1Space (stage W d) ∧ T1Space (stage Z d) ∧ weakEquivalence (stageMap g d)) :
    expected := by
  intro D Z g hw hc ht hn
  have hz : ProperRows Z := by
    refine ⟨hc,ht,fun m S => ?_⟩
    obtain ⟨u,H,h,h0,hf,he⟩ := hn (m+1) S
    exact proper_of_ndr u H h h0 hf he
  have c := comparison _ _ g (proper_rows D) hz hw
  exact weak_of_stages g (fun d => (c d).1) (fun d => (c d).2.1) (fun d => (c d).2.2)

theorem of_gluing (glue : PushoutGluing)
    (hp : ∀ (W : SimplicialSpace.{0}), ProperRows W → ∀ n, ProperPair (attaching W n))
    (ha : ∀ {W Z : SimplicialSpace.{0}} (g : W ⟶ Z), ProperRows W → ProperRows Z →
      (∀ n, weakEquivalence (g.app n).hom) → ∀ n, weakEquivalence (attachingMap g n).hom) :
    expected := by
  apply of_finite_comparison
  intro W Z g hw hz h d
  let := realization_t1 W hw
  let := realization_t1 Z hz
  refine ⟨inferInstance,inferInstance,?_⟩
  induction d with
  | zero => exact zero_stage_weak g hw hz h
  | succ n ih =>
    exact stage_step g glue hw hz h n (hp W hw n) (hp Z hz n) (ha g hw hz h n) ih

section Retractions

variable {Z : Type} [TopologicalSpace Z] {S : Set Z}

def wall (S : Set Z) : Set (I × Z) := {p | p.1 = 0 ∨ p.2 ∈ S}

theorem wall_retract (hs : ProperPair S) :
    ∃ r : C(I × Z,I × Z), (∀ p, r p ∈ wall S) ∧ ∀ p ∈ wall S, r p = p := by
  let g : C(Z,wall S) :=
    ⟨fun z => ⟨(0,z),Or.inl rfl⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩
  let h : C(I × S,wall S) :=
    ⟨fun p => ⟨(p.1,p.2.val),Or.inr p.2.property⟩,
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  obtain ⟨H,h0,hf⟩ := hs.2 (TopCat.of (wall S)) g h (fun _ => rfl)
  refine ⟨⟨fun p => (H p).val,continuous_subtype_val.comp H.continuous⟩,
    fun p => (H p).property,?_⟩
  rintro ⟨t,z⟩ (e|hz)
  · change t = 0 at e
    subst t
    exact congrArg Subtype.val (h0 z)
  · exact congrArg Subtype.val (hf t ⟨z,hz⟩)

theorem proper_of_wall (hc : IsClosed S) (r : C(I × Z,I × Z))
    (hr : ∀ p, r p ∈ wall S) (hf : ∀ p ∈ wall S, r p = p) : ProperPair S := by
  refine ⟨hc,?_⟩
  intro T g h h0
  let A : Set (I × Z) := {p | p.1 = 0}
  let B : Set (I × Z) := {p | p.2 ∈ S}
  let a : C(A,T) := ⟨fun p => g p.val.2,g.continuous.comp
    (continuous_snd.comp continuous_subtype_val)⟩
  let b : C(B,T) := ⟨fun p => h (p.val.1,⟨p.val.2,p.property⟩),
    h.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))⟩
  obtain ⟨k,ka,kb⟩ := P202.Topology.exists_closed_pasting A B
    (isClosed_eq continuous_fst continuous_const) (hc.preimage continuous_snd) a b (by
      rintro ⟨t,z⟩ ht hz
      change t = 0 at ht
      subst t
      exact (h0 ⟨z,hz⟩).symm)
  let R : C(I × Z,↥(A ∪ B)) := ⟨fun p => ⟨r p,hr p⟩,r.continuous.subtype_mk _⟩
  refine ⟨k.comp R,fun z => ?_,fun t z => ?_⟩
  · exact (congrArg k (show R (0,z) = ⟨(0,z),Or.inl rfl⟩ from
      Subtype.ext (hf _ (Or.inl rfl)))).trans (ka (0,z) rfl)
  · exact (congrArg k (show R (t,z.val) = ⟨(t,z.val),Or.inr z.property⟩ from
      Subtype.ext (hf _ (Or.inr z.property)))).trans (kb (t,z.val) z.property)

open P202.Topology.HomotopyExtension
variable (n : ℕ)

private theorem scale_bounds (p : Disk n × I) : 1 ≤ rayScale n p ∧ rayScale n p ≤ 2 := by
  have he := rayScale_mul n p
  have hl : 1 ≤ max (2 - (p.2 : ℝ)) (2 * ‖p.1.val‖) :=
    le_trans (by linarith [p.2.property.2]) (le_max_left _ _)
  have hu : max (2 - (p.2 : ℝ)) (2 * ‖p.1.val‖) ≤ 2 :=
    max_le (by linarith [p.2.property.1]) (by linarith [disk_norm_le n p.1])
  constructor <;> nlinarith [rayScale_pos n p]

private def travel : C(Disk n × I,I) where
  toFun p := ⟨rayScale n p - 1,by constructor <;> linarith [(scale_bounds n p).1,(scale_bounds n p).2]⟩
  continuous_toFun := by
    have h : Continuous (rayScale n) := continuous_const.div
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).max
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst).norm))
      (fun p => (ray_denom_pos n p).ne')
    exact (h.sub continuous_const).subtype_mk _

private theorem travel_zero (p : Disk n × I) (h : p.2 = 0 ∨ ‖p.1.val‖ = 1) :
    travel n p = 0 := by
  have he := congrArg (fun q : Disk n × I => q.2.val) (cylinderRetract_fixed n p h)
  change 2 - rayScale n p * (2 - p.2.val) = p.2.val at he
  apply Subtype.ext
  change rayScale n p - 1 = 0
  apply (mul_eq_zero.mp (show (rayScale n p - 1) * (2 - p.2.val) = 0 by linarith)).resolve_right
  linarith [p.2.property.2]

private def factor (p : (Disk n × I) × I) : ℝ := max 1 (rayScale n p.1 - p.2.val)

private theorem factor_bounds (p : (Disk n × I) × I) :
    1 ≤ factor n p ∧ factor n p ≤ rayScale n p.1 :=
  ⟨le_max_left _ _, max_le (scale_bounds n p.1).1 (sub_le_self _ p.2.property.1)⟩

private def slide : C((Disk n × I) × I,Disk n × I) where
  toFun p := (⟨factor n p • p.1.1.val,by
    have hp : 0 ≤ factor n p := zero_le_one.trans (factor_bounds n p).1
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right (factor_bounds n p).2 (norm_nonneg _)).trans
      (rayScale_bounds n p.1).1⟩,
    ⟨2 - factor n p * (2 - p.1.2.val),by
      have ht : 0 ≤ 2 - p.1.2.val := by linarith [p.1.2.property.2]
      constructor
      · linarith [(rayScale_bounds n p.1).2.1,mul_le_mul_of_nonneg_right (factor_bounds n p).2 ht]
      · linarith [mul_le_mul_of_nonneg_right (factor_bounds n p).1 ht,p.1.2.property.2]⟩)
  continuous_toFun := by
    have hs : Continuous (factor n) := by
      have h : Continuous (rayScale n) := continuous_const.div
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).max
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst).norm))
        (fun p => (ray_denom_pos n p).ne')
      exact continuous_const.max ((h.comp continuous_fst).sub continuous_snd.subtype_val)
    exact ((hs.smul (continuous_fst.fst.subtype_val)).subtype_mk _).prodMk
      ((continuous_const.sub (hs.mul (continuous_const.sub continuous_fst.snd.subtype_val))).subtype_mk _)


private theorem slide_fixed (p : Disk n × I) : slide n (p,travel n p) = p := by
  have h : factor n (p,travel n p) = 1 := by
    change max 1 (rayScale n p - (rayScale n p - 1)) = 1
    rw [sub_sub_cancel,max_self]
  apply Prod.ext
  · apply Subtype.ext
    change factor n (p,travel n p) • p.1.val = _
    rw [h,one_smul]
  · apply Subtype.ext
    change 2 - factor n (p,travel n p) * (2 - p.2.val) = _
    rw [h,one_mul,sub_sub_cancel]

private theorem slide_end (p : Disk n × I) : slide n (p,0) = cylinderRetract n p := by
  have h : factor n (p,0) = rayScale n p := by
    change max 1 (rayScale n p - 0) = _
    rw [sub_zero,max_eq_right (scale_bounds n p).1]
  apply Prod.ext
  · apply Subtype.ext
    change factor n (p,0) • p.1.val = rayScale n p • p.1.val
    rw [h]
  · apply Subtype.ext
    change 2 - factor n (p,0) * (2 - p.2.val) = 2 - rayScale n p * (2 - p.2.val)
    rw [h]

open private Positive realizationDiskHomeomorph realizationDiskHomeomorph_positive from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

def diskChart : Disk (n+1) ≃ₜ Delta (n+1) :=
  (realizationDiskHomeomorph (n+1)).trans Homeomorph.ulift.symm

theorem diskChart_boundary (x : Disk (n+1)) :
    diskChart n x ∈ boundary n ↔ ‖x.val‖ = 1 := by
  rw [boundary_iff]
  change ¬ Positive (n := ⦋n+1⦌) (realizationDiskHomeomorph (n+1) x) ↔ _
  rw [realizationDiskHomeomorph_positive,not_lt]
  exact ⟨fun h => le_antisymm (disk_norm_le _ _) h,fun h => h.ge⟩

theorem boundary_closed : IsClosed (boundary n) :=
  isClosed_iUnion_of_finite fun i => (face_closed i).isClosed_range

/-- Travel is the full radial displacement of the disk cylinder. Apply the
wall retraction for S at this time. Whatever time it returns is deducted
from the displacement. Thus outside S the disk moves all the way to the wall. -/
theorem proper_times_simplex (hs : ProperPair S) :
    ProperPair (Z := Z × Delta (n+1)) {p | p.1 ∈ S ∨ p.2 ∈ boundary n} := by
  obtain ⟨r,hr,hf⟩ := wall_retract hs
  let P := I × (Z × Delta (n+1))
  let d : C(P,Disk (n+1) × I) :=
    ⟨fun p => ((diskChart n).symm p.2.2,p.1),
      ((diskChart n).symm.continuous.comp continuous_snd.snd).prodMk continuous_fst⟩
  let a : C(P,I × Z) := r.comp (((travel (n+1)).comp d).prodMk
    ⟨fun p => p.2.1,continuous_snd.fst⟩)
  let b : C(P,Disk (n+1) × I) := (slide (n+1)).comp (d.prodMk (ContinuousMap.fst.comp a))
  let R : C(P,P) := ⟨fun p => ((b p).2,(a p).2,diskChart n (b p).1),
    b.continuous.snd.prodMk (a.continuous.snd.prodMk
      ((diskChart n).continuous.comp b.continuous.fst))⟩
  apply proper_of_wall ((hs.1.preimage continuous_fst).union
    ((boundary_closed n).preimage continuous_snd)) R
  · intro p
    change (b p).2 = 0 ∨ (a p).2 ∈ S ∨ diskChart n (b p).1 ∈ boundary n
    rw [diskChart_boundary]
    have h : (a p).1 = 0 ∨ (a p).2 ∈ S :=
      hr (travel (n+1) (d p),p.2.1)
    rcases h with h|h
    · have e : b p = cylinderRetract (n+1) (d p) := by
        change slide (n+1) (d p,(a p).1) = _
        rw [h,slide_end]
      rw [e]
      exact (cylinderRetract_mem _ _).imp_right Or.inr
    · exact Or.inr (Or.inl h)
  · intro p hp
    have ha : a p = (travel (n+1) (d p),p.2.1) := by
      apply hf
      rcases hp with ht|hz|hx
      · exact Or.inl (travel_zero _ _ (Or.inl ht))
      · exact Or.inr hz
      · left
        apply travel_zero
        right
        apply (diskChart_boundary n _).mp
        change diskChart n ((diskChart n).symm p.2.2) ∈ boundary n
        rw [Homeomorph.apply_symm_apply]
        exact hx
    have hb : b p = d p := by
      change slide (n+1) (d p,(a p).1) = _
      rw [ha]
      exact slide_fixed _ _
    change ((b p).2,(a p).2,diskChart n (b p).1) = p
    rw [ha,hb]
    exact Prod.ext rfl (Prod.ext rfl ((diskChart n).apply_symm_apply _))

theorem degeneracies_proper (W : SimplicialSpace.{0}) (hw : ProperRows W) :
    ProperPair (degeneracies W n) := by
  have h := hw.2.2 n (fun _ => True)
  simp only [true_and] at h
  rwa [show degeneracies W n =
    {x | ∃ i : Fin (n+1), x ∈ Set.range (W.map (SimplexCategory.σ i).op)} by
    ext x; exact Set.mem_iUnion]

theorem attaching_proper (W : SimplicialSpace.{0}) (hw : ProperRows W) :
    ProperPair (attaching W n) :=
  proper_times_simplex n (degeneracies_proper n W hw)

end Retractions

section ClosedUnion

variable {A B C P : TopCat.{0}} {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ P} {l : C ⟶ P}

private theorem descend_union (hk : IsClosedMap k) (hl : IsClosedMap l)
    (ik : Function.Injective k) (il : Function.Injective l)
    (cover : ∀ x : P, x ∈ Set.range k ∨ x ∈ Set.range l)
    (overlap : ∀ b c, k b = l c → ∃ a, i a = b ∧ j a = c)
    (s : PushoutCocone i j) :
    ∃ g : P ⟶ s.pt, k ≫ g = s.inl ∧ l ≫ g = s.inr := by
  have ex (x : P) : ∃ y : s.pt, (∀ b, k b = x → s.inl b = y) ∧
      (∀ c, l c = x → s.inr c = y) := by
    rcases cover x with ⟨b,rfl⟩|⟨c,rfl⟩
    · refine ⟨s.inl b, fun b' e => congrArg (fun z => s.inl z) (ik e),?_⟩
      intro c e
      obtain ⟨a,rfl,rfl⟩ := overlap b c e.symm
      exact (CategoryTheory.congr_fun s.condition a).symm
    · refine ⟨s.inr c,?_,fun c' e => congrArg (fun z => s.inr z) (il e)⟩
      intro b e
      obtain ⟨a,rfl,rfl⟩ := overlap b c e
      exact CategoryTheory.congr_fun s.condition a
  choose g hg using ex
  have cont : Continuous g := by
    apply continuous_iff_isClosed.mpr
    intro U hU
    have eq : g ⁻¹' U = k '' (s.inl ⁻¹' U) ∪ l '' (s.inr ⁻¹' U) := by
      ext x
      constructor
      · intro hx
        rcases cover x with ⟨b,rfl⟩|⟨c,rfl⟩
        · exact Or.inl ⟨b,show s.inl b ∈ U from ((hg _).1 b rfl).symm ▸ (show g (k b) ∈ U from hx),rfl⟩
        · exact Or.inr ⟨c,show s.inr c ∈ U from ((hg _).2 c rfl).symm ▸ (show g (l c) ∈ U from hx),rfl⟩
      · rintro (⟨b,hb,rfl⟩|⟨c,hc,rfl⟩)
        · change g (k b) ∈ U
          rw [← (hg _).1 b rfl]
          exact hb
        · change g (l c) ∈ U
          rw [← (hg _).2 c rfl]
          exact hc
    rw [eq]
    exact (hk _ (hU.preimage s.inl.hom.continuous)).union (hl _ (hU.preimage s.inr.hom.continuous))
  exact ⟨TopCat.ofHom ⟨g,cont⟩,TopCat.ext fun b => ((hg _).1 b rfl).symm,
    TopCat.ext fun c => ((hg _).2 c rfl).symm⟩

theorem closed_pushout (comm : i ≫ k = j ≫ l) (hk : IsClosedMap k) (hl : IsClosedMap l)
    (ik : Function.Injective k) (il : Function.Injective l)
    (cover : ∀ x : P, x ∈ Set.range k ∨ x ∈ Set.range l)
    (overlap : ∀ b c, k b = l c → ∃ a, i a = b ∧ j a = c) :
    IsPushout i j k l := by
  choose g hg using descend_union hk hl ik il cover overlap
  refine IsPushout.of_isColimit' ⟨comm⟩ ?_
  refine PushoutCocone.IsColimit.mk _ g (fun s => (hg s).1) (fun s => (hg s).2) ?_
  intro s u hu hv
  ext x : 1
  rcases cover x with ⟨b,rfl⟩|⟨c,rfl⟩
  · exact CategoryTheory.congr_fun (hu.trans (hg s).1.symm) b
  · exact CategoryTheory.congr_fun (hv.trans (hg s).2.symm) c

theorem closed_into {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T]
    {S : Set T} (g : Z → S) (h : IsClosedMap (fun x => (g x).val)) : IsClosedMap g := by
  intro a ha
  have e : g '' a = Subtype.val ⁻¹' ((fun x => (g x).val) '' a) := by
    ext x
    exact ⟨fun ⟨z,hz,hx⟩ => ⟨z,hz,congrArg Subtype.val hx⟩,
      fun ⟨z,hz,hx⟩ => ⟨z,hz,Subtype.ext hx⟩⟩
  rw [e]
  exact (h a ha).preimage continuous_subtype_val

end ClosedUnion

section Latching
variable (W : SimplicialSpace.{0})

def latch (n k : ℕ) : Set (Row W n) := match n with
  | 0 => ∅
  | n+1 => {x | ∃ i : Fin (n+1), i.val < k ∧ x ∈ Set.range (W.map (SimplexCategory.σ i).op)}

theorem latch_zero (n : ℕ) : latch W n 0 = ∅ := by
  cases n <;> simp [latch]

theorem latch_full (n : ℕ) : latch W (n+1) (n+1) = degeneracies W n := by
  ext x
  simp only [latch,degeneracies,Set.mem_ofPred_eq,Set.mem_iUnion,Fin.isLt,true_and]

theorem latch_proper (hw : ProperRows W) (n k : ℕ) : ProperPair (latch W n k) := by
  cases n with
  | zero =>
    refine ⟨isClosed_empty,fun _ g _ _ => ⟨g.comp ContinuousMap.snd,fun _ => rfl,?_⟩⟩
    exact fun t a => False.elim a.property
  | succ n => exact hw.2.2 n (fun i => i.val < k)

abbrev deg {n : ℕ} (i : Fin (n+1)) : Row W n ⟶ Row W (n+1) :=
  W.map (SimplexCategory.σ i).op

theorem latch_preimage {n : ℕ} (i : Fin (n+1)) (x : Row W n) :
    deg W i x ∈ latch W (n+1) i.val ↔ x ∈ latch W n i.val := by
  cases n with
  | zero =>
    have h : i.val = 0 := by omega
    rw [h,latch_zero,latch_zero]
    exact iff_of_false id id
  | succ n =>
    constructor
    · rintro ⟨j,hj,y,hy⟩
      let a : Fin (n+1) := ⟨j.val,by omega⟩
      have ha : a.castSucc < i := hj
      have ej : j = a.castSucc := rfl
      refine ⟨a,hj,W.map (SimplexCategory.δ i).op y,?_⟩
      have e : W.map (SimplexCategory.δ i.succ).op (deg W i x) = x := by
        unfold deg
        rw [← TopCat.comp_app,← Functor.map_comp,← op_comp,SimplexCategory.δ_comp_σ_succ,
          op_id,W.map_id]
        rfl
      rw [← e,← hy,ej,← TopCat.comp_app,← TopCat.comp_app,← Functor.map_comp,
        ← Functor.map_comp,← op_comp,← op_comp,SimplexCategory.δ_comp_σ_of_gt ha]
    · rintro ⟨a,ha,y,rfl⟩
      obtain ⟨b,rfl⟩ : ∃ b : Fin (n+1), i = b.succ := by
        exact ⟨⟨i.val-1,by omega⟩,Fin.ext (by simp;omega)⟩
      have hab : a ≤ b := Nat.le_of_lt_succ ha
      refine ⟨a.castSucc,ha,deg W b y,?_⟩
      unfold deg
      rw [← TopCat.comp_app,← TopCat.comp_app,← Functor.map_comp,
        ← Functor.map_comp,← op_comp,← op_comp,SimplexCategory.σ_comp_σ hab]

def subIn {Z : Type} [TopologicalSpace Z] (S : Set Z) : TopCat.of S ⟶ TopCat.of Z :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def degOld {n : ℕ} (i : Fin (n+1)) :
    TopCat.of (latch W n i.val) ⟶ TopCat.of (latch W (n+1) i.val) :=
  TopCat.ofHom ⟨fun x => ⟨deg W i x.val,(latch_preimage W i _).mpr x.property⟩,
    ((deg W i).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

def degNew {n : ℕ} (i : Fin (n+1)) :
    Row W n ⟶ TopCat.of (latch W (n+1) (i.val+1)) :=
  TopCat.ofHom ⟨fun x => ⟨deg W i x,i,Nat.lt_succ_self _,x,rfl⟩,
    (deg W i).hom.continuous.subtype_mk _⟩

def grow {n : ℕ} (i : Fin (n+1)) :
    TopCat.of (latch W (n+1) i.val) ⟶ TopCat.of (latch W (n+1) (i.val+1)) :=
  TopCat.ofHom ⟨fun x => ⟨x.val, x.property.imp fun _ h => ⟨Nat.lt_succ_of_lt h.1,h.2⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem latch_pushout (hw : ProperRows W) {n : ℕ} (i : Fin (n+1)) :
    IsPushout (subIn (latch W n i.val)) (degOld W i) (degNew W i) (grow W i) := by
  refine closed_pushout rfl ?_ ?_ ?_ ?_ ?_ ?_
  · exact closed_into (degNew W i) (degeneracy_closed W hw i).isClosedMap
  · exact closed_into (grow W i) (latch_proper W hw _ _).1.isClosedMap_subtype_val
  · exact fun x y h => (degeneracy_closed W hw i).injective (congrArg Subtype.val h)
  · intro x y h
    have e := congrArg Subtype.val h
    exact Subtype.ext e
  · rintro ⟨x,j,hj,y,rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · exact Or.inr ⟨⟨_,j,h,y,rfl⟩,rfl⟩
    · obtain rfl := Fin.ext h
      exact Or.inl ⟨y,rfl⟩
  · intro x y h
    have e : deg W i x = y.val := congrArg Subtype.val h
    exact ⟨⟨x,(latch_preimage W i x).mp (e.symm ▸ y.property)⟩,rfl,Subtype.ext e⟩


theorem deg_naturality {n : ℕ} (i : Fin (n+1)) (x : Row X n) :
    f.app (op ⦋n+1⦌) (deg X i x) = deg Y i (f.app (op ⦋n⦌) x) :=
  CategoryTheory.congr_fun (f.naturality (SimplexCategory.σ i).op) x

theorem latch_maps (n k : ℕ) :
    Set.MapsTo (f.app (op ⦋n⦌)) (latch X n k) (latch Y n k) := by
  cases n with
  | zero => exact fun _ h => False.elim h
  | succ n =>
    rintro _ ⟨i,hi,x,rfl⟩
    exact ⟨i,hi,f.app _ x,(deg_naturality f i x).symm⟩

def latchMap (n k : ℕ) : TopCat.of (latch X n k) ⟶ TopCat.of (latch Y n k) :=
  TopCat.ofHom ⟨fun x => ⟨f.app _ x.val,latch_maps f n k x.property⟩,
    ((f.app (op ⦋n⦌)).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem latch_weak (glue : PushoutGluing) (hx : ProperRows X) (hy : ProperRows Y)
    (hw : ∀ n, weakEquivalence (f.app n).hom) (n k : ℕ) (hk : k ≤ n) :
    weakEquivalence (latchMap f n k).hom := by
  induction k generalizing n with
  | zero =>
    apply weak_of_homeo
    have hem (W : SimplicialSpace.{0}) : IsEmpty (latch W n 0) := by
      rw [latch_zero]
      infer_instance
    let := hem X
    let := hem Y
    refine ⟨(latchMap f n 0).hom.continuous,fun s _ => ?_,
      fun x => isEmptyElim x,fun y => isEmptyElim y⟩
    exact isOpen_discrete _
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      let i : Fin (n+1) := ⟨k,hk⟩
      refine glue (latch_pushout X hx i) (latch_pushout Y hy i)
        (proper_hep (latch_proper X hx n k)) (proper_hep (latch_proper Y hy n k))
        (latchMap f n k) (f.app (op ⦋n⦌)) (latchMap f (n+1) k) (latchMap f (n+1) (k+1))
        rfl ?_ ?_ rfl (ih n (by omega)) (hw _) (ih _ (by omega))
      · ext x : 1
        exact Subtype.ext (deg_naturality f i x.val)
      · ext x : 1
        exact Subtype.ext (deg_naturality f i x)

end Latching
section AttachingComparison

def timesId {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (g : C(A,B)) (T : Type) [TopologicalSpace T] :
    TopCat.of (A × T) ⟶ TopCat.of (B × T) :=
  TopCat.ofHom (g.prodMap (ContinuousMap.id T))

theorem hep_times {A : Type} [TopologicalSpace A] {S : Set A} (hs : ProperPair S)
    (T : Type) [TopologicalSpace T] [LocallyCompactSpace T] :
    HasHomotopyExtension (timesId (subIn S).hom T) := by
  intro Z g b h
  let H : C((I × S) × T,Z) :=
    h.toContinuousMap.comp (Homeomorph.prodAssoc I S T)
  have e : ∀ a : S, H.curry (0,a) = g.curry a.val := by
    intro a
    ext t
    exact h.map_zero_left (a,t)
  obtain ⟨K,h0,hk⟩ := hs.2 (TopCat.of C(T,Z)) g.curry H.curry e
  let F : C(I × (A × T),Z) := K.uncurry.comp (Homeomorph.prodAssoc I A T).symm
  refine ⟨⟨fun x => F (1,x),F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨F,fun p => ?_,fun _ => rfl⟩,fun s p => ?_⟩
  · exact DFunLike.congr_fun (h0 p.1) p.2
  · exact DFunLike.congr_fun (hk s p.1) p.2

variable (W : SimplicialSpace.{0}) (n : ℕ)

abbrev L (W : SimplicialSpace.{0}) (n : ℕ) := latch W (n+1) (n+1)

def cornerFace : TopCat.of (L W n × boundary n) ⟶ TopCat.of (L W n × Delta (n+1)) :=
  TopCat.ofHom ((ContinuousMap.id _).prodMap (subIn (boundary n)).hom)

def facePart : TopCat.of (Row W (n+1) × boundary n) ⟶ TopCat.of (attaching W n) :=
  TopCat.ofHom ⟨fun p => ⟨(p.1,p.2.val),Or.inr p.2.property⟩,
    (continuous_fst.prodMk continuous_snd.subtype_val).subtype_mk _⟩

def degPart : TopCat.of (L W n × Delta (n+1)) ⟶ TopCat.of (attaching W n) :=
  TopCat.ofHom ⟨fun p => ⟨(p.1.val,p.2),Or.inl (by
    rw [← latch_full]
    exact p.1.property)⟩,
    (continuous_fst.subtype_val.prodMk continuous_snd).subtype_mk _⟩

theorem attaching_pushout (hw : ProperRows W) :
    IsPushout (timesId (subIn (L W n)).hom (boundary n)) (cornerFace W n)
      (facePart W n) (degPart W n) := by
  have hF := (Topology.IsClosedEmbedding.id (X := Row W (n+1))).prodMap
    (boundary_closed n).isClosedEmbedding_subtypeVal
  have hD := (latch_proper W hw (n+1) (n+1)).1.isClosedEmbedding_subtypeVal.prodMap
    (Topology.IsClosedEmbedding.id (X := Delta (n+1)))
  refine closed_pushout rfl (closed_into (facePart W n) hF.isClosedMap)
    (closed_into (degPart W n) hD.isClosedMap) ?_ ?_ ?_ ?_
  · intro x y e
    have he := congrArg Subtype.val e
    exact hF.injective he
  · intro x y e
    have he := congrArg Subtype.val e
    exact hD.injective he
  · rintro ⟨⟨x,t⟩,hx|ht⟩
    · have h : x ∈ L W n := by unfold L; rw [latch_full]; exact hx
      exact Or.inr ⟨(⟨x,h⟩,t),rfl⟩
    · exact Or.inl ⟨(x,⟨t,ht⟩),rfl⟩
  · rintro ⟨x,t⟩ ⟨y,s⟩ e
    have h : (x,t.val) = (y.val,s) := congrArg Subtype.val e
    have h1 := congrArg Prod.fst h.symm
    have h2 := congrArg Prod.snd h
    exact ⟨(y,t),Prod.ext h1 rfl,Prod.ext rfl h2⟩

theorem attaching_hep (hw : ProperRows W) :
    HasHomotopyExtension (timesId (subIn (L W n)).hom (boundary n)) := by
  let := simplex_t2 ⦋n+1⦌
  let := simplex_compact ⦋n+1⦌
  let : CompactSpace (boundary n) := isCompact_iff_compactSpace.mp (boundary_closed n).isCompact
  exact hep_times (latch_proper W hw _ _) _

theorem attaching_weak (glue : PushoutGluing) (hx : ProperRows X) (hy : ProperRows Y)
    (hw : ∀ m, weakEquivalence (f.app m).hom) : weakEquivalence (attachingMap f n).hom := by
  let a := latchMap f (n+1) (n+1)
  have ha := latch_weak f glue hx hy hw (n+1) (n+1) le_rfl
  exact glue (attaching_pushout X n hx) (attaching_pushout Y n hy)
    (attaching_hep X n hx) (attaching_hep Y n hy)
    (timesId a.hom (boundary n)) (timesId (f.app (op ⦋n+1⦌)).hom (boundary n))
    (timesId a.hom (Delta (n+1))) (attachingMap f n)
    rfl rfl rfl rfl (weak_prod_id _ ha _) (weak_prod_id _ (hw _) _) (weak_prod_id _ ha _)

end AttachingComparison

theorem of_pushout_gluing (glue : PushoutGluing) : expected :=
  of_gluing glue (fun W hw n => attaching_proper n W hw)
    (fun g hx hy hw n => attaching_weak g n glue hx hy hw)

namespace Locality
open P202Specs.Topology (UnitCube CubeBoundary)
open KTheoryFoundations.Homotopy
open private GridBox GridSegment boxRegion boxRegion_covers boxRegion_isClosed
  boxChart boxChart_boundary boxDimension boxBoundary boxBoundary_face boxRegion_outer
  box_subset_of_overlaps_interior boxBoundary_isClosed exists_fine_grid
  GridSegment.edge GridSegment.lo_mem_region GridSegment.region from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuasifibrationExcision
open KTheoryFoundations.HomologicalBarFiber
open private MappingPaths mappingPathsTarget mappingPathsTarget_cubeLift from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (g : C(A,B))

def restrict (U : Set B) : C(↥(g ⁻¹' U),U) :=
  ⟨fun x => ⟨g x.val,x.property⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩

abbrev Datum (A B : Type) [TopologicalSpace B] := A × C(I,B)

def Fits (U : Set B) (y : B) (p : Datum A B) : Prop :=
  p.2 0 = g p.1 ∧ p.2 1 = y ∧ ∀ t, p.2 t ∈ U

theorem extend_cube (U : Set B) (hw : weakEquivalence (restrict g U)) (n : ℕ)
    (v : C(UnitCube n,B)) (hv : ∀ x, v x ∈ U)
    (a : C(↥(CubeBoundary n),Datum A B))
    (ha : ∀ x, Fits g U (v x.val) (a x)) :
    ∃ b : C(UnitCube n,Datum A B), (∀ x : CubeBoundary n, b x = a x) ∧
      ∀ x, Fits g U (v x) (b x) := by
  let f := TopCat.ofHom (restrict g U)
  let l : C(↥(CubeBoundary n),↥(g ⁻¹' U)) :=
    ⟨fun x => ⟨(a x).1,show g (a x).1 ∈ U by rw [← (ha x).1]; exact (ha x).2.2 0⟩,
      a.continuous.fst.subtype_mk _⟩
  let p : C(↥(CubeBoundary n),C(I,U)) :=
    (⟨fun q => ⟨(a q.1).2 q.2,(ha q.1).2.2 q.2⟩,
      (ContinuousMap.snd.comp a).uncurry.continuous.subtype_mk _⟩ :
      C(↥(CubeBoundary n) × I,U)).curry
  let s : C(↥(CubeBoundary n),MappingPaths f) :=
    ⟨fun x => ⟨(l x,p x),Subtype.ext (ha x).1⟩,
      (l.continuous.prodMk p.continuous).subtype_mk _⟩
  let t : C(UnitCube n,U) := ⟨fun x => ⟨v x,hv x⟩,v.continuous.subtype_mk _⟩
  obtain ⟨z,hz,ht⟩ := mappingPathsTarget_cubeLift f ((whiteheadCompatibility _).mpr hw)
    n s t (fun x => Subtype.ext (ha x).2.1)
  let forgetPaths : C(MappingPaths f,Datum A B) :=
    ⟨fun w => (w.val.1.val,(subIn U).hom.comp w.val.2),
      continuous_subtype_val.fst.subtype_val.prodMk
        ((ContinuousMap.continuous_postcomp (subIn U).hom).comp continuous_subtype_val.snd)⟩
  refine ⟨forgetPaths.comp z,fun x => ?_,fun x => ?_⟩
  · rw [ContinuousMap.comp_apply,hz]
    rfl
  · have h0 := congrArg Subtype.val (z x).property
    have h1 := congrArg Subtype.val (ht x)
    exact ⟨h0,h1,fun u => ((z x).val.2 u).property⟩

variable {n m : ℕ}
private theorem fine (v : C(UnitCube n,B)) {U V : Set B}
    (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = Set.univ) :
    ∃ m, ∀ b : GridBox m (Fin n), Set.MapsTo v (boxRegion b) U ∨
      Set.MapsTo v (boxRegion b) V := by
  obtain ⟨m,h⟩ := exists_fine_grid (v.comp (ContinuousMap.fst : C(UnitCube n × I,UnitCube n)))
    hu hv hc
  have ht := GridSegment.lo_mem_region (GridSegment.edge m 0)
  exact ⟨m,fun b => (h b 0).imp (fun e x hx => e (x := (x,_)) ⟨hx,ht⟩) (fun e x hx => e (x := (x,_)) ⟨hx,ht⟩)⟩

private theorem grid_extension {T : Type} [TopologicalSpace T]
    (P : UnitCube n → T → Prop) (a : C(↥(CubeBoundary n),T))
    (ha : ∀ x, P x.val (a x))
    (step : ∀ (b : GridBox m (Fin n))
      (l : C(↥(CubeBoundary (boxDimension b)),T)),
      (∀ x, P (boxChart b x.val).val (l x)) →
      ∃ w : C(UnitCube (boxDimension b),T),
        (∀ x : CubeBoundary (boxDimension b), w x = l x) ∧
        ∀ x, P (boxChart b x).val (w x)) :
    ∃ w : C(UnitCube n,T), (∀ x : CubeBoundary n, w x = a x) ∧ ∀ x, P x (w x) := by
  classical
  let score : Set (UnitCube n) → Set (GridBox m (Fin n)) := fun S => {b | boxRegion b ⊆ S}
  let good : Set (Set (UnitCube n)) := {S | IsClosed S ∧ CubeBoundary n ⊆ S ∧
    (∀ x ∈ S, x ∈ CubeBoundary n ∨ ∃ b ∈ score S, x ∈ boxRegion b) ∧
    ∃ w : C(S,T), (∀ (x : CubeBoundary n) (h : x.val ∈ S), w ⟨x,h⟩ = a x) ∧
      ∀ x, P x.val (w x)}
  have init : CubeBoundary n ∈ good :=
    ⟨boxBoundary_isClosed _,Set.Subset.rfl,fun _ h => Or.inl h,a,fun _ _ => rfl,ha⟩
  obtain ⟨S,⟨hc,hb,hs,w,hw,hp⟩,hmax⟩ :=
    Set.Finite.exists_maximalFor' score good (Set.toFinite _) ⟨_,init⟩
  suffices full : ∀ x, x ∈ S from
    ⟨⟨fun x => w ⟨x,full x⟩,w.continuous.comp (continuous_id.subtype_mk full)⟩,
      fun x => hw x _,fun x => hp ⟨x,full x⟩⟩
  by_contra! hn
  obtain ⟨z,hz⟩ := hn
  obtain ⟨c,hc'⟩ := boxRegion_covers (m := m) z
  have miss : (score S)ᶜ.Nonempty := ⟨c,fun h => hz (h hc')⟩
  obtain ⟨b,hb',hmin⟩ := Set.Finite.exists_minimalFor boxDimension _ (Set.toFinite _) miss
  have inside {x} (hx : x ∈ boxRegion b) (h : x ∈ boxBoundary b) : x ∈ S := by
    obtain ⟨d,hd,_,hlt⟩ := boxBoundary_face hx h
    have hd' : d ∈ score S := by
      by_contra hd'
      exact (not_le.mpr hlt) (hmin hd' hlt.le)
    exact hd' hd
  have outside {x} (hx : x ∈ boxRegion b) (h : x ∈ S) : x ∈ boxBoundary b := by
    rcases hs x h with h|⟨d,hd,hxd⟩
    · exact (boxRegion_outer hx h).resolve_right (fun e => hb' (e.trans hb))
    · by_contra hh
      exact hb' ((box_subset_of_overlaps_interior hx hxd hh).trans hd)
  let e := boxChart b
  let l : C(↥(CubeBoundary (boxDimension b)),T) :=
    w.comp ⟨fun x => ⟨(e x.val).val, inside (e x.val).property
      ((boxChart_boundary b x.val).mpr x.property)⟩,
      (e.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _⟩
  obtain ⟨u,hu,pu⟩ := step b l (fun x => hp ⟨(e x.val).val,inside (e x.val).property ((boxChart_boundary b x.val).mpr x.property)⟩)
  obtain ⟨v,hv,hv'⟩ := P202.Topology.exists_closed_pasting S (boxRegion b) hc
    (boxRegion_isClosed b) w (u.comp (e.symm : C(↥(boxRegion b),_))) (by
      intro x h hx
      have he : e.symm ⟨x,hx⟩ ∈ CubeBoundary (boxDimension b) := by
        apply (boxChart_boundary b _).mp
        change (e (e.symm ⟨x,hx⟩)).val ∈ boxBoundary b
        rw [Homeomorph.apply_symm_apply]
        exact outside hx h
      change w ⟨x,h⟩ = u (e.symm ⟨x,hx⟩)
      rw [hu ⟨_,he⟩]
      have eq := congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩).symm
      exact congrArg w (Subtype.ext eq))
  have growS : score S ⊆ score (S ∪ boxRegion b) := fun _ h => Set.Subset.trans h Set.subset_union_left
  apply hb'
  refine hmax ?_ growS (show b ∈ score (S ∪ boxRegion b) from Set.subset_union_right)
  refine ⟨hc.union (boxRegion_isClosed b),hb.trans Set.subset_union_left,?_,v,?_,?_⟩
  · rintro x (h|h)
    · exact (hs x h).imp_right fun ⟨d,hd,hx⟩ => ⟨d,growS hd,hx⟩
    · exact Or.inr ⟨b,Set.subset_union_right,h⟩
  · exact fun x _ => (hv _ (hb x.property)).trans (hw x _)
  · rintro ⟨x,h|h⟩
    · rw [hv _ h]
      exact hp ⟨x,h⟩
    · rw [hv' _ h,ContinuousMap.comp_apply]
      have he := pu (e.symm ⟨x,h⟩)
      change P (e (e.symm ⟨x,h⟩)).val _ at he
      rw [Homeomorph.apply_symm_apply] at he
      exact he

private theorem patch_weak (U V : Set B) (hu : weakEquivalence (restrict g U))
    (hv : weakEquivalence (restrict g V)) (hi : weakEquivalence (restrict g (U ∩ V)))
    {p q : Prop} (h : p ∨ q) :
    weakEquivalence (restrict g {y | (p → y ∈ U) ∧ (q → y ∈ V)}) := by
  by_cases a : p
  · by_cases b : q
    · rwa [show {y | (p → y ∈ U) ∧ (q → y ∈ V)} = U ∩ V by ext; simp [a,b]]
    · rwa [show {y | (p → y ∈ U) ∧ (q → y ∈ V)} = U by ext; simp [a,b]]
  · have b := h.resolve_left a
    rwa [show {y | (p → y ∈ U) ∧ (q → y ∈ V)} = V by ext; simp [a,b]]

theorem weak_cover (U V : Set B) (ou : IsOpen U) (ov : IsOpen V)
    (hc : U ∪ V = Set.univ) (hu : weakEquivalence (restrict g U))
    (hv : weakEquivalence (restrict g V)) (hi : weakEquivalence (restrict g (U ∩ V))) :
    weakEquivalence g := by
  apply (weak_lift_iff g).mpr
  intro n a v ha
  obtain ⟨m,hm⟩ := fine v ou ov hc
  let patch := fun b : GridBox m (Fin n) =>
    {y | (Set.MapsTo v (boxRegion b) U → y ∈ U) ∧ (Set.MapsTo v (boxRegion b) V → y ∈ V)}
  let P := fun (x : UnitCube n) (d : Datum A B) =>
    d.2 0 = g d.1 ∧ d.2 1 = v x ∧
    ∀ b : GridBox m (Fin n), x ∈ boxRegion b → ∀ t, d.2 t ∈ patch b
  let init : C(↥(CubeBoundary n),Datum A B) :=
    ⟨fun x => (a x,ContinuousMap.const I (v x.val)),
      a.continuous.prodMk (ContinuousMap.continuous_const'.comp
        (v.continuous.comp continuous_subtype_val))⟩
  have hinit (x : CubeBoundary n) : P x.val (init x) :=
    ⟨(ha x).symm,rfl,fun _ hx _ => ⟨fun h => h hx,fun h => h hx⟩⟩
  have ext (b : GridBox m (Fin n)) (l : C(↥(CubeBoundary (boxDimension b)),Datum A B))
      (hl : ∀ x, P (boxChart b x.val).val (l x)) :
      ∃ w : C(UnitCube (boxDimension b),Datum A B),
        (∀ x : CubeBoundary (boxDimension b), w x = l x) ∧
        ∀ x, P (boxChart b x).val (w x) := by
    let e := boxChart b
    let u : C(UnitCube (boxDimension b),B) :=
      ⟨fun x => v (e x).val,v.continuous.comp e.continuous.subtype_val⟩
    have h (x) : u x ∈ patch b := ⟨fun s => s (e x).property,fun s => s (e x).property⟩
    obtain ⟨w,hw,hw'⟩ := extend_cube g (patch b) (patch_weak g U V hu hv hi (hm b))
      _ u h l (fun x => ⟨(hl x).1,(hl x).2.1,(hl x).2.2 b (e x.val).property⟩)
    refine ⟨w,hw,fun x => ⟨(hw' x).1,(hw' x).2.1,?_⟩⟩
    intro c hx t
    by_cases he : (e x).val ∈ boxBoundary b
    · have hbd := (boxChart_boundary b x).mp he
      rw [hw ⟨x,hbd⟩]
      exact (hl ⟨x,hbd⟩).2.2 c hx t
    · have sub := box_subset_of_overlaps_interior (e x).property hx he
      exact ⟨fun s => ((hw' x).2.2 t).1 (s.mono_left sub),
        fun s => ((hw' x).2.2 t).2 (s.mono_left sub)⟩
  obtain ⟨w,hw,hw'⟩ := grid_extension P init hinit ext
  refine ⟨ContinuousMap.fst.comp w,fun x => congrArg Prod.fst (hw x),⟨{
    toFun := fun p => (w p.2).2 (unitInterval.symm p.1)
    continuous_toFun := continuous_eval.comp
      ((w.continuous.comp continuous_snd).snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro x
    rw [unitInterval.symm_zero]
    exact (hw' x).2.1
  · intro x
    rw [unitInterval.symm_one]
    exact (hw' x).1
  · intro t x hx
    change (w x).2 (unitInterval.symm t) = v x
    rw [hw ⟨x,hx⟩]
    rfl
end Locality

namespace Cylinder
open KTheoryFoundations.Topology.DoubleMappingCylinder
open private DoubleMappingCylinder.Relation DoubleMappingCylinder.Space
  DoubleMappingCylinder.left DoubleMappingCylinder.right DoubleMappingCylinder.middle
  DoubleMappingCylinder.middle_zero DoubleMappingCylinder.middle_one DoubleMappingCylinder.desc
  DoubleMappingCylinder.family DoubleMappingCylinder.collapse DoubleMappingCylinder.collapse_inverse
  DoubleMappingCylinder.collapse_natural DoubleMappingCylinder.map from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RealizationPushoutComparison

variable {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
  (f : C(A,D)) (i : C(A,B))

private def height : C(DoubleMappingCylinder.Space f i,I) :=
  DoubleMappingCylinder.desc f i (ContinuousMap.const _ 0) (ContinuousMap.const _ 1) ContinuousMap.fst
    (fun _ => rfl) (fun _ => rfl)

private abbrev Patch (S : Set I) := ↥(height f i ⁻¹' S)
private def west {S : Set I} (h : 0 ∈ S) : C(D,Patch f i S) :=
  ⟨fun x => ⟨DoubleMappingCylinder.left f i x,h⟩,
    (DoubleMappingCylinder.left f i).continuous.subtype_mk _⟩
private def east {S : Set I} (h : 1 ∈ S) : C(B,Patch f i S) :=
  ⟨fun x => ⟨DoubleMappingCylinder.right f i x,h⟩,
    (DoubleMappingCylinder.right f i).continuous.subtype_mk _⟩
private def strip (S : Set I) : C(S × A,Patch f i S) :=
  ⟨fun p => ⟨DoubleMappingCylinder.middle f i (p.1.val,p.2),p.1.property⟩,
    ((DoubleMappingCylinder.middle f i).continuous.comp
      (continuous_fst.subtype_val.prodMk continuous_snd)).subtype_mk _⟩

private theorem patch_cases {S : Set I} (p : Patch f i S) :
    (∃ (h : 0 ∈ S), ∃ d, p = west f i h d) ∨ (∃ (h : 1 ∈ S), ∃ b, p = east f i h b) ∨
      ∃ t : S × A, p = strip f i S t := by
  obtain ⟨z,hz⟩ := p
  induction z using Quot.ind with
  | _ x =>
    rcases x with d|b|⟨t,a⟩
    · exact Or.inl ⟨hz,d,rfl⟩
    · exact Or.inr (Or.inl ⟨hz,b,rfl⟩)
    · exact Or.inr (Or.inr ⟨(⟨t,hz⟩,a),rfl⟩)

private def partialValue {Z : Type} (p : Prop) (v : p → Z) : Option Z := by
  classical
  exact if h : p then some (v h) else none

private theorem partial_some {Z : Type} {p : Prop} (v : p → Z) (h : p) :
    partialValue p v = some (v h) := by simp [partialValue,h]

private theorem partial_open {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T]
    {U : Set Z} (hu : IsOpen U) {S : Set T} (hs : IsOpen S)
    (v : C(S,Z)) : IsOpen {x | partialValue (x ∈ S) (fun h => v ⟨x,h⟩) ∈ some '' U} := by
  have eq : {x | partialValue (x ∈ S) (fun h => v ⟨x,h⟩) ∈ some '' U} =
      Subtype.val '' (v ⁻¹' U) := by
    ext x
    by_cases h : x ∈ S
    · simp only [Set.mem_ofPred_eq,partial_some _ h]
      exact ⟨fun ⟨z,hz,e⟩ => ⟨⟨x,h⟩,show v ⟨x,h⟩ ∈ U from Option.some.inj e ▸ hz,rfl⟩,
        fun ⟨⟨_,hx⟩,hz,rfl⟩ => ⟨_,hz,rfl⟩⟩
    · simp [partialValue,h]
  rw [eq]
  exact hs.isOpenMap_subtype_val _ (hu.preimage v.continuous)

private theorem partial_side {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T]
    {U : Set Z} (hu : IsOpen U) {p : Prop} (v : p → C(T,Z)) :
    IsOpen {x | partialValue p (fun h => v h x) ∈ some '' U} := by
  by_cases h : p
  · simp only [partial_some _ h, Set.mem_image, Option.some.injEq,exists_eq_right]
    exact hu.preimage (v h).continuous
  · simp [partialValue,h]

private theorem patch_desc {S : Set I} (hs : IsOpen S) {Z : Type} [TopologicalSpace Z]
    (l : 0 ∈ S → C(D,Z)) (r : 1 ∈ S → C(B,Z)) (m : C(S × A,Z))
    (hl : ∀ h a, m (⟨0,h⟩,a) = l h (f a))
    (hr : ∀ h a, m (⟨1,h⟩,a) = r h (i a)) :
    ∃ g : C(Patch f i S,Z), (∀ h d, g (west f i h d) = l h d) ∧
      (∀ h b, g (east f i h b) = r h b) ∧ ∀ x, g (strip f i S x) = m x := by
  let L := fun d => partialValue (0 ∈ S) (fun h => l h d)
  let R := fun b => partialValue (1 ∈ S) (fun h => r h b)
  let M := fun x : I × A => partialValue (x.1 ∈ S) (fun h => m (⟨x.1,h⟩,x.2))
  let G : DoubleMappingCylinder.Space f i → Option Z :=
    Quot.lift (Sum.elim L (Sum.elim R M)) (by
      intro x y h
      cases h with
      | left a =>
        change M (0,a) = L (f a)
        exact congrArg (partialValue _) (funext fun h => hl h a)
      | right a =>
        change M (1,a) = R (i a)
        exact congrArg (partialValue _) (funext fun h => hr h a))
  have ex (p : Patch f i S) : ∃ z, G p.val = some z := by
    rcases patch_cases f i p with ⟨h,d,rfl⟩|⟨h,b,rfl⟩|⟨⟨t,a⟩,rfl⟩
    · exact ⟨_,partial_some (fun h => l h d) h⟩
    · exact ⟨_,partial_some (fun h => r h b) h⟩
    · exact ⟨_,partial_some (fun h => m (⟨t.val,h⟩,a)) t.property⟩
  choose g hg using ex
  have cont : Continuous g := by
    rw [continuous_def]
    intro U hu
    have ho : IsOpen (G ⁻¹' (some '' U)) := by
      apply (isQuotientMap_quot_mk (r := DoubleMappingCylinder.Relation f i)).isOpen_preimage.mp
      apply isOpen_sum_iff.mpr
      refine ⟨partial_side hu l,isOpen_sum_iff.mpr ⟨partial_side hu r,?_⟩⟩
      let v : C(↥((Prod.fst : I × A → I) ⁻¹' S),Z) :=
        ⟨fun x => m (⟨x.val.1,x.property⟩,x.val.2),
          m.continuous.comp ((continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd)⟩
      exact partial_open hu (hs.preimage continuous_fst) v
    have e : g ⁻¹' U = Subtype.val ⁻¹' (G ⁻¹' (some '' U)) := by
      ext x
      simp only [Set.mem_preimage,hg,Set.mem_image,Option.some.injEq,exists_eq_right]
    rw [e]
    exact ho.preimage continuous_subtype_val
  refine ⟨⟨g,cont⟩,fun h d => ?_,fun h b => ?_,fun x => ?_⟩
  · exact Option.some.inj ((hg (west f i h d)).symm.trans (partial_some (fun h => l h d) h))
  · exact Option.some.inj ((hg (east f i h b)).symm.trans (partial_some (fun h => r h b) h))
  · exact Option.some.inj ((hg (strip f i S x)).symm.trans
      (partial_some (fun h => m (⟨x.1.val,h⟩,x.2)) x.1.property))


private theorem strip_zero {S : Set I} (h : 0 ∈ S) (a : A) :
    strip f i S (⟨0,h⟩,a) = west f i h (f a) :=
  Subtype.ext (DoubleMappingCylinder.middle_zero f i a)

private theorem strip_one {S : Set I} (h : 1 ∈ S) (a : A) :
    strip f i S (⟨1,h⟩,a) = east f i h (i a) :=
  Subtype.ext (DoubleMappingCylinder.middle_one f i a)

open Set.Icc in
private theorem comb_mem {S : Set I} (hs : Set.OrdConnected S) (a b : S) (t : I) :
    convexComb a.val b.val t ∈ S := by
  rcases le_total a.val b.val with h|h
  · exact hs.out a.property b.property ⟨le_convexComb h _,convexComb_le h _⟩
  · rw [← convexComb_symm b.val a.val]
    exact hs.out b.property a.property ⟨le_convexComb h _,convexComb_le h _⟩

open Set.Icc in
private theorem sweep {S : Set I} (hs : IsOpen S) (hc : Set.OrdConnected S)
    (c : S) (c0 : 0 ∈ S → c.val = 0) (c1 : 1 ∈ S → c.val = 1)
    (q : C(Patch f i S,Patch f i S))
    (hl : ∀ h d, q (west f i h d) = west f i h d)
    (hr : ∀ h b, q (east f i h b) = east f i h b)
    (hm : ∀ x : S × A, q (strip f i S x) = strip f i S (c,x.2)) :
    q.Homotopic (ContinuousMap.id _) := by
  let l := fun h : 0 ∈ S => (⟨fun d => ContinuousMap.const I (west f i h d),
    ContinuousMap.continuous_const'.comp (west f i h).continuous⟩ : C(D,C(I,Patch f i S)))
  let r := fun h : 1 ∈ S => (⟨fun b => ContinuousMap.const I (east f i h b),
    ContinuousMap.continuous_const'.comp (east f i h).continuous⟩ : C(B,C(I,Patch f i S)))
  let m : C(S × A,C(I,Patch f i S)) :=
    (⟨fun p => strip f i S (⟨convexComb c.val p.1.1.val p.2,comb_mem hc c p.1.1 p.2⟩,p.1.2),
      (strip f i S).continuous.comp
        (((continuous_convexComb_prod.comp (continuous_const.prodMk
          (continuous_fst.fst.subtype_val.prodMk continuous_snd))).subtype_mk _).prodMk
            continuous_fst.snd)⟩ : C((S × A) × I,Patch f i S)).curry
  have h0 (h : 0 ∈ S) (a : A) : m (⟨0,h⟩,a) = l h (f a) := by
    ext t : 1
    refine Eq.trans (congrArg (fun u => strip f i S (u,a)) (show
      (⟨convexComb c.val 0 t,comb_mem hc c ⟨0,h⟩ t⟩ : S) = ⟨0,h⟩ from ?_)) (strip_zero f i h a)
    exact Subtype.ext (by change convexComb c.val 0 t = 0; rw [c0 h,convexComb_eq])
  have h1 (h : 1 ∈ S) (a : A) : m (⟨1,h⟩,a) = r h (i a) := by
    ext t : 1
    refine Eq.trans (congrArg (fun u => strip f i S (u,a)) (show
      (⟨convexComb c.val 1 t,comb_mem hc c ⟨1,h⟩ t⟩ : S) = ⟨1,h⟩ from ?_)) (strip_one f i h a)
    exact Subtype.ext (by change convexComb c.val 1 t = 1; rw [c1 h,convexComb_eq])
  obtain ⟨H,hL,hR,hM⟩ := patch_desc f i hs l r m h0 h1
  refine ⟨⟨⟨fun p => H p.2 p.1,continuous_eval.comp
    ((H.continuous.comp continuous_snd).prodMk continuous_fst)⟩,?_,?_⟩⟩
  · intro p
    change H p 0 = q p
    rcases patch_cases f i p with ⟨h,d,rfl⟩|⟨h,b,rfl⟩|⟨x,rfl⟩
    · rw [hL,hl]; rfl
    · rw [hR,hr]; rfl
    · rw [hM,hm]
      exact congrArg (fun u => strip f i S (u,x.2)) (show
        (⟨convexComb c.val x.1.val 0,comb_mem hc c x.1 0⟩ : S) = c from
          Subtype.ext (convexComb_zero _ _))
  · intro p
    change H p 1 = p
    rcases patch_cases f i p with ⟨h,d,rfl⟩|⟨h,b,rfl⟩|⟨x,rfl⟩
    · rw [hL]; rfl
    · rw [hR]; rfl
    · rw [hM]
      exact congrArg (fun u => strip f i S (u,x.2)) (show
        (⟨convexComb c.val x.1.val 1,comb_mem hc c x.1 1⟩ : S) = x.1 from
          Subtype.ext (convexComb_one _ _))


private abbrev U := Set.Iio (1 : I)
private abbrev V := Set.Ioi (0 : I)
private theorem hu : (0 : I) ∈ U := (show (0 : I) < 1 from zero_lt_one)
private theorem hv : (1 : I) ∈ V := (show (0 : I) < 1 from zero_lt_one)
private theorem nu : (1 : I) ∉ U := lt_irrefl (1 : I)
private theorem nv : (0 : I) ∉ V := lt_irrefl (0 : I)

private theorem weak_west : weakEquivalence (west f i hu) := by
  let l : 0 ∈ U → C(D,D) := fun _ => .id _
  let r : 1 ∈ U → C(B,D) := fun h => (nu h).elim
  obtain ⟨g,hl,_,hm⟩ := patch_desc f i (S := U) isOpen_Iio l r (f.comp ContinuousMap.snd)
    (fun _ _ => rfl) (fun h => (nu h).elim)
  apply ofHomotopyInverse
  refine ⟨g,?_,sweep f i isOpen_Iio inferInstance ⟨0,hu⟩ (fun _ => rfl)
    (fun h => (nu h).elim) _ ?_ (fun h => (nu h).elim) ?_⟩
  · rw [show g.comp (west f i hu) = ContinuousMap.id D from ContinuousMap.ext (hl hu)]
  · intro h d
    rw [ContinuousMap.comp_apply,hl]
    rfl
  · intro x
    rw [ContinuousMap.comp_apply,hm]
    exact (strip_zero f i hu x.2).symm

private theorem weak_east : weakEquivalence (east f i hv) := by
  let l : 0 ∈ V → C(D,B) := fun h => (nv h).elim
  let r : 1 ∈ V → C(B,B) := fun _ => .id _
  obtain ⟨g,_,hr,hm⟩ := patch_desc f i (S := V) isOpen_Ioi l r (i.comp ContinuousMap.snd)
    (fun h => (nv h).elim) (fun _ _ => rfl)
  apply ofHomotopyInverse
  refine ⟨g,?_,sweep f i isOpen_Ioi inferInstance ⟨1,hv⟩ (fun h => (nv h).elim)
    (fun _ => rfl) _ (fun h => (nv h).elim) ?_ ?_⟩
  · rw [show g.comp (east f i hv) = ContinuousMap.id B from ContinuousMap.ext (hr hv)]
  · intro h b
    rw [ContinuousMap.comp_apply,hr]
    rfl
  · intro x
    rw [ContinuousMap.comp_apply,hm]
    exact (strip_one f i hv x.2).symm

private def half : ↥(U ∩ V) :=
  ⟨⟨1/2,by norm_num,by norm_num⟩,
    by change (1:ℝ)/2 < 1; norm_num,by change (0:ℝ) < 1/2; norm_num⟩

private def center : C(A,Patch f i (U ∩ V)) :=
  (strip f i _).comp ((ContinuousMap.const _ half).prodMk (.id _))

private theorem weak_center : weakEquivalence (center f i) := by
  let l : 0 ∈ U ∩ V → C(D,A) := fun h => (nv h.2).elim
  let r : 1 ∈ U ∩ V → C(B,A) := fun h => (nu h.1).elim
  have ho : IsOpen (U ∩ V) := isOpen_Iio.inter isOpen_Ioi
  obtain ⟨g,_,_,hm⟩ := patch_desc f i ho l r ContinuousMap.snd
    (fun h => (nv h.2).elim) (fun h => (nu h.1).elim)
  apply ofHomotopyInverse
  refine ⟨g,?_,sweep f i ho (Set.ordConnected_Iio.inter Set.ordConnected_Ioi) half
    (fun h => (nv h.2).elim) (fun h => (nu h.1).elim) _
    (fun h => (nv h.2).elim) (fun h => (nu h.1).elim) ?_⟩
  · rw [show g.comp (center f i) = ContinuousMap.id A from ContinuousMap.ext (fun a => hm (half,a))]
  · intro x
    rw [ContinuousMap.comp_apply,hm]
    rfl

private theorem weak_restriction {X Y M N : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N]
    (q : C(X,Y)) {S : Set X} {T : Set Y} (e : q ⁻¹' T = S)
    (u : C(M,S)) (v : C(N,T)) (w : C(M,N))
    (hu : weakEquivalence u) (hv : weakEquivalence v) (hw : weakEquivalence w)
    (h : ∀ x, q (u x).val = (v (w x)).val) :
    weakEquivalence (Locality.restrict q T) := by
  subst S
  apply (twoOfThree u _).2.2 hu
  rw [show (Locality.restrict q T).comp u = v.comp w from
    ContinuousMap.ext (fun x => Subtype.ext (h x))]
  exact (twoOfThree _ _).1 hw hv

variable {A' B' D' : Type} [TopologicalSpace A'] [TopologicalSpace B'] [TopologicalSpace D']
  (f' : C(A',D')) (i' : C(A',B')) (a : C(A,A')) (b : C(B,B')) (d : C(D,D'))
  (hd : ∀ x, d (f x) = f' (a x)) (hb : ∀ x, b (i x) = i' (a x))

private theorem comparison_weak (wa : weakEquivalence a) (wb : weakEquivalence b)
    (wd : weakEquivalence d) :
    weakEquivalence (DoubleMappingCylinder.map f i f' i' a b d hd hb) := by
  let q := DoubleMappingCylinder.map f i f' i' a b d hd hb
  have ht (z) : height f' i' (q z) = height f i z := by
    induction z using Quot.ind with
    | _ x => rcases x with _|_|_ <;> rfl
  let S := height f' i' ⁻¹' U
  let T := height f' i' ⁻¹' V
  have hST : S ∪ T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    exact (lt_or_ge (height f' i' z) 1).imp_right (lt_of_lt_of_le zero_lt_one)
  apply Locality.weak_cover q S T (isOpen_Iio.preimage (height f' i').continuous)
    (isOpen_Ioi.preimage (height f' i').continuous) hST
  · have e : q ⁻¹' S = height f i ⁻¹' U := by ext x; simp only [S,Set.mem_preimage,ht]
    exact weak_restriction q e _ _ d (weak_west f i) (weak_west f' i') wd (fun _ => rfl)
  · have e : q ⁻¹' T = height f i ⁻¹' V := by ext x; simp only [T,Set.mem_preimage,ht]
    exact weak_restriction q e _ _ b (weak_east f i) (weak_east f' i') wb (fun _ => rfl)
  · have e : q ⁻¹' (S ∩ T) = height f i ⁻¹' (U ∩ V) := by
      ext x; simp only [S,T,Set.mem_preimage,Set.mem_inter_iff,ht]
    exact weak_restriction q e (center f i) (center f' i') a
      (weak_center f i) (weak_center f' i') wa (fun _ => rfl)


theorem pushout_gluing : PushoutGluing := by
  intro A B D P A' B' D' P' i f r l i' f' r' l' h h' hi hi' a b d p hb hd hr hl wa wb wd
  let m := pushout.map f i f' i' d b a hd hb
  have wm : weakEquivalence m.hom := by
    apply (twoOfThree (DoubleMappingCylinder.collapse f i) _).2.2
      (ofHomotopyInverse (DoubleMappingCylinder.collapse_inverse f i hi))
    unfold m
    rw [DoubleMappingCylinder.collapse_natural f i f' i' a b d hd hb]
    exact (twoOfThree _ _).1 (comparison_weak _ _ _ _ _ _ _ _ _ wa wb wd)
      (ofHomotopyInverse (DoubleMappingCylinder.collapse_inverse f' i' hi'))
  let e := h.flip.isoPushout
  let e' := h'.flip.isoPushout
  have comm : p = e.hom ≫ m ≫ e'.inv := by
    apply h.hom_ext
    · change r ≫ p = r ≫ h.flip.isoPushout.hom ≫ m ≫ h'.flip.isoPushout.inv
      rw [hr,← Category.assoc,h.flip.inr_isoPushout_hom]
      simp [m]
    · change l ≫ p = l ≫ h.flip.isoPushout.hom ≫ m ≫ h'.flip.isoPushout.inv
      rw [hl,← Category.assoc,h.flip.inl_isoPushout_hom]
      simp [m]
  rw [comm]
  have w : weakEquivalence e.hom.hom :=
    weak_of_homeo _ (TopCat.homeoOfIso e).isHomeomorph
  have w' : weakEquivalence e'.inv.hom :=
    weak_of_homeo _ (TopCat.homeoOfIso e'.symm).isHomeomorph
  exact (twoOfThree _ _).1 w ((twoOfThree _ _).1 wm w')

end Cylinder

theorem realize_weak : expected := of_pushout_gluing Cylinder.pushout_gluing

end IndexGeometry.TOP05.PowerRealization
