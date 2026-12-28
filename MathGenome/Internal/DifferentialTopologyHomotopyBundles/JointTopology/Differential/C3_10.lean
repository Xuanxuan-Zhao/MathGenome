import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCellPair
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.TorusHomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202Specs.PrismHomotopy
namespace JointTopology.SlabHomology
open SmoothManifolds ModelData MorseData HandleData Filter Topology Set
universe u v
variable (K : Type u) [Field K] {M : Type v} [TopologicalSpace M] {A B Y : Set M}

def retractIso (ay : A ⊆ Y) (yb : Y ⊆ B) {H : unitInterval × B → B}
    (h : CoreData.Strong (Subtype.val ⁻¹' Y) H) (j : ℕ) :
    relativeHomology K K (regionPair A Y) (j : ℤ) ≅
      relativeHomology K K (regionPair A B) (j : ℤ) := by
  let i : regionPair A Y ⟶ regionPair A B :=
    ⟨TopCat.ofHom ⟨Set.inclusion yb, continuous_inclusion yb⟩, fun _ hx => hx⟩
  let r : regionPair A B ⟶ regionPair A Y :=
    ⟨TopCat.ofHom ⟨fun x : B => ⟨(H (1,x)).val, h.2.2.1 x⟩,
      (continuous_subtype_val.comp (h.1.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
      by
        intro x hx
        change (H (1,x)).val ∈ A
        rw [h.2.2.2 1 x (ay hx)]
        exact hx⟩
  have e : i ≫ r = 𝟙 _ := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact congrArg (Subtype.val : B → M) (h.2.2.2 1 (Set.inclusion yb x) x.property)
  let G : PairHomotopy (𝟙 (regionPair A B)) (r ≫ i) :=
    ⟨⟨⟨H, h.1⟩, h.2.1, fun _ => rfl⟩, by
      intro t x
      change (H (t,x.val)).val ∈ A
      rw [h.2.2.2 t x.val (ay x.property)]
      exact x.property⟩
  let F := relativeHomologyFunctor K K (j : ℤ)
  refine ⟨F.map i, F.map r, ?_, ?_⟩
  · rw [← F.map_comp, e, F.map_id]
    rfl
  · rw [← F.map_comp]
    exact (P202.PrismHomotopy.relativeHomology K K G j).1.symm.trans (F.map_id _)

lemma retractZero (ab : A ⊆ B) {H : unitInterval × B → B}
    (h : CoreData.Strong (Subtype.val ⁻¹' A) H) (j : ℕ) :
    IsZero (relativeHomology K K (regionPair A B) (j : ℤ)) := by
  apply (retractIso K (Subset.refl A) ab h j).isZero_iff.mp
  rw [IsZero.iff_id_eq_zero]
  have e := P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
    K K (𝟙 (regionPair A A)) (fun x => x.property) (j : ℤ)
  rw [CategoryTheory.Functor.map_id] at e
  exact e

def diskPoint {k : ℕ} (x : (referenceDiskPair.{v} k).space) : Disk k :=
  ⟨x.down.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.down.property⟩

lemma cellHomology [T2Space M] {k : ℕ} {g : Disk k → M}
    (c : CriticalChange.Cell A B g) (ha : IsCompact A) (j : ℕ) :
    (j = k → Nonempty (relativeHomology K K (regionPair A B) (j : ℤ) ≃ₗ[K] K)) ∧
    (j ≠ k → IsZero (relativeHomology K K (regionPair A B) (j : ℤ))) := by
  obtain ⟨emb, face, _, sub, H, hH⟩ := c
  let Y := A ∪ range g
  let P := regionPair A Y
  have : T2Space P.space := inferInstanceAs (T2Space Y)
  have cp : IsCompact P.subspace := by
    change IsCompact ((Subtype.val : Y → M) ⁻¹' A)
    exact IsEmbedding.subtypeVal.isInducing.isCompact_preimage' ha
      (fun x hx => ⟨⟨x, Or.inl hx⟩, rfl⟩)
  have cd : Continuous (diskPoint.{v} (k := k)) :=
    (continuous_subtype_val.comp continuous_uliftDown).subtype_mk _
  let m : referenceDiskPair.{v} k ⟶ P :=
    ⟨TopCat.ofHom ⟨fun x => CriticalChange.piece A g (diskPoint x),
      (emb.continuous.comp cd).subtype_mk _⟩,
      fun x hx => (face (diskPoint x)).mpr hx⟩
  have bij : BijOn m.map (referenceDiskPair k).subspaceᶜ P.subspaceᶜ := by
    refine ⟨fun x hx h => hx ((face (diskPoint x)).mp h), ?_, ?_⟩
    · intro x _ y _ e
      have he : g (diskPoint x) = g (diskPoint y) := congrArg Subtype.val e
      exact ULift.ext (Subtype.ext (congrArg (Subtype.val : Disk k → V k) (emb.injective he)))
    · intro y hy
      change y.val ∉ A at hy
      obtain ⟨z, hz⟩ := y.property.resolve_left hy
      let x : (referenceDiskPair.{v} k).space :=
        ULift.up ⟨z.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property⟩
      exact ⟨x, fun hx => hy (hz ▸ (face z).mpr hx), Subtype.ext hz⟩
  have := CellPair.comparison K k P cp m bij j
  let e : relativeHomology K K (referenceDiskPair.{v} k) (j : ℤ) ≅
      relativeHomology K K (regionPair A B) (j : ℤ) :=
    asIso ((relativeHomologyFunctor K K (j : ℤ)).map m) ≪≫
      retractIso K (show A ⊆ Y from subset_union_left) sub hH j
  have d := P202.Homology.DiskBridge.referenceDiskHomology.{u,u,v} K K k j
  exact ⟨fun hj => (d.1 hj).map (fun l => e.symm.toLinearEquiv.trans l),
    fun hj => e.isZero_iff.mp (d.2 hj)⟩

theorem critical : criticalType.{u,v} := by
  intro K _ n k a M _ S f p d hf hn hi hd hc hu
  let := S.topologicalManifold.hausdorff
  obtain ⟨q, _, L, he⟩ := CriticalChange.handle S f p d hf hn hi hd hc hu
  filter_upwards [he] with ε h
  exact ⟨h.1, h.2.1, cellHomology K h.2.2.2.2.2.1⟩

variable {a b : ℝ} {f : M → ℝ}

def lowerHeight (ab : a < b) (t : unitInterval) (s : Icc a b) : Icc a b :=
  ⟨max a (s.val - t.val * (b-a)), le_max_left _ _,
    max_le ab.le ((sub_le_self _ (mul_nonneg t.property.1 (sub_nonneg.mpr ab.le))).trans
      s.property.2)⟩

lemma lowerStart (ab : a < b) (s : Icc a b) : lowerHeight ab 0 s = s := by
  apply Subtype.ext
  change max a (s.val - 0 * (b-a)) = s.val
  rw [zero_mul, sub_zero, max_eq_right s.property.1]

lemma lowerEnd (ab : a < b) (s : Icc a b) : (lowerHeight ab 1 s).val = a := by
  change max a (s.val - 1 * (b-a)) = a
  exact max_eq_left (by linarith [s.property.2])

lemma lowerFixed (ab : a < b) (s : Icc a b) (hs : s.val ≤ a) (t : unitInterval) :
    lowerHeight ab t s = s := by
  apply Subtype.ext
  exact (max_eq_left ((sub_le_self _ (mul_nonneg t.property.1
    (sub_nonneg.mpr ab.le))).trans hs)).trans (le_antisymm s.property.1 hs)

lemma productStrong (ab : a < b) (cf : Continuous f)
    (E : (level f a × Icc a b) ≃ₜ slab f a b)
    (ht : ∀ w, f (E w).val = w.2.val) :
    ∃ H : unitInterval × sublevel f b → sublevel f b,
      CoreData.Strong (Subtype.val ⁻¹' sublevel f a) H := by
  let X := sublevel f b
  let D := unitInterval × X
  let L : Set D := {z | f z.2.val ≤ a}
  let U : Set D := {z | a ≤ f z.2.val}
  let w : U → level f a × Icc a b :=
    fun z => E.symm ⟨z.val.2.val, z.property, z.val.2.property⟩
  have cw : Continuous w :=
    E.symm.continuous.comp ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have ew (z : U) : (E (w z)).val = z.val.2.val :=
    congrArg Subtype.val (E.apply_symm_apply _)
  let v : U → level f a × Icc a b :=
    fun z => ((w z).1, lowerHeight ab z.val.1 (w z).2)
  have cv : Continuous v := by
    apply cw.fst.prodMk
    exact (continuous_const.max ((continuous_subtype_val.comp cw.snd).sub
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
      continuous_const))).subtype_mk _
  let G : U → X := fun z => ⟨(E (v z)).val, (E (v z)).property.2⟩
  have cg : Continuous G :=
    (continuous_subtype_val.comp (E.continuous.comp cv)).subtype_mk _
  have same (z : U) (h : lowerHeight ab z.val.1 (w z).2 = (w z).2) :
      G z = z.val.2 := by
    have e : v z = w z := Prod.ext rfl h
    apply Subtype.ext
    change (E (v z)).val = _
    rw [e, ew]
  classical
  let H : D → X := fun z => if h : z ∈ U then G ⟨z,h⟩ else z.2
  have upper (z : U) : H z.val = G z := dite_eq_left z.property
  have low (z : D) (h : z ∈ L) : H z = z.2 := by
    by_cases hu : z ∈ U
    · rw [upper ⟨z,hu⟩]
      apply same
      apply lowerFixed
      rw [← ht, ew]
      exact h
    · exact dite_eq_right hu
  refine ⟨H, ?_, ?_, ?_, fun t x hx => low (t,x) hx⟩
  · have c : Continuous (fun z : D => f z.2.val) :=
      cf.comp (continuous_subtype_val.comp continuous_snd)
    have l : ContinuousOn H L := continuous_snd.continuousOn.congr low
    have u : ContinuousOn H U := continuousOn_iff_continuous_domRestrict.mpr
      (cg.congr (fun z => (upper z).symm))
    have cov : L ∪ U = univ := eq_univ_of_forall fun z => le_total (f z.2.val) a
    rw [← continuousOn_univ, ← cov]
    exact l.union_of_isClosed u (isClosed_le c continuous_const) (isClosed_le continuous_const c)
  · intro x
    by_cases h : (0,x) ∈ U
    · exact (upper ⟨(0,x),h⟩).trans (same _ (lowerStart ab _))
    · exact dite_eq_right h
  · intro x
    change f (H (1,x)).val ≤ a
    by_cases h : (1,x) ∈ U
    · rw [upper ⟨(1,x),h⟩]
      change f (E (v ⟨(1,x),h⟩)).val ≤ a
      rw [ht]
      exact (lowerEnd ab _).le
    · have hl : (1,x) ∈ L := le_of_not_ge (show ¬ a ≤ f x.val from h)
      rw [low _ hl]
      exact hl

lemma regular {n : ℕ} {k : ModelKind} {S : Manifold n k M}
    (sl : RegularSlab.Claim S f a b) : regularClaim K S f a b := by
  intro ab hf hc hn j
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun p =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (hf p).1
  obtain ⟨E, he, _⟩ := (sl ab hf hc hn).1.2
  obtain ⟨H,h⟩ := productStrong ab cf E he
  exact retractZero K (show sublevel f a ⊆ sublevel f b from
    fun x hx => le_trans hx ab.le) h j

theorem interior : interiorType.{u,v} := by
  intro K _ n k M _ S f a b hd
  exact regular K (RegularSlab.interior S f a b hd)

theorem cobordism : cobordismType.{u,v} := by
  intro K _ n A B C f a b he
  exact regular K (RegularSlab.cobordism C f a b he)

end JointTopology.SlabHomology
