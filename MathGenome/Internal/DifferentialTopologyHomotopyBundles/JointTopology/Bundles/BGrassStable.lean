import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrassStable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCellCoh
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202.Cellular P202Specs.CohomologyPairs P202Specs.RelativeSingularChains
open JointTopology.BCellCoh JointTopology.CellComparison JointTopology.CellChains
open Set Topology
namespace JointTopology.Bundles.Grass.Stability
universe v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure Y]
  (A : Subcomplex Y) {b : ℕ}

lemma chains_zero (ha : ∀ n, n < b → ∀ c, c ∈ A.cells n)
    (q : ℤ) (hq : q < (b : ℤ)) : IsZero ((cells A).X q) := by
  by_cases h : q < 0
  · exact BCellCoh.negative _ _ h
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
  apply (atNat (CCell A) n).isZero_iff.mpr
  change IsZero (group A ℤ ℤ n)
  obtain ⟨e,_⟩ := (CellChains.columns ℤ ℤ A n).2.2
  rw [ModuleCat.isZero_iff_subsingleton]
  constructor
  intro x y
  apply e.injective
  ext1 c
  exact (c.property (ha n (by omega) c.val)).elim

lemma relative_zero (ha : ∀ n, n < b → ∀ c, c ∈ A.cells n)
    (M : Type v) [AddCommGroup M] (q : ℤ) (hq : q < (b : ℤ)) :
    IsZero (relativeCohomology ℤ M (total A) q) := by
  obtain ⟨m⟩ := BCellCoh.models A
  have := (BCellCoh.isomorphism m).2 M q
  apply (asIso (comparison M m q)).isZero_iff.mpr
  rw [← exactAt_iff_isZero_homology]
  apply ShortComplex.exact_of_isZero_X₂
  change IsZero (ModuleCat.of ℤ (((cells A).X q) →ₗ[ℤ] M))
  have := ModuleCat.isZero_iff_subsingleton.mp (chains_zero A ha q hq)
  exact ModuleCat.isZero_of_subsingleton _

lemma restriction_iso (P : Pair.{0}) (M : Type v) [AddCommGroup M] (q : ℤ)
    (h : IsZero (relativeCohomology ℤ M P q))
    (k : IsZero (relativeCohomology ℤ M P (q+1))) :
    IsIso ((ordinaryCohomologyFunctor ℤ M q).map P.inclusion.op) := by
  let S := cochainSequence ℤ M P
  have hs : S.ShortExact := shortExact_of_degreewise_shortExact S
    (P202.CohomologyPairs.short_exact ℤ M P)
  change IsIso (homologyMap S.g q)
  have : Mono (homologyMap S.g q) := (hs.homology_exact₂ q).mono_g (h.eq_of_src _ _)
  have : Epi (homologyMap S.g q) :=
    (hs.homology_exact₃ q (q+1) rfl).epi_f (k.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma of_stage (i : X → Y) (hi : IsEmbedding i) (he : A.carrier = range i)
    (ha : ∀ n, n < b → ∀ c, c ∈ A.cells n) : stableThrough.{v} i b := by
  refine ⟨hi.continuous, ?_⟩
  intro M _ q hq
  let e : TopCat.of X ≅ (total A).sub :=
    TopCat.isoOfHomeo (hi.toHomeomorph.trans (Homeomorph.setCongr he.symm))
  change IsIso ((ordinaryCohomologyFunctor ℤ M q).map
    ((total A).inclusion.op ≫ e.hom.op))
  rw [Functor.map_comp]
  have := restriction_iso (total A) M q (relative_zero A ha M q (by omega))
    (relative_zero A ha M (q+1) (by omega))
  infer_instance

lemma of_lift (p : X → Y) (hp : Schubert.lifted p)
    (ha : ∀ n, n < b → ∀ c, c ∈ A.cells n) :
    ∃ (_ : CWStructure X) (B : Subcomplex X), B.carrier = p ⁻¹' A.carrier ∧
      ∀ n, n < b → ∀ c, c ∈ B.cells n := by
  obtain ⟨cw,e,hchar,hpre⟩ := hp
  obtain ⟨B,hB⟩ := hpre A
  refine ⟨cw,B,hB,?_⟩
  intro n hn c
  obtain ⟨f,rfl⟩ := (e n).surjective c
  obtain ⟨d,hd⟩ := f.property
  let z : OpenDisk n := ⟨0, by simp⟩
  have hx : interiorMap X n (e n f) z ∈ B.carrier := by
    rw [hB]
    refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨d,ha n hn d⟩,z,?_⟩⟩
    change characteristic Y n d _ = p (characteristic X n (e n f) _)
    rw [hchar,hd]
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  obtain ⟨d',hd'⟩ := mem_iUnion.mp hm
  have eq : (⟨m,d'.val⟩ : Σ k, Cell X k) = ⟨n,e n f⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
      hd' ⟨z,rfl⟩
  exact (congrArg (fun i : Σ k, Cell X k => i.2 ∈ B.cells i.1) eq).mp d'.property

lemma low_cells {K : Type} [RCLike K] {r N : ℕ} (D : Schubert.Model K r) :
    letI := D.cw
    ∀ (A : Subcomplex (Plane K r ⊤)),
      (∀ n c, c ∈ A.cells n ↔ Schubert.bounded (D.label ⟨n,c⟩) N) →
      ∀ n, n < Module.finrank ℝ K * (N+1-r) → ∀ c, c ∈ A.cells n := by
  let := D.cw
  intro A ha n hn c
  apply (ha n c).mpr
  intro j
  by_contra h
  apply hn.not_ge
  rw [← D.dimension n c]
  apply Nat.mul_le_mul_left
  exact le_trans (show N+1-r ≤ D.label ⟨n,c⟩ j - j.val by omega)
    (Finset.single_le_sum (f := fun i : Fin r => D.label ⟨n,c⟩ i - i.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

theorem ordinary : ordinaryType.{v} := by
  intro K _ r N _ _
  obtain ⟨D,_⟩ := Schubert.ordinary K
  let := (D r).cw
  obtain ⟨A,hA,ha,hi,_⟩ := (D r).stages N
  exact of_stage A _ hi hA (low_cells (D r) A ha)

theorem oriented : orientedType.{v} := by
  intro r N hr _
  obtain ⟨D,_⟩ := Schubert.ordinary ℝ
  let := (D r).cw
  obtain ⟨A,hA,ha,_⟩ := (D r).stages N
  obtain ⟨_,hl,hs⟩ := Schubert.oriented r hr
  obtain ⟨he,hi⟩ := hs N
  have h := low_cells (D r) A ha
  rw [Module.finrank_self,one_mul] at h
  obtain ⟨cw,B,hB,hb⟩ := of_lift A _ hl h
  rw [hA,he] at hB
  exact of_stage B _ hi hB hb

end JointTopology.Bundles.Grass.Stability
