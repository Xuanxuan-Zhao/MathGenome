import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrtho
import Batteries.Tactic.OpenPrivate
noncomputable section
open Bundle Set Filter Topology Matrix
open scoped Bundle
namespace JointTopology.Bundles.Ambient
open Frames Projection
open private gram projMat kerMat from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjection
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]
variable (V : VBundle 𝕜 X) {N : ℕ}
variable (i : ∀ x, V.E x →ₗ[𝕜] Std 𝕜 N)
abbrev BasisAt (x : X) := Std 𝕜 V.rank ≃ₗ[𝕜] V.E x
variable {V} {x : X}

def mat (b : BasisAt V x) := LinearMap.toMatrix' ((i x).comp b.toLinearMap)

lemma mat_apply (b : BasisAt V x) (v) : (mat i b).mulVecLin v = i x (b v) :=
  LinearMap.toMatrix'_mulVec ((i x).comp b.toLinearMap) v

lemma mat_range (b : BasisAt V x) :
    LinearMap.range (mat i b).mulVecLin = LinearMap.range (i x) := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,(mat_apply i b v).symm⟩
  · rintro ⟨v,rfl⟩
    exact ⟨b.symm v, by rw [mat_apply,LinearEquiv.apply_symm_apply]⟩

variable (hi : ∀ x, Function.Injective (i x))
include hi in
lemma mat_inj (b : BasisAt V x) : Function.Injective (mat i b).mulVec := by
  change Function.Injective (mat i b).mulVecLin
  intro v w h
  rw [mat_apply,mat_apply] at h
  exact b.injective (hi x h)

def retract (b : BasisAt V x) : Std 𝕜 N →ₗ[𝕜] V.E x :=
  let A := mat i b
  b.toLinearMap.comp (((Aᴴ * A)⁻¹ * Aᴴ).mulVecLin)

lemma retract_proj (b : BasisAt V x) (z) :
    i x (retract i b z) = (ortho (mat i b)).mulVecLin z := by
  let A := mat i b
  change i x (b (((Aᴴ * A)⁻¹ * Aᴴ) *ᵥ z)) = _
  rw [← mat_apply, mulVecLin_apply, mulVec_mulVec, ortho, Matrix.mul_assoc]
  rfl

include hi in
lemma retract_eq (b c : BasisAt V x) : retract i b = retract i c := by
  apply LinearMap.ext
  intro z
  apply hi x
  rw [retract_proj,retract_proj, Projection.independent _ _ (mat_inj i hi b)
    (mat_inj i hi c) ((mat_range i b).trans (mat_range i c).symm)]

def baseFrame (V : VBundle 𝕜 X) (x : X) : BasisAt V x :=
  (coordinates V (trivializationAt V.F V.E x) x
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)).symm

include hi in
lemma retract_cont (ci : Continuous (fun p : V.Total => i p.1 p.2)) :
    Continuous (fun p : X × Std 𝕜 N =>
      (⟨p.1,retract i (baseFrame V p.1) p.2⟩ : V.Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt V.F V.E p.1
  let U := {q : X × Std 𝕜 N | q.1 ∈ e.baseSet}
  have hu : U ∈ 𝓝 p := (e.open_baseSet.preimage continuous_fst).mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  apply ContinuousOn.continuousAt _ hu
  rw [continuousOn_iff_continuous_domRestrict]
  let y := fun q : U => q.val.1
  have cy : Continuous y := continuous_subtype_val.fst
  have hy : ∀ q, y q ∈ e.baseSet := fun q => q.property
  let b := fun q => (coordinates V e (y q) (hy q)).symm
  let A := fun q => mat i (b q)
  have ca : Continuous A := by
    apply continuous_matrix
    intro j k
    exact (continuous_apply j).comp (ci.comp (from_std V e cy hy
      (continuous_const (y := Pi.single k 1))))
  have cg : Continuous (fun q => ((A q)ᴴ * A q)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    refine (continuousAt_matrix_inv ((A q)ᴴ * A q) ?_).comp (f := fun s => (A s)ᴴ * A s)
      (ca.matrix_conjTranspose.matrix_mul ca).continuousAt
    simp only [funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (gram (mat_inj i hi (b q))).ne_zero
  have cr := from_std V e cy hy
    ((cg.matrix_mul ca.matrix_conjTranspose).matrix_mulVec continuous_subtype_val.snd)
  refine cr.congr ?_
  intro q
  change (⟨y q,retract i (b q) q.val.2⟩ : V.Total) =
    ⟨y q,retract i (baseFrame V (y q)) q.val.2⟩
  rw [retract_eq i hi (b q) (baseFrame V (y q))]

include hi in
lemma split (ci : Continuous (fun p : V.Total => i p.1 p.2)) (m : Option V.Metric)
    (hm : ∀ g, m = some g → ∀ x v w, pairing (i x v) (i x w) = g.inner x v w) :
    Complement V m N := by
  let r := fun x => retract i (baseFrame V x)
  have cr := retract_cont i hi ci
  have left (x) (v : V.E x) : r x (i x v) = v := by
    apply hi x
    rw [show r x = _ from (rfl : r x = retract i (baseFrame V x)),retract_proj]
    apply (projMat (mat_inj i hi (baseFrame V x))).map_id
    rw [mat_range]
    exact ⟨_,rfl⟩
  let P := fun x => (i x).comp (r x)
  have ker (x) : LinearMap.ker (P x) = LinearMap.ker (r x) := by
    ext z
    simp only [LinearMap.mem_ker,P,LinearMap.comp_apply, map_eq_zero_iff _ (hi x)]
  refine ⟨i,r,ci,cr,left,?_,?_,hm⟩
  · have hp : Splits (VBundle.trivial 𝕜 X N) P := by
      apply projection
      · let e := Trivial.homeomorphProd X (Std 𝕜 N)
        exact e.symm.continuous.comp (e.continuous.fst.prodMk ((ci.comp cr).comp e.continuous))
      · intro x z
        change i x (r x (i x (r x z))) = _
        rw [left]
        rfl
      · have rank (x) : Module.finrank 𝕜 (LinearMap.range (P x)) = V.rank := by
          have he : LinearMap.range (P x) = LinearMap.range (i x) := by
            apply le_antisymm
            · rintro _ ⟨z,rfl⟩
              exact ⟨_,rfl⟩
            · rintro _ ⟨v,rfl⟩
              exact ⟨i x v, by simp [P,left]⟩
          rw [he, LinearMap.finrank_range_of_inj (hi x), ← (baseFrame V x).finrank_eq]
          simp [Std]
        exact fun x => Eventually.of_forall fun y => (rank y).trans (rank x).symm
    have h := hp.2.1
    change Subbundle (VBundle.trivial 𝕜 X N) (fun x => LinearMap.ker (P x)) at h
    exact (congrArg (fun D : X → Submodule 𝕜 (Std 𝕜 N) =>
      Subbundle (VBundle.trivial 𝕜 X N) D) (funext ker)).mp h
  · intro x z
    change z ∈ LinearMap.ker (r x) ↔ _
    rw [← ker,LinearMap.mem_ker]
    change i x (retract i (baseFrame V x) z) = 0 ↔ _
    rw [retract_proj,← LinearMap.mem_ker,kerMat (mat_inj i hi _),mat_range]
    exact ⟨fun h v => h _ ⟨v,rfl⟩, by rintro h _ ⟨v,rfl⟩; exact h v⟩

section Pad
variable {J : Type v} (f : J ↪ Fin N)

def pad : (J → 𝕜) →ₗ[𝕜] Std 𝕜 N where
  toFun v := Function.extend f v 0
  map_add' v w := by
    ext j
    by_cases h : j ∈ range f
    · obtain ⟨k,rfl⟩ := h
      simp [f.injective.extend_apply]
    · simp [Function.extend_apply' _ _ j h]
  map_smul' c v := by
    ext j
    by_cases h : j ∈ range f
    · obtain ⟨k,rfl⟩ := h
      simp [f.injective.extend_apply]
    · simp [Function.extend_apply' _ _ j h]

lemma pad_apply (v : J → 𝕜) (j) : pad f v (f j) = v j :=
  f.injective.extend_apply _ _ _

lemma pad_pair [Fintype J] (v w : J → 𝕜) :
    pairing (pad f v) (pad f w) = ∑ j, star (v j) * w j := by
  symm
  apply Fintype.sum_of_injective f f.injective
  · intro j hj
    rw [show pad f w j = 0 from Function.extend_apply' (f := ⇑f) w (0 : Std 𝕜 N) j hj,mul_zero]
  · intro j
    rw [pad_apply,pad_apply]

end Pad

variable (V) (m : Option V.Metric) (e : Chart V) [MemTrivializationAtlas e]

lemma localCoords :
    ∃ a : ∀ x : e.baseSet, V.E x.val ≃ₗ[𝕜] Std 𝕜 V.rank,
      Continuous (fun p : {p : V.Total // p.1 ∈ e.baseSet} =>
        a ⟨p.val.1,p.property⟩ p.val.2) ∧
      ∀ g, m = some g → ∀ x v w, pairing (a x v) (a x w) = g.inner x.val v w := by
  let S := {p : V.Total // p.1 ∈ e.baseSet}
  let y := fun p : S => (⟨p.val.1,p.property⟩ : e.baseSet)
  have cy : Continuous y :=
    ((FiberBundle.continuous_proj V.F V.E).comp continuous_subtype_val).subtype_mk _
  have c := to_std V e (x := fun p : S => p.val.1) (fun p => p.property)
    (v := fun p => p.val.2) continuous_subtype_val
  cases m with
  | none => exact ⟨fun x => coordinates V e x.val x.property,c,by simp⟩
  | some g =>
    obtain ⟨b,ho,h⟩ := gs_chart V e g
    refine ⟨fun x => (b x).symm,?_,?_⟩
    · have L := gl_eval ((gl_symm h).comp cy) c
      simp only [Function.comp_apply,y,LinearEquiv.symm_trans_apply,
        LinearEquiv.symm_apply_apply] at L
      exact L
    · intro g2 hg x v w
      cases hg
      rw [← ho,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

lemma scalePair {r : ℕ} (t : ℝ) (ht : 0 ≤ t) (v w : Std 𝕜 r) :
    pairing ((Real.sqrt t : 𝕜) • v) ((Real.sqrt t : 𝕜) • w) = (t : 𝕜) * pairing v w := by
  unfold pairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul,star_mul',RCLike.star_def,RCLike.conj_ofReal]
  have h : (Real.sqrt t : 𝕜) * (Real.sqrt t : 𝕜) = (t : 𝕜) := by
    rw [← RCLike.ofReal_mul,Real.mul_self_sqrt ht]
  calc
    _ = ((Real.sqrt t : 𝕜) * (Real.sqrt t : 𝕜)) *
        (star (v j) * w j) := by rw [RCLike.star_def]; ring
    _ = _ := by rw [h,RCLike.star_def]

lemma weighted (t : C(X,ℝ)) (ht : ∀ x, 0 ≤ t x) (hs : tsupport t ⊆ e.baseSet) :
    ∃ L : ∀ x, V.E x →ₗ[𝕜] Std 𝕜 V.rank,
      Continuous (fun p : V.Total => L p.1 p.2) ∧
      (∀ x, 0 < t x → Function.Injective (L x)) ∧
      ∀ g, m = some g → ∀ x v w, pairing (L x v) (L x w) = (t x : 𝕜) * g.inner x v w := by
  classical
  obtain ⟨a,ca,ha⟩ := localCoords V m e
  let A (x : X) : V.E x →ₗ[𝕜] Std 𝕜 V.rank :=
    if h : x ∈ e.baseSet then (a ⟨x,h⟩).toLinearMap else 0
  let L := fun x => (Real.sqrt (t x) : 𝕜) • A x
  have pos (x) (h : x ∈ e.baseSet) (v) :
      L x v = (Real.sqrt (t x) : 𝕜) • a ⟨x,h⟩ v := by simp [L,A,h]
  have neg (x) (h : t x = 0) (v) : L x v = 0 := by simp [L,h]
  refine ⟨L,?_,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro p
    have cp := FiberBundle.continuous_proj V.F V.E
    by_cases hp : p.1 ∈ e.baseSet
    · apply ContinuousOn.continuousAt _ ((e.open_baseSet.preimage cp).mem_nhds hp)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (((RCLike.continuous_ofReal : Continuous (RCLike.ofReal : ℝ → 𝕜)).comp
        ((t.continuous.comp (cp.comp continuous_subtype_val)).sqrt)).smul ca).congr ?_
      exact fun q => (pos _ q.property _).symm
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs p.1) hp)
      apply (continuousAt_const (y := (0 : Std 𝕜 V.rank))).congr
      filter_upwards [cp.continuousAt.eventually hz] with q hq
      exact (neg q.1 hq q.2).symm
  · intro x hx v w h
    have hu := hs (subset_tsupport t (show x ∈ Function.support t from hx.ne'))
    rw [pos x hu,pos x hu] at h
    exact (a ⟨x,hu⟩).injective (smul_right_injective (Std 𝕜 V.rank)
      (show (Real.sqrt (t x) : 𝕜) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr hx).ne') h)
  · intro g hg x v w
    by_cases h : t x = 0
    · simp [neg x h,h,pairing]
    have hu := hs (subset_tsupport t (show x ∈ Function.support t from h))
    rw [pos x hu,pos x hu,scalePair _ (ht x),ha g hg]

lemma combine {J : Type v} [Fintype J] (ρ : PartitionOfUnity J X univ)
    (L : J → ∀ x, V.E x →ₗ[𝕜] Std 𝕜 V.rank)
    (c : ∀ j, Continuous (fun p : V.Total => L j p.1 p.2))
    (inj : ∀ j x, 0 < ρ j x → Function.Injective (L j x))
    (iso : ∀ j g, m = some g → ∀ x v w,
      pairing (L j x v) (L j x w) = (ρ j x : 𝕜) * g.inner x v w)
    (f : (J × Fin V.rank) ↪ Fin N) : Complement V m N := by
  let B (x) : V.E x →ₗ[𝕜] (J × Fin V.rank → 𝕜) :=
    LinearMap.pi fun jk => (LinearMap.proj jk.2).comp (L jk.1 x)
  let I := fun x => (pad f).comp (B x)
  apply split I
  · intro x v w h
    obtain ⟨j,hj⟩ := ρ.exists_pos (mem_univ x)
    apply inj j x hj
    ext k
    have he := congrFun h (f (j,k))
    change pad f (B x v) _ = pad f (B x w) _ at he
    rw [pad_apply,pad_apply] at he
    exact he
  · apply continuous_pi
    intro l
    by_cases h : l ∈ range f
    · obtain ⟨⟨j,k⟩,rfl⟩ := h
      refine ((continuous_apply k).comp (c j)).congr ?_
      intro p
      exact (pad_apply f (B p.1 p.2) (j,k)).symm
    · refine (continuous_const (y := (0 : 𝕜))).congr ?_
      intro p
      exact (Function.extend_apply' (f := ⇑f) (B p.1 p.2) (0 : Std 𝕜 N) l h).symm
  · intro g hg x v w
    change pairing (pad f (B x v)) (pad f (B x w)) = _
    rw [pad_pair,Fintype.sum_prod_type]
    change (∑ j, pairing (L j x v) (L j x w)) = _
    simp_rw [fun j => iso j g hg x v w]
    have h := ρ.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at h
    rw [← Finset.sum_mul,← RCLike.ofReal_sum,h,RCLike.ofReal_one,one_mul]

variable [CompactSpace X] [T2Space X]
lemma eventuallyComplement : ∃ n, ∀ N ≥ n, Complement V m N := by
  classical
  let d := trivializationAt V.F V.E
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (d x).baseSet)
    (fun x => (d x).open_baseSet)
    (fun x _ => mem_iUnion.mpr ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩)
  have cover (x : X) : ∃ j : s, x ∈ (d j.val).baseSet := by
    obtain ⟨i,h⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨hi,hx⟩ := mem_iUnion.mp h
    exact ⟨⟨i,hi⟩,hx⟩
  obtain ⟨_,_,ρ,hρ⟩ := paracompactNumerable (fun j : s => (d j.val).baseSet)
    (fun j => (d j.val).open_baseSet) cover
  choose L c inj iso using fun j : s =>
    weighted V m (d j.val) (ρ j) (ρ.nonneg j) (hρ j)
  refine ⟨Fintype.card (s × Fin V.rank),fun N hN => ?_⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (s × Fin V.rank) ≤ Fintype.card (Fin N) by simpa using hN)
  exact combine V m ρ L c inj iso f

theorem fixed : fixedStatement.{u} := by
  intro K _ B _ _ _ W h
  obtain ⟨n,hn⟩ := eventuallyComplement W h
  exact ⟨n,hn n le_rfl⟩

theorem varying : varyingStatement.{u} := by
  classical
  intro K _ B _ _ _ d hd W h
  let : Fintype (range d) := ((isCompact_range hd).finite DiscreteTopology.isDiscrete).fintype
  have (n : range d) : CompactSpace {x // d x = n.val} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hd continuous_const).isCompact
  choose k hk using fun n => eventuallyComplement (W n) (h n)
  exact ⟨Finset.univ.sup k,fun n => hk n _ (Finset.le_sup (f := k) (Finset.mem_univ n))⟩

end JointTopology.Bundles.Ambient
