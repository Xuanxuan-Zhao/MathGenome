import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Normalize
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.SmoothApprox
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Rounding
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Bands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandArcs
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandTubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandRounding
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover

/-!
# Framed band slides

The relative general position argument supplies `BandArcSpec.Exterior`.
The arc, tube and rounding theorems then produce all partial slides.
To compute the class of an edge we lift the two lobes of the pinch
and undo any changes of its path through earlier summands.

`geometry` retains the relative isotopies and based paths.
`finiteRows` and `weightedRows` sum the homology formulas.
`reversedIncidence` compares counts in the two orders of the tangent blocks.
-/

noncomputable section
namespace IndexGeometry.TOP08.Bands
open BandSpec MonoidAlgebra
variable {G : Type} [Group G]

theorem expansion : BandSpec.expansion := by
  intro G _ a
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨[], rfl⟩
  | add x y hx hy =>
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨m,rfl⟩ := hy
    exact ⟨l ++ m, by simp⟩
  | single g z =>
    cases z with
    | ofNat n =>
      refine ⟨List.replicate n (g,1), ?_⟩
      simp [List.sum_replicate, MonoidAlgebra.smul_single]
    | negSucc n =>
      refine ⟨List.replicate (n+1) (g,-1), ?_⟩
      simp [List.sum_replicate, MonoidAlgebra.smul_single, Int.negSucc_eq]

theorem bar_bar (x : RingOf G) : bar (bar x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g r => simp [bar]

theorem bar_mul (x y : RingOf G) : bar (x * y) = bar y * bar x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, mul_add]
  | single g r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, add_mul]
    | single h s => simp [bar, single_mul_single, mul_comm r s]

theorem reversal : BandSpec.reversal := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y E _ p g a b
    change a = g.val b ↔ b = g.val.symm a
    constructor
    · rintro rfl
      exact (g.val.symm_apply_apply b).symm
    · rintro rfl
      exact (g.val.apply_symm_apply a).symm
  · intro G I J _ X _ g s e A B j i
    simp only [B,A, Matrix.of_apply, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [bar, MonoidAlgebra.smul_single]
  · intro G _ x y a
    rw [map_add, bar_mul, bar_bar, bar_bar]

theorem orientation : BandSpec.orientation := by
  intro M o σ
  let P := (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ).submatrix id σ.symm
  have changeSign (x : M) (b : GEO12.Frame M x) :
      o.sign x (b.reindex σ) = (if 0 < P.det then 1 else -1) * o.sign x b := by
    have he : b.toMatrix (b.reindex σ) = P := by
      ext i j
      change _ = (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) i (σ.symm j)
      rw [← b.toMatrix_self]
      simp only [Module.Basis.toMatrix_apply, Module.Basis.reindex_apply]
    rw [o.change x b (b.reindex σ), he]
  by_cases hp : 0 < P.det
  · exact ⟨-1, fun x b => by rw [changeSign, ite_eq_left hp]; simp⟩
  · exact ⟨1, fun x b => by rw [changeSign, ite_eq_right hp]; simp⟩

open Geometry Surgery Set JointTopology.HandleData
open scoped Topology
variable {M : Space} {q r : ℕ} {T : Datum M q r} {Gm : Germs T}

/-- The disk with constant angular parameter has the specified rim and
meets the old exterior only over the footprint. -/
theorem faceDisk (P : Presentation T Gm) (z : S r) :
    let f := fun v : D q => P.level (insertFace T (v,z))
    Topology.IsEmbedding f ∧
    (∀ x, f (edge x) = P.level (keep T (lip T (x,z)))) ∧
    ∀ w : exterior T, w.val ∉ range T.a → P.level (keep T w) ∉ range f := by
  classical
  intro f
  let left := Function.extend T.a (fun a => edge a.1) (fun _ => center q)
  let π : Outgoing T → D q :=
    Quot.lift (Sum.elim (fun w : exterior T => left w.val) Prod.fst) (by
      rintro _ _ ⟨u,rfl,rfl⟩
      change left (T.a (u.1,edge u.2)) = edge u.1
      exact T.embedding.injective.extend_apply _ _ _)
  have : CompactSpace (D q) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (q+1)) 1
  have hc : Continuous (insertFace T) := continuous_quot_mk.comp continuous_inr
  have hf : Continuous f :=
    P.level.continuous.comp (hc.comp (continuous_id.prodMk continuous_const))
  refine ⟨(hf.isClosedEmbedding ?_).isEmbedding, ?_, ?_⟩
  · intro a b h
    exact congrArg π (P.level.injective h)
  · intro x
    exact congrArg P.level (Quot.sound ⟨(x,z),rfl,rfl⟩).symm
  · intro w hw
    let old : Outgoing T → Prop :=
      Quot.lift (Sum.elim (fun u : exterior T => u.val ∈ range T.a) (fun _ => True)) (by
        rintro _ _ ⟨u,rfl,rfl⟩
        exact propext ⟨fun _ => trivial,fun _ => ⟨_,rfl⟩⟩)
    rintro ⟨v,h⟩
    exact hw (Eq.mp (congrArg old (P.level.injective h)) trivial)

/-- A sufficiently narrow positive collar avoids every protected closed
set and the entire original footprint, uniformly over both spheres. -/
theorem outerCollar (L : Germs T) (K : Set M) (hk : IsClosed K)
    (hd : Disjoint K (range T.a)) :
    ∃ b : ℝ, 0 < b ∧ b < L.width ∧
      ∀ (u : RingFace q r) (s : Ioo (-L.width) L.width), 0 < s.val → s.val ≤ b →
        L.radial (u,s) ∉ K ∪ range T.a := by
  have : CompactSpace (D r) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (r+1)) 1
  let inner : Set (Foot q r) := {a | ‖a.2.val‖ ≤ 1 - L.width}
  have hi : IsClosed inner := isClosed_le
    (continuous_snd.subtype_val.norm) continuous_const
  have hc := hk.union (hi.isCompact.image T.embedding.continuous).isClosed
  have hw := L.small.1
  let zero : Ioo (-L.width) L.width := ⟨0,neg_lt_zero.mpr hw,hw⟩
  have hp : univ ×ˢ {zero} ⊆ L.radial ⁻¹' (K ∪ T.a '' inner)ᶜ := by
    rintro ⟨u,t⟩ ⟨_,ht⟩
    change t = zero at ht
    subst t
    change L.radial (u,zero) ∉ K ∪ T.a '' inner
    rw [L.agrees (u,zero) (edge u.2) (by simp [edge,zero])]
    rintro (h|⟨a,ha,e⟩)
    · exact Set.disjoint_left.mp hd h ⟨_,rfl⟩
    · have e' := T.embedding.injective e
      subst a
      change ‖u.2.val‖ ≤ 1 - L.width at ha
      linarith [mem_sphere_zero_iff_norm.mp u.2.property]
  obtain ⟨U,W,_,ho,hu,hz,huw⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (hc.isOpen_compl.preimage L.patch.1.continuous) hp
  obtain ⟨δ,hδ,hW⟩ := Metric.isOpen_iff.mp ho zero (hz (mem_singleton _))
  refine ⟨min δ L.width / 2, by positivity, by linarith [min_le_right δ L.width], ?_⟩
  intro u s hs hb
  have hsw : s ∈ W := by
    apply hW
    change dist s.val (0 : ℝ) < δ
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    linarith [min_le_left δ L.width]
  have avoid : L.radial (u,s) ∉ K ∪ T.a '' inner :=
    huw ⟨hu (mem_univ u),hsw⟩
  rintro (h|⟨⟨x,y⟩,e⟩)
  · exact avoid (.inl h)
  have hy : 1 - L.width < ‖y.val‖ :=
    lt_of_not_ge fun h => avoid (.inr ⟨(x,y),h,e⟩)
  have hpos : 0 < ‖y.val‖ := by linarith [L.small.2]
  let v : S r := ⟨‖y.val‖⁻¹ • y.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne'])⟩
  let t : Ioo (-L.width) L.width := ⟨‖y.val‖-1,by constructor <;> linarith [y.property]⟩
  have a : L.radial ((x,v),t) = T.a (x,y) := by
    apply L.agrees
    simp [t,v,show 1+(‖y.val‖-1) = ‖y.val‖ by ring,smul_inv_smul₀ hpos.ne']
  have et : t = s := congrArg Prod.snd (L.patch.1.injective (a.trans e))
  rw [← et] at hs
  change 0 < ‖y.val‖-1 at hs
  linarith [y.property]

open private compactDisk from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandArcs

/-- Gluing an outer annulus to an embedded closed disk. -/
theorem capAnnulus {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (f : D q → Y) (a : S q × unitInterval → Y)
    (hf : Topology.IsEmbedding f) (ha : Topology.IsEmbedding a)
    (rim : ∀ x, a (x,0) = f (edge x))
    (outside : ∀ x (t : unitInterval), 0 < t.val → a (x,t) ∉ range f) :
    ∃ d : D q → Y, Topology.IsEmbedding d ∧
      (∀ x, d (edge x) = a (x,1)) ∧ range d = range f ∪ range a := by
  let _ := compactDisk q
  let i : D q → D q := fun x => ⟨(2:ℝ)⁻¹ • x.val,by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
    linarith [x.property]⟩
  let j : S q × unitInterval → D q := fun z => ⟨((1+z.2.val)/2) • z.1.val,by
    rw [norm_smul,Real.norm_of_nonneg (by linarith [z.2.property.1] : 0 ≤ (1+z.2.val)/2),
      mem_sphere_zero_iff_norm.mp z.1.property]
    linarith [z.2.property.2]⟩
  have nj (z : S q × unitInterval) : ‖(j z).val‖ = (1+z.2.val)/2 := by
    simp only [j,norm_smul,Real.norm_of_nonneg
      (by linarith [z.2.property.1] : 0 ≤ (1+z.2.val)/2),
      mem_sphere_zero_iff_norm.mp z.1.property,mul_one]
  have ii : Function.Injective i := by
    intro x y e
    exact Subtype.ext (smul_right_injective _ (by norm_num : (2:ℝ)⁻¹ ≠ 0)
      (congrArg Subtype.val e))
  have ij : Function.Injective j := by
    rintro ⟨x,t⟩ ⟨y,u⟩ e
    have eq := (nj (x,t)).symm.trans ((congrArg (fun z : D q => ‖z.val‖) e).trans (nj (y,u)))
    have he : t = u := Subtype.ext (by dsimp at eq; linarith)
    subst u
    exact Prod.ext (Subtype.ext (smul_right_injective _
      (by linarith [t.property.1] : (1+t.val)/2 ≠ 0) (congrArg Subtype.val e))) rfl
  have ji (x : S q) : j (x,0) = i (edge x) := by
    apply Subtype.ext
    norm_num [i,j,edge,div_eq_mul_inv]
  let p := Sum.elim i j
  let g := Sum.elim f a
  have hc : Continuous p := Continuous.sumElim (by unfold i; fun_prop) (by unfold j; fun_prop)
  have hs : Function.Surjective p := by
    intro v
    by_cases h : ‖v.val‖ ≤ 1/2
    · let w : D q := ⟨(2:ℝ) • v.val,by rw [norm_smul]; norm_num; linarith⟩
      exact ⟨.inl w,Subtype.ext (inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0) v.val)⟩
    · have hv : 0 < ‖v.val‖ := by linarith
      let t : unitInterval := ⟨2 * ‖v.val‖ - 1,by constructor <;> linarith [v.property]⟩
      let x : S q := ⟨‖v.val‖⁻¹ • v.val,mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne'])⟩
      refine ⟨.inr (x,t),Subtype.ext ?_⟩
      change ((1+t.val)/2) • x.val = v.val
      rw [show (1+t.val)/2 = ‖v.val‖ by unfold t; dsimp; ring]
      exact smul_inv_smul₀ hv.ne' _
  have cross (v : D q) (x : S q) (t : unitInterval) :
      i v = j (x,t) ↔ f v = a (x,t) := by
    by_cases ht : t = 0
    · subst t
      rw [ji,rim,ii.eq_iff,hf.injective.eq_iff]
    have ht' : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => ht (Subtype.ext e.symm))
    refine iff_of_false (fun e => ?_) (fun e => outside x t ht' ⟨v,e⟩)
    have hh := nj (x,t)
    rw [← e] at hh
    change ‖(2:ℝ)⁻¹ • v.val‖ = (1+t.val)/2 at hh
    rw [norm_smul] at hh
    norm_num at hh
    linarith [v.property]
  have eq (x y) : p x = p y ↔ g x = g y := by
    rcases x with v|⟨x,t⟩ <;> rcases y with w|⟨y,u⟩
    · exact ii.eq_iff.trans hf.injective.eq_iff.symm
    · exact cross v y u
    · exact eq_comm.trans ((cross w x t).trans eq_comm)
    · exact ij.eq_iff.trans ha.injective.eq_iff.symm
  let d := Function.extend p g f
  have he : d ∘ p = g := funext (Function.FactorsThrough.extend_apply
    (show g.FactorsThrough p from fun x y => (eq x y).mp) f)
  have cd : Continuous d := by
    rw [(hc.isClosedMap.isQuotientMap hc hs).continuous_iff,he]
    exact hf.continuous.sumElim ha.continuous
  refine ⟨d,(cd.isClosedEmbedding ?_).isEmbedding,?_,?_⟩
  · intro v w
    obtain ⟨x,rfl⟩ := hs v
    obtain ⟨y,rfl⟩ := hs w
    rw [← Function.comp_apply (f := d) (g := p),← Function.comp_apply (f := d) (g := p),he]
    exact (eq x y).mpr
  · intro x
    have h : edge x = p (.inr (x,1)) := by
      change edge x = j (x,1)
      apply Subtype.ext
      norm_num [j,edge]
    rw [h]
    exact congrFun he (.inr (x,1))
  · rw [← hs.range_comp d, he]
    exact Set.Sum.elim_range f a

private lemma keep_inj (T : Datum M q r) : Function.Injective (keep T) := by
  let label (w : exterior T) : Outgoing T → Prop :=
    Quot.lift (Sum.elim (fun v => w = v)
      (fun b => ∃ u : RingFace q r, w = lip T u ∧ b = (edge u.1,u.2))) (by
        rintro _ _ ⟨u,rfl,rfl⟩
        apply propext
        exact ⟨fun e => ⟨u,e,rfl⟩,by
          rintro ⟨v,hv,he⟩
          have huv : u = v := Prod.ext (Subtype.ext
            (congrArg (fun t : D q × S r => t.1.val) he)) (congrArg (fun t : D q × S r => t.2) he)
          exact huv.symm ▸ hv⟩)
  intro u v h
  exact Eq.mp (congrArg (label u) h) (show u = u from rfl)

/-- The parallel sphere in the old level bounds in the new one.
The cap and its annulus avoid the specified closed set throughout. -/
theorem parallelDisk (L : Germs T) (P : Presentation T L)
    (K : Set M) (hk : IsClosed K) (hd : Disjoint K (range T.a)) :
    ∃ b : Ioo (-L.width) L.width, 0 < b.val ∧
      ∀ z : S r, ∃ (a : S q → exterior T) (d : D q → P.N),
        Topology.IsEmbedding (fun x => (a x).val) ∧ Topology.IsEmbedding d ∧
        (∀ x, (a x).val = L.radial ((x,z),b) ∧ (a x).val ∉ K ∪ range T.a ∧
          d (edge x) = P.level (keep T (a x))) ∧
        ∀ w : exterior T, w.val ∈ K → P.level (keep T w) ∉ range d := by
  obtain ⟨b,hb,hw,hout⟩ := outerCollar L K hk hd
  let B : Ioo (-L.width) L.width := ⟨b,by constructor <;> linarith⟩
  refine ⟨B,hb,?_⟩
  intro z
  let u : unitInterval → Ioo (-L.width) L.width := fun t => ⟨b*t.val,by
    constructor <;> nlinarith [t.property.1,t.property.2]⟩
  have u1 : u 1 = B := Subtype.ext (mul_one _)
  have pos (t : unitInterval) (ht : 0 < t.val) (x : S q) :
      L.radial ((x,z),u t) ∉ K ∪ range T.a :=
    hout _ _ (mul_pos hb ht) (mul_le_of_le_one_right hb.le t.property.2)
  have rim (x : S q) : L.radial ((x,z),u 0) = T.a (x,edge z) :=
    L.agrees _ _ (by simp [u,edge])
  let c : S q × unitInterval → exterior T := fun w => ⟨L.radial ((w.1,z),u w.2), by
    rcases w.2.property.1.eq_or_lt with h|h
    · have e : w.2 = 0 := Subtype.ext h.symm
      rw [e,rim]
      exact (lip T (w.1,z)).property
    · rintro ⟨v,_,e⟩
      exact pos _ h _ (.inr ⟨v,e⟩)⟩
  have cc : Continuous c := by
    apply Continuous.subtype_mk
    exact L.patch.1.continuous.comp (show Continuous
      (fun w : S q × unitInterval => ((w.1,z),u w.2)) by unfold u; fun_prop)
  have ic : Function.Injective c := by
    rintro ⟨x,t⟩ ⟨y,s⟩ h
    have e : ((x,z),u t) = ((y,z),u s) := L.patch.1.injective (congrArg Subtype.val h)
    exact Prod.ext (congrArg (fun w => w.1.1) e) (Subtype.ext
      (mul_left_cancel₀ hb.ne' (congrArg (fun w => w.2.val) e)))
  let a := fun w => P.level (keep T (c w))
  have ca : Continuous a := P.level.continuous.comp
    ((show Continuous (keep T) from continuous_quot_mk.comp continuous_inl).comp cc)
  have ia := (ca.isClosedEmbedding
    (P.level.injective.comp ((keep_inj T).comp ic))).isEmbedding
  obtain ⟨hf,hr,ho⟩ := faceDisk P z
  obtain ⟨d,hd',he,hu⟩ := capAnnulus _ a hf ia (by
    intro x
    refine Eq.trans ?_ (hr x).symm
    exact congrArg (fun w => P.level (keep T w)) (Subtype.ext (rim x)))
    (fun x t ht => ho (c (x,t)) (fun h => pos t ht x (.inr h)))
  have emb : Topology.IsEmbedding (fun x : S q => (c (x,1)).val) :=
    ((continuous_subtype_val.comp (cc.comp (continuous_id.prodMk continuous_const))).isClosedEmbedding
      (fun _ _ h => congrArg Prod.fst (ic (Subtype.ext h)))).isEmbedding
  refine ⟨fun x => c (x,1), d, emb,hd',fun x => ⟨?_,pos 1 (by norm_num) x,he x⟩,?_⟩
  · exact congrArg (fun v => L.radial ((x,z),v)) u1
  intro w h
  rw [hu]
  rintro (h'|⟨⟨x,t⟩,e⟩)
  · exact ho w (Set.disjoint_left.mp hd h) h'
  · have hw' : c (x,t) = w := keep_inj T (P.level.injective e)
    rw [← hw'] at h
    change L.radial ((x,z),u t) ∈ K at h
    rcases t.property.1.eq_or_lt with ht|ht
    · rw [show t = 0 from Subtype.ext ht.symm,rim] at h
      exact Set.disjoint_left.mp hd h ⟨_,rfl⟩
    · exact pos t ht x (.inl h)

open CategoryTheory JointTopology.DiskCopies JointTopology.Surgery.SDeckAction.Spec
set_option backward.isDefEq.respectTransparency false

/-- Moving the sphere along any homotopy in the level fixes its class
when the initial lift is continued along that same homotopy. -/
theorem liftMotion {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {p : E → Y} (hp : regularCover p) {V A : Set Y}
    (f : C(M,Y)) (hf : range f ⊆ V)
    (F : C(unitInterval × S q,M)) (a : spherePair q ⟶ liftedPair p V A)
    (ha : ∀ x : S q, p (a.map x).val = f (F (0,x))) :
    ∃ (b : spherePair q ⟶ liftedPair p V A) (l : C(S q × unitInterval,E)),
      (∀ x t, p (l (x,t)) = f (F (t,x))) ∧
      (∀ x, l (x,0) = (a.map x).val ∧ l (x,1) = (b.map x).val) ∧
      pushH q b = pushH q a := by
  let m : C(S q,E) := ⟨fun x => (a.map x).val,
    continuous_subtype_val.comp a.map.hom.continuous⟩
  let H : C(S q × unitInterval,Y) :=
    ⟨fun v => f (F (v.2,v.1)),f.continuous.comp (F.continuous.comp continuous_swap)⟩
  obtain ⟨l,⟨hl,h0⟩,_⟩ := JointTopology.Homotopy.HCover.homotopyLifting E Y
    (S q) p hp.1 H m ha
  let L : C(S q × unitInterval,fullLift p V) := ⟨fun v =>
    ⟨l v,show p (l v) ∈ V from (hl v).symm ▸ hf ⟨_,rfl⟩⟩,l.continuous.subtype_mk _⟩
  let b : spherePair q ⟶ liftedPair p V A :=
    ⟨TopCat.ofHom ⟨fun x => L (x,1),L.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      fun _ h => False.elim h⟩
  let h : P202Specs.PrismHomotopy.PairHomotopy a b :=
    ⟨⟨⟨fun v => L (v.2,v.1),L.continuous.comp continuous_swap⟩,
      fun x => Subtype.ext (h0 x),fun _ => rfl⟩,fun _ x => False.elim x.property⟩
  exact ⟨b,l,fun x t => hl (x,t),fun x => ⟨h0 x,rfl⟩,
    (JointTopology.Singular.relativeHomology_conditional ℤ ℤ h _).1.symm⟩

/-- Through the normal disk to the rim, then along the positive radial germ. -/
theorem parallelMotion (L : Germs T) (z : S r) (b : Ioo (-L.width) L.width)
    (hb : 0 < b.val) :
    ∃ F : C(unitInterval × S q,M), (∀ x, F (0,x) = core T x) ∧
      ∀ x, F (1,x) = L.radial ((x,z),b) := by
  let ray : unitInterval → D r := fun t => ⟨t.val • z.val,by
    rw [norm_smul,Real.norm_of_nonneg t.property.1,mem_sphere_zero_iff_norm.mp z.property,
      mul_one]
    exact t.property.2⟩
  let u : unitInterval → Ioo (-L.width) L.width := fun t =>
    ⟨b.val*t.val,by constructor <;> nlinarith [t.property.1,t.property.2,L.small.1,b.property.2]⟩
  let start : C(S q,M) := ⟨core T,T.embedding.continuous.comp
    (continuous_id.prodMk continuous_const)⟩
  let mid : C(S q,M) := ⟨fun x => T.a (x,edge z),T.embedding.continuous.comp
    (continuous_id.prodMk continuous_const)⟩
  let fin : C(S q,M) := ⟨fun x => L.radial ((x,z),b),L.patch.1.continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)⟩
  let h : start.Homotopy mid :=
    ⟨⟨fun v => T.a (v.2,ray v.1),T.embedding.continuous.comp
      (continuous_snd.prodMk (by unfold ray; fun_prop))⟩,
      fun x => congrArg (fun t => T.a (x,t)) (show ray 0 = center r by
        apply Subtype.ext; simp [ray,Surgery.center]),
      fun x => congrArg (fun t => T.a (x,t)) (show ray 1 = edge z by
        apply Subtype.ext; simp [ray,edge])⟩
  let k : mid.Homotopy fin :=
    ⟨⟨fun v => L.radial ((v.2,z),u v.1),L.patch.1.continuous.comp
      ((continuous_snd.prodMk continuous_const).prodMk (by unfold u; fun_prop))⟩,
      fun x => L.agrees ((x,z),u 0) (edge z) (by simp [u,edge]),
      fun x => congrArg (fun t => L.radial ((x,z),t))
        (show u 1 = b from Subtype.ext (mul_one _))⟩
  exact ⟨(h.trans k).toContinuousMap,(h.trans k).apply_zero,(h.trans k).apply_one⟩

theorem liftedParallel (L : Germs T) (z : S r) (b : Ioo (-L.width) L.width)
    (hb : 0 < b.val) {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {p : E → Y} (hp : regularCover p) {V A : Set Y}
    (f : C(M,Y)) (hf : range f ⊆ V) (a : spherePair q ⟶ liftedPair p V A)
    (ha : ∀ x : S q, p (a.map x).val = f (core T x)) :
    ∃ c : spherePair q ⟶ liftedPair p V A, pushH q c = pushH q a ∧
      ∀ x : S q, p (c.map x).val = f (L.radial ((x,z),b)) := by
  obtain ⟨F,h0,h1⟩ := parallelMotion L z b hb
  obtain ⟨c,l,hl,he,hc⟩ := liftMotion hp f hf F a
    (fun x => (ha x).trans (congrArg f (h0 x).symm))
  refine ⟨c,hc,fun x => ?_⟩
  rw [← (he x).2,hl,h1]

section Corridors
open JetSpec PositionSpec Filter
open scoped Manifold ContDiff

open private stillTime smallVariation from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandArcs

/-- Relative simultaneous embedding of a finite family of smooth arcs
(or disks). The fixed collars may meet the sheets. Only the other points
are required to avoid them. The entire homotopy obeys open graph control. -/
theorem embedFamily {n d : ℕ} (P : Fin n → Space) [∀ i, CompactSpace (P i)]
    (f : ∀ i, P i → M) (C : ∀ i, Set (P i)) (O : ∀ i, Set (P i × M))
    (s : Fin d → Stratum M)
    (hf : ∀ i, GEO12.Smooth (P i) M (f i))
    (inside : ∀ i x, f i x ∈ M.model.interior M)
    (cl : ∀ i, IsClosed (C i)) (bd : ∀ i, (P i).model.boundary (P i) ⊆ C i)
    (ho : ∀ i, IsOpen (O i)) (graph : ∀ i x, (x,f i x) ∈ O i)
    (dim : ∀ i, 2 * (P i).dim < M.dim)
    (low : ∀ i j, (P i).dim + (s j).domain.dim < M.dim)
    (rank : ∀ i x, x ∈ C i → Function.Injective (mfderiv (P i).model M.model (f i) x))
    (inj : InjOn (fun z : Σ i, P i => f z.1 z.2) {z | z.2 ∈ C z.1}) :
    ∃ H : ∀ i, unitInterval × P i → M,
      (∀ i, Deformation (P i) M (f i) (C i) (O i) (H i)) ∧
      (∀ i, GEO12.Embedding (P i) M (fun x => H i (1,x))) ∧
      Function.Injective (fun z : Σ i, P i => H z.1 (1,z.2)) ∧
      ∀ i x, x ∉ C i → ∀ j, H i (1,x) ∉ range (s j).incl := by
  let F : MapsAt P M false := fun i z => f i z.2
  let K : Fixed P false := fun i => Prod.snd ⁻¹' C i
  have af : Admissible F := by
    intro i
    exact ⟨((hf i).comp contMDiff_snd).contMDiffOn,fun _ _ => ⟨hf i,inside i⟩⟩
  have rel : Relative K := by
    intro i
    refine ⟨(cl i).preimage continuous_snd,?_⟩
    intro t _ x h
    rcases h with h|h
    · exact bd i h
    · simp [stillTime] at h
  obtain ⟨H,h0,sm,hstat,freq⟩ := MultiJet.perturbation n P M false F K af rel 2 d s
  have cont (i) : Continuous (fun p : ℝ × P i => H p.1 i (0,p.2)) := by
    have h := (sm i).continuousOn
    rw [stillTime,univ_prod_univ,univ_prod_univ,continuousOn_univ] at h
    exact h.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have ev := smallVariation H O ho cont (by rw [h0]; exact graph)
  obtain ⟨a,⟨hg,hs⟩,ha⟩ := (freq.and_eventually (ev.filter_mono nhdsWithin_le_nhds)).exists
  have tm : (0 : Time false) ∈ cube false := stillTime.symm ▸ mem_univ _
  obtain ⟨ad,fix⟩ := hstat a
  obtain ⟨emb,one⟩ := MultiJet.embedding n P M (H a) K ad hg dim (by
    intro i x hx
    rw [show spatial (H a) 0 i x = spatial F 0 i x from ((fix i).2 0 tm x hx).1]
    exact rank i x hx) (by
      intro u hu v hv h
      exact inj hu hv (((fix u.1).1 hu).symm.trans (h.trans ((fix v.1).1 hv))))
  let J := fun i (z : unitInterval × P i) => H (a*z.1.val) i (0,z.2)
  have j1 (i) (x : P i) : J i (1,x) = H a i (0,x) := by simp [J]
  refine ⟨J,?_,?_,?_,?_⟩
  · intro i
    refine ⟨(cont i).comp ((continuous_const.mul continuous_fst.subtype_val).prodMk
      continuous_snd),?_,?_,ha i⟩
    · intro x
      simp [J,h0,F]
    · intro t x hx
      exact ((hstat (a*t.val)).2 i).1 (show (0,x) ∈ K i from hx)
  · intro i
    simp_rw [j1]
    exact emb i
  · simp_rw [j1]
    exact one
  · intro i x hx j
    rw [j1]
    rintro ⟨y,hy⟩
    let B := (mfderiv (s j).domain.model M.model (s j).incl y).toLinearMap
    apply MultiJet.pair_obstruction (X := P i) (Y := (s j).domain) (M := M)
      (spatial (H a) 0 i x) B (low i j)
    intro w
    obtain ⟨u,v,l,e⟩ := hs i 0 tm x hx j y hy.symm w
    have hz : u = 0 := funext fun i => Fin.elim0 i
    refine ⟨v,-l,?_⟩
    rw [map_neg,sub_neg_eq_add]
    unfold velocity at e
    rw [hz,map_zero] at e
    simp only [id_eq,zero_add] at e
    exact e

open private append from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition

abbrev segment : Space := BandArcSpec.segment BandArcs.standard
local instance : ChartedSpace BandArcSpec.Half unitInterval := BandArcSpec.chartsI

/-- Smooth and embed given continuous paths. A closed endpoint collar
is retained inside the region where the input paths are already smooth. -/
theorem disjointArcs {n d : ℕ} {a b : Fin n → M} (closed : ClosedSpace M)
    (dim : 5 ≤ M.dim) (γ : ∀ i, Path (a i) (b i))
    (C : Fin n → Set unitInterval) (V : Fin n → Set M) (s : Fin d → Stratum M)
    (cl : ∀ i, IsClosed (C i)) (ends : ∀ i, ({0,1} : Set unitInterval) ⊆ C i)
    (op : ∀ i, IsOpen (V i)) (inV : ∀ i, range (γ i) ⊆ V i)
    (sm : ∀ i, ∃ U, IsOpen U ∧ C i ⊆ U ∧
      ContMDiffOn segment.model M.model ∞ (γ i : segment → M) U)
    (low : ∀ j, (s j).domain.dim + 2 ≤ M.dim)
    (rank : ∀ i x, x ∈ C i → Function.Injective
      (mfderiv segment.model M.model (γ i : segment → M) x))
    (inj : InjOn (fun z : Σ _ : Fin n, segment => γ z.1 z.2) {z | z.2 ∈ C z.1}) :
    ∃ δ : ∀ i, Path (a i) (b i),
      (∀ i, (δ i).Homotopic (γ i) ∧ EqOn (δ i) (γ i) (C i) ∧
        range (δ i) ⊆ V i ∧ GEO12.Embedding segment M (δ i)) ∧
      Function.Injective (fun z : Σ _ : Fin n, segment => δ z.1 z.2) ∧
      ∀ i x, x ∉ C i → ∀ j, δ i x ∉ range (s j).incl := by
  let _ : CompactSpace segment := inferInstanceAs (CompactSpace unitInterval)
  let O (i : Fin n) : Set (segment × M) := Prod.snd ⁻¹' V i
  have ho (i) : IsOpen (O i) := (op i).preimage continuous_snd
  have smooth (i) : ∃ H, Deformation segment M (γ i) (C i) (O i) H ∧
      GEO12.Smooth segment M (fun x => H (1,x)) ∧
      ∀ x ∈ C i, (fun y => H (1,y)) =ᶠ[𝓝 x] (γ i : segment → M) := by
    obtain ⟨U,ou,cu,du⟩ := sm i
    obtain ⟨W,ow,cw,wu⟩ := normal_exists_closure_subset (cl i) ou cu
    obtain ⟨H,h,dh⟩ := Position.smoothing segment M (γ i) (closure W) (O i)
      (γ i).continuous isClosed_closure ⟨U,ou,wu,du⟩ (ho i) (fun x => inV i ⟨x,rfl⟩)
    exact ⟨H,⟨h.1,h.2.1,fun t x hx => h.2.2.1 t x (subset_closure (cw hx)),h.2.2.2⟩,
      dh,fun x hx => eventuallyEq_of_mem (ow.mem_nhds (cw hx))
        (fun y hy => h.2.2.1 1 y (subset_closure hy))⟩
  choose H h dh eq using smooth
  let f := fun i (x : segment) => H i (1,x)
  have agree (i x) (hx : x ∈ C i) : f i x = γ i x := (eq i x hx).eq_of_nhds
  obtain ⟨J,j,emb,one,miss⟩ := embedFamily (fun _ : Fin n => segment) f C O s dh
    (fun i x => (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
      (by change f i x ∉ M.model.boundary M; rw [closed.2]; simp)) cl
    (fun i => (BandArcs.segmentBoundary BandArcs.standard).trans (ends i)) ho
    (fun i => (h i).2.2.2 1) (fun _ => by change 2 * 1 < M.dim; omega)
    (fun _ j => by change 1 + _ < M.dim; have := low j; omega)
    (by
      intro i x hx
      have e : f i =ᶠ[𝓝 x] (γ i : segment → M) := eq i x hx
      rw [e.mfderiv_eq]
      exact rank i x hx)
    (fun u hu v hv e => inj hu hv ((agree u.1 u.2 hu).symm.trans
      (e.trans (agree v.1 v.2 hv))))
  choose G g last _ using fun i => append (h i) (j i)
  have fixed (i) (x : unitInterval) (hx : x ∈ C i) :
      J i (1,x) = γ i x := (last i x).symm.trans ((g i).2.2.1 1 x hx)
  let δ : ∀ i, Path (a i) (b i) := fun i =>
    ⟨⟨fun x => J i (1,x),(j i).1.comp (continuous_const.prodMk continuous_id)⟩,
      (fixed i 0 (ends i (.inl rfl))).trans (γ i).source,
      (fixed i 1 (ends i (.inr rfl))).trans (γ i).target⟩
  refine ⟨δ,fun i => ⟨?_,fun _ hx => fixed i _ hx,?_,emb i⟩,one,miss⟩
  · exact Path.Homotopic.symm ⟨⟨⟨⟨G i,(g i).1⟩,(g i).2.1,last i⟩,
      fun t x hx => (g i).2.2.1 t x (ends i hx)⟩⟩
  · exact range_subset_iff.mpr (fun x => (j i).2.2.2 1 x)

end Corridors

section RadialPush
variable {a b : M}

/-- Patch a path deformation to the identity across a closed overlap. -/
private theorem patchPath (γ : Path a b) (A B : Set unitInterval)
    (ha : IsClosed A) (hb : IsClosed B) (cov : A ∪ B = univ)
    (ends : ({0,1} : Set unitInterval) ⊆ B)
    (u : unitInterval × A → M) (cu : Continuous u)
    (start : ∀ x : A, u (0,x) = γ x)
    (matchB : ∀ t (x : A), x.val ∈ B → u (t,x) = γ x) :
    ∃ δ : Path a b, γ.Homotopic δ ∧ EqOn δ γ B ∧ ∀ x : A, δ x = u (1,x) := by
  classical
  let H : unitInterval × unitInterval → M := fun z =>
    if h : z.2 ∈ A then u (z.1,⟨z.2,h⟩) else γ z.2
  have onA (t) (x : A) : H (t,x.val) = u (t,x) := by simp [H,x.property]
  have onB (t x) (hx : x ∈ B) : H (t,x) = γ x := by
    by_cases h : x ∈ A
    · exact (onA t ⟨x,h⟩).trans (matchB t _ hx)
    · simp [H,h]
  have ch : Continuous H := by
    let S : Set (unitInterval × unitInterval) := Prod.snd ⁻¹' A
    let R : Set (unitInterval × unitInterval) := Prod.snd ⁻¹' B
    have cs : ContinuousOn H S := by
      rw [continuousOn_iff_continuous_domRestrict]
      let v : S → unitInterval × A := fun z => (z.val.1,⟨z.val.2,z.property⟩)
      exact (cu.comp (show Continuous v from
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))).congr
        (fun z => (onA z.val.1 ⟨z.val.2,z.property⟩).symm)
    have cr : ContinuousOn H R :=
      (γ.continuous.comp continuous_snd).continuousOn.congr (fun z hz => onB _ _ hz)
    have eq : S ∪ R = univ := by rw [show S ∪ R = Prod.snd ⁻¹' (A ∪ B) by rfl,cov,preimage_univ]
    rw [← continuousOn_univ,← eq]
    exact cs.union_of_isClosed cr (ha.preimage continuous_snd) (hb.preimage continuous_snd)
  let δ : Path a b := ⟨⟨fun x => H (1,x),ch.comp (continuous_const.prodMk continuous_id)⟩,
    (onB 1 0 (ends (.inl rfl))).trans γ.source,
    (onB 1 1 (ends (.inr rfl))).trans γ.target⟩
  refine ⟨δ,⟨⟨⟨⟨H,ch⟩,?_,fun _ => rfl⟩,fun t x hx => onB t x (ends hx)⟩⟩,
    fun _ h => onB 1 _ h,onA 1⟩
  intro x
  rcases (show x ∈ A ∪ B by rw [cov]; trivial) with h|h
  · exact (onA 0 ⟨x,h⟩).trans (start _)
  · exact onB 0 x h

private theorem pathCoords {Z : Type} [TopologicalSpace Z] (γ : Path a b)
    (j : Z → M) (hj : Topology.IsEmbedding j) :
    ∃ u : (γ ⁻¹' range j : Set unitInterval) → Z, Continuous u ∧ ∀ x, j (u x) = γ x.val := by
  choose u hu using (fun x : (γ ⁻¹' range j : Set unitInterval) =>
    (show ∃ v, j v = γ x.val from x.property))
  exact ⟨u,hj.continuous_iff.mpr ((γ.continuous.comp continuous_subtype_val).congr
    (fun x => (hu x).symm)),hu⟩

private lemma lipCoordinate (L : Germs T) (u : RingFace q r)
    (t : Ioo (-L.width) L.width) (ht : t.val = 0) :
    L.radial (u,t) = T.a (u.1,edge u.2) :=
  L.agrees (u,t) _ (by simp [edge,ht])

private lemma nonnegativeCoordinate (L : Germs T) (u : RingFace q r)
    (t : Ioo (-L.width) L.width) (he : L.radial (u,t) ∈ exterior T) :
    0 ≤ t.val := by
  by_contra! ht
  have h : ‖(1+t.val) • u.2.val‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith [L.small.2,t.property.1] : 0 ≤ 1+t.val),
      mem_sphere_zero_iff_norm.mp u.2.property,mul_one]
    linarith
  let y : D r := ⟨_,h.le⟩
  exact he ⟨(u.1,y),h,(L.agrees (u,t) y rfl).symm⟩

/-- Move a path in the closed exterior strictly past the lip. Protect
any prescribed closed set away from the footprint, including the ends. -/
theorem pastRim (L : Germs T) (γ : Path a b) (K : Set M)
    (ck : IsClosed K) (dk : Disjoint K (range T.a)) (ka : a ∈ K) (kb : b ∈ K)
    (he : ∀ x, γ x ∈ exterior T) :
    ∃ δ : Path a b, γ.Homotopic δ ∧ EqOn δ γ (γ ⁻¹' K) ∧
      (∀ x, δ x ∉ range T.a) ∧ ∀ x, δ x = γ x ∨ δ x ∉ K := by
  obtain ⟨d,hd,hw,away⟩ := outerCollar L K ck dk
  let I := Ioo (-L.width) L.width
  let zero : I := ⟨0,by constructor <;> linarith⟩
  let D : I := ⟨d,by constructor <;> linarith⟩
  let J := Icc zero D
  have : CompactSpace J := by
    let incl : Icc (0:ℝ) d → I := fun t =>
      ⟨t.val,by constructor <;> linarith [t.property.1,t.property.2]⟩
    have hi : range incl = J := by
      ext t
      exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun h => ⟨⟨t.val,h⟩,rfl⟩⟩
    apply isCompact_iff_compactSpace.mp
    rw [← hi]
    exact isCompact_range (continuous_subtype_val.subtype_mk _)
  let W : Set (RingFace q r × I) := {v | v.2.val < d}
  let U := L.radial '' W
  have ou : IsOpen U := L.patch.1.isOpenMap _ (isOpen_lt continuous_snd.subtype_val continuous_const)
  let j : RingFace q r × J → M := fun z => L.radial (z.1,z.2.val)
  have cj : Continuous j :=
    L.patch.1.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)
  have ij : Topology.IsEmbedding j :=
    (cj.isClosedEmbedding (by
      intro x y h
      have e : (x.1,x.2.val) = (y.1,y.2.val) := L.patch.1.injective h
      exact Prod.ext (congrArg (fun w : RingFace q r × I => w.1) e) (Subtype.ext (congrArg (fun w : RingFace q r × I => w.2) e)))).isEmbedding
  let A := γ ⁻¹' range j
  let B := γ ⁻¹' Uᶜ
  have ca : IsClosed A := (isCompact_range cj).isClosed.preimage γ.continuous
  have cb : IsClosed B := ou.isClosed_compl.preimage γ.continuous
  have inA (x) (h : γ x ∈ U) : x ∈ A := by
    obtain ⟨⟨u,t⟩,ht,hu⟩ := h
    have ht0 := nonnegativeCoordinate L u t (hu.symm ▸ he x)
    exact ⟨(u,⟨t,ht0,(show t.val < d from ht).le⟩),hu⟩
  have cov : A ∪ B = univ := eq_univ_of_forall fun x =>
    or_iff_not_imp_right.mpr (fun h => inA x (not_not.mp h))
  have safe : γ ⁻¹' K ⊆ B := by
    intro x hx h
    obtain ⟨⟨u,t⟩,ht,hu⟩ := h
    have ht0 := nonnegativeCoordinate L u t (hu.symm ▸ he x)
    change γ x ∈ K at hx
    rw [← hu] at hx
    rcases ht0.eq_or_lt with e|e
    · rw [lipCoordinate L u t e.symm] at hx
      exact disjoint_left.mp dk hx ⟨_,rfl⟩
    · exact away u t e (show t.val < d from ht).le (.inl hx)
  have ends : ({0,1} : Set unitInterval) ⊆ B := by
    apply Subset.trans _ safe
    rintro x (rfl|h)
    · exact show γ 0 ∈ K by rwa [γ.source]
    · rw [mem_singleton_iff.mp h]
      exact show γ 1 ∈ K by rwa [γ.target]
  obtain ⟨v,cv,ev⟩ := pathCoords γ j ij
  let c (x : A) := (v x).2.val
  have bounds (x : A) : 0 ≤ (c x).val ∧ (c x).val ≤ d := (v x).2.property
  let r' (t : unitInterval) (x : A) : I :=
    ⟨max (d*t.val) (c x).val,by
      refine ⟨lt_max_of_lt_right (c x).property.1,max_lt ?_ (c x).property.2⟩
      exact lt_of_le_of_lt (mul_le_of_le_one_right hd.le t.property.2) hw⟩
  let u : unitInterval × A → M := fun z => L.radial ((v z.2).1,r' z.1 z.2)
  have cu : Continuous u := by
    apply L.patch.1.continuous.comp
    exact (cv.comp continuous_snd).fst.prodMk (((continuous_const.mul
      continuous_fst.subtype_val).max
        (cv.comp continuous_snd).snd.subtype_val.subtype_val).subtype_mk _)
  have same (t : unitInterval) (x : A) (h : d*t.val ≤ (c x).val) : u (t,x) = γ x :=
    (congrArg (fun s => L.radial ((v x).1,s))
      (show r' t x = c x from Subtype.ext (max_eq_right h))).trans (ev x)
  have overlap (t : unitInterval) (x : A) (hx : x.val ∈ B) : u (t,x) = γ x := by
    apply same
    exact le_trans (mul_le_of_le_one_right hd.le t.property.2) (le_of_not_gt
      (fun h => hx ⟨((v x).1,c x),h,ev x⟩))
  obtain ⟨δ,hδ,eq,atA⟩ := patchPath γ A B ca cb cov ends u cu
    (fun x => same 0 x (by simpa using (bounds x).1)) overlap
  have endA (x : A) : δ x ∉ K ∪ range T.a := by
    rw [atA]
    have e : r' 1 x = D := Subtype.ext (by
      change max (d*1) (c x).val = d
      rw [mul_one,max_eq_left (bounds x).2])
    unfold u
    dsimp only
    rw [e]
    exact away _ D hd le_rfl
  refine ⟨δ,hδ,eq.mono safe,?_,?_⟩
  · intro x
    rcases (show x ∈ A ∪ B by rw [cov]; trivial) with h|h
    · exact fun h' => endA ⟨x,h⟩ (.inr h')
    rw [eq h]
    rintro ⟨⟨p,y⟩,e⟩
    have hy : ‖y.val‖ = 1 := le_antisymm y.property
      (le_of_not_gt (fun h' => he x ⟨(p,y),h',e⟩))
    let z : S r := ⟨y.val,mem_sphere_zero_iff_norm.mpr hy⟩
    exact h ⟨((p,z),zero),hd,(lipCoordinate L (p,z) zero rfl).trans e⟩
  · intro x
    rcases (show x ∈ A ∪ B by rw [cov]; trivial) with h|h
    · exact .inr fun h' => endA ⟨x,h⟩ (.inl h')
    · exact .inl (eq h)

/-- A normal coordinate along a closed portion of a path admits a
nowhere-zero approximation. The approximating curve misses a small
translation vector by the strict dimension inequality. -/
private theorem nonvanishingApprox {A : Set unitInterval} (ca : IsClosed A)
    (hr : 1 ≤ r) (w : A → V (r+1)) (cw : Continuous w) :
    ∃ v : A → V (r+1), Continuous v ∧ ∀ x, v x ≠ 0 ∧ ‖v x - w x‖ < 1/2 := by
  let _ : TietzeExtension.{0,0} (V (r+1)) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin (r+1)) ℝ).toHomeomorph
  let emb : A → ℝ := fun x => x.val.val
  have he : Topology.IsClosedEmbedding emb :=
    isClosed_Icc.isClosedEmbedding_subtypeVal.comp ca.isClosedEmbedding_subtypeVal
  obtain ⟨W,hW⟩ := ContinuousMap.exists_extension' he (⟨w,cw⟩ : C(A,V (r+1)))
  obtain ⟨g,dg,near,_⟩ := W.continuous.exists_contDiff_approx 1
    (continuous_const (y := (1:ℝ)/4)) (fun _ => by norm_num)
  have dense := (dg.differentiable (by simp)).dense_compl_range_of_finrank_lt_finrank
    (by simp only [Module.finrank_self,V,finrank_euclideanSpace_fin]; omega)
  obtain ⟨y,small,hy⟩ := Metric.dense_iff.mp dense 0 (1/4) (by norm_num)
  refine ⟨fun x => g (emb x) - y,(dg.continuous.comp he.continuous).sub continuous_const,
    fun x => ⟨fun e => hy ⟨emb x,sub_eq_zero.mp e⟩,?_⟩⟩
  have h := near (emb x)
  rw [show W (emb x) = w x from congrFun hW x,dist_eq_norm] at h
  rw [Metric.mem_ball,dist_zero_right] at small
  rw [sub_right_comm]
  linarith [norm_sub_le (g (emb x) - w x) y]

/-- Fill the angular coordinate from the rim, without changing its
values where the original coordinate already has unit norm. -/
theorem angularExtension {A : Set unitInterval} (ca : IsClosed A)
    (hr : 1 ≤ r) (w : A → V (r+1)) (cw : Continuous w) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ∃ z : A → S r, Continuous z ∧ ∀ x, ‖w x‖ = 1 → (z x).val = w x := by
  obtain ⟨v,cv,hv⟩ := nonvanishingApprox ca hr w cw
  let b (x : A) := min 1 (2*(1-‖w x‖))
  let f (x : A) := w x + b x • (v x - w x)
  have cb : Continuous b := by unfold b; fun_prop
  have cf : Continuous f := cw.add (cb.smul (cv.sub cw))
  have nz (x) : f x ≠ 0 := by
    by_cases h : ‖w x‖ ≤ 1/2
    · have bx : b x = 1 := min_eq_left (by linarith)
      simpa [f,bx] using (hv x).1
    have hb : 0 ≤ b x := le_min zero_le_one (by linarith [hw x])
    have hn : ‖b x • (v x - w x)‖ < ‖w x‖ := by
      rw [norm_smul,Real.norm_of_nonneg hb]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _))
        ((hv x).2.trans (not_le.mp h))
    intro e
    have neg : b x • (v x - w x) = -w x := eq_neg_of_add_eq_zero_right e
    rw [neg,norm_neg] at hn
    exact lt_irrefl _ hn
  refine ⟨fun x => ⟨‖f x‖⁻¹ • f x,mem_sphere_zero_iff_norm.mpr ?_⟩,
    ((cf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul cf).subtype_mk _,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz x))]
  · intro x hx
    simp [f,b,hx]

/-- Push to the rim without changing any segment already in the exterior. -/
theorem toRim (T : Datum M q r) (γ : Path a b)
    (ha : a ∈ exterior T) (hb : b ∈ exterior T)
    (hr : 1 ≤ r) :
    ∃ δ : Path a b, γ.Homotopic δ ∧ EqOn δ γ (γ ⁻¹' exterior T) ∧
      (∀ x, δ x ∈ exterior T) ∧ ∀ x, δ x = γ x ∨ δ x ∈ range T.a := by
  let _ := compactDisk r
  let A := γ ⁻¹' range T.a
  let B := γ ⁻¹' exterior T
  have ca : IsClosed A :=
    (isCompact_range T.embedding.continuous).isClosed.preimage γ.continuous
  have cb : IsClosed B := (Rounding.exterior_closed T).preimage γ.continuous
  have cov : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : γ x ∈ range T.a
    · exact .inl h
    · exact .inr fun ⟨z,_,e⟩ => h ⟨z,e⟩
  have ends : ({0,1} : Set unitInterval) ⊆ B := by
    rintro x (rfl|h)
    · exact show γ 0 ∈ exterior T by rwa [γ.source]
    · rw [mem_singleton_iff.mp h]
      exact show γ 1 ∈ exterior T by rwa [γ.target]
  obtain ⟨v,cv,ev⟩ := pathCoords γ T.a T.embedding
  let w (x : A) := (v x).2.val
  have cw : Continuous w := cv.snd.subtype_val
  have hw (x : A) : ‖w x‖ ≤ 1 := (v x).2.property
  obtain ⟨z,cz,ez⟩ := angularExtension ca hr w cw hw
  let d (t : unitInterval) (x : A) : D r :=
    ⟨(1-t.val) • w x + t.val • (z x).val,by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
        Real.norm_of_nonneg t.property.1,mem_sphere_zero_iff_norm.mp (z x).property]
      nlinarith [hw x,t.property.2]⟩
  let u : unitInterval × A → M := fun p => T.a ((v p.2).1,d p.1 p.2)
  have cu : Continuous u := by
    refine T.embedding.continuous.comp (((cv.comp continuous_snd).fst).prodMk ?_)
    apply Continuous.subtype_mk
    exact ((continuous_const.sub continuous_fst.subtype_val).smul
      (cw.comp continuous_snd)).add (continuous_fst.subtype_val.smul
        (cz.subtype_val.comp continuous_snd))
  have same (t : unitInterval) (x : A) (hc : d t x = (v x).2) : u (t,x) = γ x :=
    (congrArg (fun y => T.a ((v x).1,y)) hc).trans (ev x)
  have overlap (t : unitInterval) (x : A) (hx : x.val ∈ B) : u (t,x) = γ x := by
    have h1 : ‖w x‖ = 1 := le_antisymm (hw x) (le_of_not_gt fun h => hx ⟨v x,h,ev x⟩)
    apply same
    apply Subtype.ext
    change (1-t.val) • w x + t.val • (z x).val = w x
    rw [ez x h1,← add_smul,sub_add_cancel,one_smul]
  obtain ⟨δ,hδ,eq,atA⟩ := patchPath γ A B ca cb cov ends u cu
    (fun x => same 0 x (by apply Subtype.ext; simp [d,w])) overlap
  refine ⟨δ,hδ,eq,?_,?_⟩
  · intro x
    rcases (show x ∈ A ∪ B by rw [cov]; trivial) with h|h
    · rw [show δ x = u (1,⟨x,h⟩) from atA ⟨x,h⟩]
      rintro ⟨z,hz,e⟩
      have ez : z = ((v ⟨x,h⟩).1,d 1 ⟨x,h⟩) := T.embedding.injective e
      subst z
      have hn : ‖(d 1 ⟨x,h⟩).val‖ = 1 := by
        simp [d,mem_sphere_zero_iff_norm.mp (z ⟨x,h⟩).property]
      exact hn.not_lt hz
    · rw [eq h]; exact h
  · intro x
    rcases (show x ∈ A ∪ B by rw [cov]; trivial) with h|h
    · exact .inr ⟨_,(atA ⟨x,h⟩).symm⟩
    · exact .inl (eq h)

/-- Any prescribed path may be homotoped off a framed footprint,
relative to a protected closed set containing both endpoints. -/
theorem avoidFoot (T : Datum M q r) (hr : 1 ≤ r)
    (γ : Path a b) (K : Set M) (ck : IsClosed K) (dk : Disjoint K (range T.a))
    (ka : a ∈ K) (kb : b ∈ K) :
    ∃ δ : Path a b, γ.Homotopic δ ∧ EqOn δ γ (γ ⁻¹' K) ∧
      (∀ x, δ x ∉ range T.a) ∧ ∀ x, δ x = γ x ∨ δ x ∉ K := by
  have ex : K ⊆ exterior T :=
    fun _ h ⟨z,_,e⟩ => disjoint_left.mp dk h ⟨z,e⟩
  obtain ⟨η,hη,fixed,inEx,move⟩ := toRim T γ (ex ka) (ex kb) hr
  obtain ⟨L,_⟩ := Rounding.germs T
  obtain ⟨δ,hδ,fix,miss,safe⟩ := pastRim L η K ck dk ka kb inEx
  refine ⟨δ,hη.trans hδ,?_,miss,?_⟩
  · intro x hx
    have e := fixed (ex (show γ x ∈ K from hx))
    exact (fix (show η x ∈ K from e.symm ▸ (show γ x ∈ K from hx))).trans e
  · intro x
    rcases safe x with e|e
    · rw [e]
      exact (move x).imp_right (fun h h' => disjoint_left.mp dk h' h)
    · exact .inr e

/-- Avoid a finite disjoint family. Once a footprint has been cleared
it is protected in all subsequent deformations. -/
theorem avoidFamily {I : Type} (T : I → Datum M q r) (hr : 1 ≤ r)
    (sep : Pairwise fun i j => Disjoint (range (T i).a) (range (T j).a))
    (γ : Path a b) (K : Set M) (ck : IsClosed K)
    (dk : ∀ i, Disjoint K (range (T i).a)) (ka : a ∈ K) (kb : b ∈ K)
    (S : Set I) (fin : S.Finite) :
    ∃ δ : Path a b, γ.Homotopic δ ∧ EqOn δ γ (γ ⁻¹' K) ∧
      ∀ i ∈ S, ∀ x, δ x ∉ range (T i).a := by
  let _ := compactDisk r
  induction S,fin using Set.Finite.induction_on with
  | empty => exact ⟨γ,Path.Homotopic.refl _,fun _ _ => rfl,by simp⟩
  | @insert i S hi hS ih =>
    obtain ⟨η,hη,fix,clear⟩ := ih
    let D := K ∪ ⋃ j ∈ S, range (T j).a
    have cd : IsClosed D := ck.union (hS.isClosed_biUnion
      (fun j _ => (isCompact_range (T j).embedding.continuous).isClosed))
    have dd : Disjoint D (range (T i).a) := by
      apply disjoint_left.mpr
      rintro x (hx|hx) hy
      · exact disjoint_left.mp (dk i) hx hy
      · obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hx
        exact disjoint_left.mp (sep (show j ≠ i from fun e => hi (e ▸ hj))) h hy
    obtain ⟨δ,hδ,fix',miss,safe⟩ := avoidFoot (T i) hr η D cd dd (.inl ka) (.inl kb)
    refine ⟨δ,hη.trans hδ,?_,?_⟩
    · intro x hx
      have h : γ x ∈ D := .inl hx
      exact (fix' (show η x ∈ D from (fix hx).symm ▸ h)).trans (fix hx)
    · rintro j (rfl|hj) x hx
      · exact miss x hx
      · rcases safe x with e|h
        · exact clear j hj x (e ▸ hx)
        · exact h (.inr (mem_iUnion₂.mpr ⟨j,hj,hx⟩))

end RadialPush

open scoped Manifold ContDiff
open PositionSpec
local instance : ChartedSpace BandArcSpec.Half unitInterval := BandArcSpec.chartsI

/-- Relative embedded corridors in the common open exterior. Only the
prescribed endpoint collars must already avoid the footprints. The
interior of each input path is completely arbitrary. -/
theorem exteriorArcs {n d : ℕ} {a b : Fin n → M} (closed : ClosedSpace M)
    (dim : 5 ≤ M.dim) {I : Type} [Finite I] (T : I → Datum M q r) (hr : 1 ≤ r)
    (sep : Pairwise fun i j => Disjoint (range (T i).a) (range (T j).a))
    (γ : ∀ i, Path (a i) (b i)) (C : Fin n → Set unitInterval) (s : Fin d → Stratum M)
    (cl : ∀ i, IsClosed (C i)) (ends : ∀ i, ({0,1} : Set unitInterval) ⊆ C i)
    (clear : ∀ i x, x ∈ C i → ∀ j, γ i x ∉ range (T j).a)
    (sm : ∀ i, ∃ U, IsOpen U ∧ C i ⊆ U ∧
      ContMDiffOn segment.model M.model ∞ (γ i : segment → M) U)
    (low : ∀ j, (s j).domain.dim + 2 ≤ M.dim)
    (rank : ∀ i x, x ∈ C i → Function.Injective
      (mfderiv segment.model M.model (γ i : segment → M) x))
    (inj : InjOn (fun z : Σ _ : Fin n, segment => γ z.1 z.2) {z | z.2 ∈ C z.1}) :
    ∃ δ : ∀ i, Path (a i) (b i),
      (∀ i, (δ i).Homotopic (γ i) ∧ EqOn (δ i) (γ i) (C i) ∧
        (∀ x j, δ i x ∉ range (T j).a) ∧ GEO12.Embedding segment M (δ i)) ∧
      Function.Injective (fun z : Σ _ : Fin n, segment => δ z.1 z.2) ∧
      ∀ i x, x ∉ C i → ∀ j, δ i x ∉ range (s j).incl := by
  let _ := compactDisk r
  let V := (⋃ j, range (T j).a)ᶜ
  have op : IsOpen V := (isClosed_iUnion_of_finite
    (fun j => (isCompact_range (T j).embedding.continuous).isClosed)).isOpen_compl
  have push (i) : ∃ η : Path (a i) (b i), (γ i).Homotopic η ∧ range η ⊆ V ∧
      ∃ W, IsOpen W ∧ C i ⊆ W ∧ EqOn η (γ i) W := by
    obtain ⟨W,ow,cw,hw⟩ := normal_exists_closure_subset (cl i) (op.preimage (γ i).continuous)
      (fun x hx h => by obtain ⟨j,hj⟩ := mem_iUnion.mp h; exact clear i x hx j hj)
    let K := γ i '' closure W
    have ck : IsClosed K := (isClosed_closure.isCompact.image (γ i).continuous).isClosed
    have dk (j) : Disjoint K (range (T j).a) := by
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ h
      exact hw hx (mem_iUnion.mpr ⟨j,h⟩)
    have mem (x) (h : x ∈ C i) : γ i x ∈ K := ⟨x,subset_closure (cw h),rfl⟩
    obtain ⟨η,hη,eq,avoid⟩ := avoidFamily T hr sep (γ i) K ck dk
      ((γ i).source ▸ mem 0 (ends i (.inl rfl)))
      ((γ i).target ▸ mem 1 (ends i (.inr rfl))) univ (finite_univ)
    refine ⟨η,hη,?_,W,ow,cw,fun x hx => eq (show γ i x ∈ K from ⟨x,subset_closure hx,rfl⟩)⟩
    rintro _ ⟨x,rfl⟩ h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact avoid j (mem_univ j) x hj
  choose η hη hV W ow cw eq using push
  have fix (i) : EqOn (η i) (γ i) (C i) := (eq i).mono (cw i)
  obtain ⟨δ,hδ,one,avoid⟩ := disjointArcs closed dim η C (fun _ => V) s cl ends
    (fun _ => op) hV (by
      intro i
      obtain ⟨U,ou,cu,du⟩ := sm i
      exact ⟨U ∩ W i,ou.inter (ow i),subset_inter cu (cw i),
        du.congr_mono (fun _ hx => eq i hx.2) inter_subset_left⟩) low (by
      intro i x hx
      have e : (η i : segment → M) =ᶠ[𝓝 x] (γ i : segment → M) :=
        Filter.eventuallyEq_of_mem ((ow i).mem_nhds (cw i hx)) (eq i)
      rw [e.mfderiv_eq]
      exact rank i x hx)
    (fun u hu v hv e => inj hu hv ((fix u.1 hu).symm.trans (e.trans (fix v.1 hv))))
  refine ⟨δ,fun i => ⟨(hδ i).1.trans (hη i).symm,(hδ i).2.1.trans (fix i),?_,
    (hδ i).2.2.2⟩,one,avoid⟩
  exact fun x j h => (hδ i).2.2.1 ⟨x,rfl⟩ (mem_iUnion.mpr ⟨j,h⟩)

/-- Apply the relative arc theorem with no extra sheets. The footprint
avoidance is already built into the homotopy before perturbation. -/
theorem exteriorPaths : BandArcSpec.Exterior BandArcs.standard := by
  intro M q r n a b closed dim I _ T hr sep γ C cl ends clear sm rank inj
  obtain ⟨δ,hδ,one,_⟩ := exteriorArcs closed dim T hr sep γ C (d := 0) Fin.elim0
    cl ends clear sm (fun j => Fin.elim0 j) rank inj
  exact ⟨δ,hδ,one⟩

section Sum
open HomologicalComplex P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.SmallChainHomology CategoryTheory.Limits
open scoped Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

private theorem smallSum {X Y : TopCat.{0}} {ι : Type} (U : OpenCover X ι)
    (f g h k : X ⟶ Y)
    (split : ∀ i, (EqOn f g (U.sets i) ∧ EqOn k h (U.sets i)) ∨
      (EqOn f h (U.sets i) ∧ EqOn k g (U.sets i))) :
    smallInclusion ℤ U ≫ (chainMap ℤ ℤ f + chainMap ℤ ℤ k) =
      smallInclusion ℤ U ≫ (chainMap ℤ ℤ g + chainMap ℤ ℤ h) := by
  classical
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  let L := fun a b : X ⟶ Y => ((chainMap ℤ ℤ a + chainMap ℤ ℤ b).f n).hom
  change L f k c.val = L g h c.val
  have singleEq (a b : X ⟶ Y) (i : ι) (e : EqOn a b (U.sets i)) (s : Simplex X n)
      (hs : range (simplexEquiv X n s) ⊆ U.sets i) (m : ℤ) :
      ((chainMap ℤ ℤ a).f n).hom (Finsupp.single s m) =
        ((chainMap ℤ ℤ b).f n).hom (Finsupp.single s m) := by
    rw [P202.SingularChains.chainMap_single,P202.SingularChains.chainMap_single]
    apply congrArg (fun w => Finsupp.single w m)
    apply (simplexEquiv Y n).injective
    ext x
    exact e (hs ⟨x,rfl⟩)
  let v : Chains ℤ X n := c.val
  have sum : v = ∑ s ∈ v.support, Finsupp.single s (v s) := (Finsupp.sum_single v).symm
  change L f k v = L g h v
  rw [sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨i,hi⟩ := (mem_smallModule ℤ U n v).mp c.property s hs
  simp only [L,add_f_apply,ModuleCat.hom_add,LinearMap.add_apply]
  rcases split i with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
  · rw [singleEq f g i e₁ s hi,singleEq k h i e₂ s hi]
  · rw [singleEq f h i e₁ s hi,singleEq k g i e₂ s hi,add_comm]

/-- If four maps agree in opposite pairs locally then the two sums of
induced maps coincide. No global ordering of the pairs is needed.
Apply upstairs after collapsing a strip across the tube. -/
theorem localSum {P Q : Pair.{0}} [IsEmpty P.sub] {ι : Type}
    (U : OpenCover P.space ι) (f g h k : P ⟶ Q)
    (split : ∀ i, (EqOn f.map g.map (U.sets i) ∧ EqOn k.map h.map (U.sets i)) ∨
      (EqOn f.map h.map (U.sets i) ∧ EqOn k.map g.map (U.sets i))) (n : ℤ) :
    pushH n f + pushH n k = pushH n g + pushH n h := by
  let e := degreeEmbedding 0
  let j := extendMap (smallInclusion ℤ U) e
  let K := ordinaryFunctor ℤ ℤ
  have hq : QuasiIso (smallInclusion ℤ U) := by
    rw [quasiIso_iff]
    intro m
    exact (quasiIsoAt_iff_isIso_homologyMap _ m).mpr
      ((P202.SmallChainEquivalence.absoluteEquivalence ℤ P.space ι U).2 m)
  have qj : QuasiIso j := (quasiIso_extendMap_iff _ e).mpr hq
  have hj : IsIso (homologyMap j n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp qj n)
  have hp : IsIso (projection K P) := P202.Homology.emptySubspace_projection_isIso ℤ ℤ P
  have E : j ≫ (K.map f.map + K.map k.map) = j ≫ (K.map g.map + K.map h.map) := by
    have h' := congrArg (fun a => extendMap a e) (smallSum U f.map g.map h.map k.map split)
    simp only [extendMap_comp,extendMap_add] at h'
    exact h'
  have E' : j ≫ projection K P ≫ (relativeMap K f + relativeMap K k) =
      j ≫ projection K P ≫ (relativeMap K g + relativeMap K h) := by
    simpa only [Preadditive.comp_add,Preadditive.add_comp,projection_map,Category.assoc]
      using congrArg (fun m => m ≫ projection K Q) E
  change homologyMap (relativeMap K f) n + homologyMap (relativeMap K k) n =
    homologyMap (relativeMap K g) n + homologyMap (relativeMap K h) n
  have final := congrArg (fun m => homologyMap m n) E'
  simp only [homologyMap_comp,homologyMap_add] at final
  exact (cancel_epi (homologyMap (projection K P) n)).mp
    ((cancel_epi (homologyMap j n)).mp final)

private theorem constant_zero {P Q : Pair.{0}} [IsEmpty P.sub] (k : P ⟶ Q)
    (y : Q.space) (hk : ∀ x, k.map x = y) (n : ℤ) (hn : n ≠ 0) : pushH n k = 0 := by
  let K := ordinaryFunctor ℤ ℤ
  let p : P.space ⟶ TopCat.of Unit := TopCat.ofHom (.const _ ())
  let i : TopCat.of Unit ⟶ Q.space := TopCat.ofHom (.const _ y)
  have eq : k.map = p ≫ i := by ext x; exact hk x
  have hp : IsIso (projection K P) := P202.Homology.emptySubspace_projection_isIso ℤ ℤ P
  have zero := P202.SingularDegreeZero.totallyDisconnectedHomology ℤ ℤ (TopCat.of Unit) n hn
  have hi : homologyMap (K.map i) n = 0 := zero.eq_of_src _ _
  change homologyMap (relativeMap K k) n = 0
  apply (cancel_epi (homologyMap (projection K P) n)).mp
  rw [← homologyMap_comp,projection_map,eq,K.map_comp,homologyMap_comp,
    homologyMap_comp,hi,comp_zero,zero_comp,comp_zero]

/-- When the two restricted maps are constant off their respective
lobes, adding the two induced classes gives the class of the joined map. -/
theorem pinchSum {Q : Pair.{0}} (hq : 1 ≤ q) (f g h : spherePair q ⟶ Q)
    (y : Q.space) (U V : Set (S q)) (ou : IsOpen U) (ov : IsOpen V)
    (cov : U ∪ V = univ)
    (left : ∀ x ∈ U, f.map x = g.map x ∧ h.map x = y)
    (right : ∀ x ∈ V, f.map x = h.map x ∧ g.map x = y) :
    pushH q f = pushH q g + pushH q h := by
  let _ : IsEmpty (spherePair q).sub := ⟨fun x => x.property⟩
  let k : spherePair q ⟶ Q := ⟨TopCat.ofHom (.const _ y),fun _ e => False.elim e⟩
  let C : OpenCover (spherePair q).space Bool := {
    sets := fun b => if b then U else V
    isOpen := by rintro (_|_); exact ov; exact ou
    covers := by
      intro x
      rcases (show x ∈ U ∪ V by rw [cov]; trivial) with hx|hx
      · exact ⟨true,hx⟩
      · exact ⟨false,hx⟩ }
  have e := localSum C f g h k (by
    rintro (_|_)
    · exact .inr ⟨fun x hx => (right x hx).1,fun x hx => (right x hx).2.symm⟩
    · exact .inl ⟨fun x hx => (left x hx).1,fun x hx => (left x hx).2.symm⟩) q
  rwa [constant_zero k y (fun _ => rfl) q (by omega),add_zero] at e

open scoped InnerProductSpace
open NormedSpace
namespace Pole
variable (e : S q)

def height (x : S q) := ⟪e.val,x.val⟫_ℝ
def side (x : S q) := x.val - height e x • e.val

@[fun_prop] lemma continuous_height : Continuous (height e) :=
  continuous_const.inner continuous_subtype_val

@[fun_prop] lemma continuous_side : Continuous (side e) :=
  continuous_subtype_val.sub ((continuous_height e).smul continuous_const)

lemma unit : ⟪e.val,e.val⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp e.property,one_pow]

lemma orth (x : S q) : ⟪e.val,side e x⟫_ℝ = 0 := by
  rw [side,inner_sub_right,real_inner_smul_right,unit,mul_one,height,sub_self]

lemma pole (x : S q) (hx : side e x = 0) : |height e x| = 1 := by
  have h := congrArg norm (sub_eq_zero.mp hx)
  rwa [norm_smul,mem_sphere_zero_iff_norm.mp e.property,mul_one,Real.norm_eq_abs,
    mem_sphere_zero_iff_norm.mp x.property,eq_comm] at h

private def radial (v : S q → V (q+1)) (cv : Continuous v) (nz : ∀ x, v x ≠ 0) :
    spherePair q ⟶ spherePair q :=
  ⟨TopCat.ofHom ⟨fun x => ⟨NormedSpace.normalize (v x),mem_sphere_zero_iff_norm.mpr
    (norm_normalize (nz x))⟩,
    ((cv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul cv).subtype_mk _⟩,
    fun _ h => False.elim h⟩

private theorem radialHom {v w : S q → V (q+1)} {cv : Continuous v} {cw : Continuous w}
    {nv : ∀ x, v x ≠ 0} {nw : ∀ x, w x ≠ 0}
    (H : unitInterval × S q → V (q+1)) (ch : Continuous H)
    (hn : ∀ p, H p ≠ 0) (h0 : ∀ x, H (0,x) = v x) (h1 : ∀ x, H (1,x) = w x) :
    pushH q (radial v cv nv) = pushH q (radial w cw nw) := by
  let h : P202Specs.PrismHomotopy.PairHomotopy (radial v cv nv) (radial w cw nw) :=
    ⟨⟨⟨fun z => ⟨NormedSpace.normalize (H z),mem_sphere_zero_iff_norm.mpr (norm_normalize (hn z))⟩,
       ((ch.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hn z))).smul ch).subtype_mk _⟩,
       fun x => Subtype.ext (congrArg NormedSpace.normalize (h0 x)),
       fun x => Subtype.ext (congrArg NormedSpace.normalize (h1 x))⟩, fun _ x => False.elim x.property⟩
  exact (JointTopology.Singular.relativeHomology_conditional ℤ ℤ h _).1

private lemma nzSide (x : S q) (c : ℝ) (hc : |height e x| = 1 → c ≠ 0) :
    side e x + c • e.val ≠ 0 := by
  intro h
  have h' := congrArg (fun z => ⟪e.val,z⟫_ℝ) h
  simp only [inner_add_right,orth,real_inner_smul_right,unit,mul_one,zero_add,
    inner_zero_right] at h'
  rw [h',zero_smul,add_zero] at h
  exact hc (pole e x h) h'

private def bend (c : S q → ℝ) (cc : Continuous c)
    (nc : ∀ x, |height e x| = 1 → c x ≠ 0) : spherePair q ⟶ spherePair q :=
  radial (fun x => side e x + c x • e.val)
    ((continuous_side e).add (cc.smul continuous_const)) (fun x => nzSide e x _ (nc x))

private lemma bendEq {c d : S q → ℝ} {cc : Continuous c} {cd : Continuous d}
    {nc : ∀ x, |height e x| = 1 → c x ≠ 0} {nd : ∀ x, |height e x| = 1 → d x ≠ 0}
    (eq : ∀ x, |height e x| = 1 → c x = d x) :
    pushH q (bend e c cc nc) = pushH q (bend e d cd nd) := by
  apply radialHom (fun z => side e z.2 +
    ((1-z.1.val)*c z.2 + z.1.val*d z.2) • e.val)
  · fun_prop
  · intro z
    apply nzSide
    intro h
    rw [eq _ h,← add_mul,sub_add_cancel,one_mul]
    exact nd _ h
  · intro x; simp
  · intro x; simp

private lemma bendZero (hq : 1 ≤ q) {c : S q → ℝ} {cc : Continuous c}
    {nc : ∀ x, |height e x| = 1 → c x ≠ 0}
    (s : ℝ) (hs : s ≠ 0) (sgn : ∀ x, 0 ≤ s * c x) :
    pushH q (bend e c cc nc) = 0 := by
  have n : s • e.val ≠ 0 := smul_ne_zero hs (by
    intro h
    have h' := mem_sphere_zero_iff_norm.mp e.property
    rw [h,norm_zero] at h'
    norm_num at h')
  let k := radial (fun _ : S q => s • e.val) continuous_const (fun _ => n)
  let _ : IsEmpty (spherePair q).sub := ⟨fun x => x.property⟩
  have hk := constant_zero k (k.map e) (fun _ => rfl) q (by omega)
  refine Eq.trans ?_ hk
  apply radialHom (fun z => (1-z.1.val) • (side e z.2 + c z.2 • e.val) + z.1.val • s • e.val)
  · fun_prop
  · rintro ⟨t,x⟩ h
    change (1-t.val) • (side e x + c x • e.val) + t.val • s • e.val = 0 at h
    rcases t.property.1.eq_or_lt with h0|h0
    · simp only [← h0,sub_zero,one_smul,zero_smul,add_zero] at h
      exact nzSide e x _ (nc x) h
    have he := congrArg (fun z => ⟪e.val,z⟫_ℝ) h
    simp only [inner_add_right,orth,real_inner_smul_right,unit,mul_one,zero_add,
      inner_zero_right] at he
    have pos := mul_pos h0 (sq_pos_of_ne_zero hs)
    have ge := mul_nonneg (sub_nonneg.mpr t.property.2) (sgn x)
    nlinarith [congrArg (s * ·) he]
  · intro x; simp
  · intro x; simp

private lemma heightNe (x : S q) (h : |height e x| = 1) : height e x ≠ 0 :=
  fun h0 => by rw [h0,abs_zero] at h; exact zero_ne_one h

/-- Reflection in the hyperplane perpendicular to e. -/
def flip : spherePair q ⟶ spherePair q :=
  bend e (fun x => -height e x) (continuous_height e).neg
    (fun x h => neg_ne_zero.mpr (heightNe e x h))

lemma flip_val (x : S q) :
    ((flip e).map x : S q).val = x.val - (2 * height e x) • e.val := by
  let v := x.val - (2 * height e x) • e.val
  have h : ‖v‖ = 1 := by
    have hv : ‖v‖ ^ 2 = 1 := by
      unfold v
      rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm e.val x.val,
        norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp x.property,
        mem_sphere_zero_iff_norm.mp e.property,mul_one,sq_abs]
      unfold height
      ring
    nlinarith [norm_nonneg v]
  change NormedSpace.normalize (side e x + -height e x • e.val) = v
  rw [show side e x + -height e x • e.val = v by
    unfold v side
    rw [neg_smul,two_mul,add_smul]; abel]
  exact normalize_eq_self_of_norm_eq_one h

/-- Compress an equatorial strip so the two hemispheres overlap on
an open set. The two folds contract and their local sum is the sum of
the identity and the reflection. -/
theorem flip_homology (hq : 1 ≤ q) : pushH q (flip e) = -𝟙 _ := by
  let c := fun x => max (2 * height e x - 1) 0 + min (2 * height e x + 1) 0
  have cc : Continuous c := by unfold c; fun_prop
  have poles (x) (h : |height e x| = 1) : c x = height e x := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h <;> norm_num [c,h]
  have nc (x) (h : |height e x| = 1) : c x ≠ 0 :=
    (poles x h).symm ▸ heightNe e x h
  let f := bend e c cc nc
  let k := bend e (fun x => -c x) cc.neg (fun x h => neg_ne_zero.mpr (nc x h))
  let g := bend e (fun x => |c x|) cc.abs (fun x h => abs_ne_zero.mpr (nc x h))
  let l := bend e (fun x => -|c x|) cc.abs.neg (fun x h =>
    neg_ne_zero.mpr (abs_ne_zero.mpr (nc x h)))
  have h0 : bend e (height e) (continuous_height e) (heightNe e) = 𝟙 _ := by
    apply PairMap.ext
    ext x
    apply Subtype.ext
    change NormedSpace.normalize (side e x + height e x • e.val) = x.val
    rw [side,sub_add_cancel]
    exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)
  have hf : pushH q f = 𝟙 _ := by
    refine (bendEq e (d := height e) (cd := continuous_height e) (nd := heightNe e)
      poles).trans ?_
    rw [h0]
    exact (relativeHomologyFunctor ℤ ℤ q).map_id _
  have hk : pushH q k = pushH q (flip e) :=
    bendEq e (fun x h => congrArg Neg.neg (poles x h))
  have hg : pushH q g = 0 := bendZero e hq 1 one_ne_zero (by intro x; simp)
  have hl : pushH q l = 0 := bendZero e hq (-1) (by norm_num) (by intro x; simp)
  let U : OpenCover (spherePair q).space Bool := {
    sets := fun b => if b then {x | -1/2 < height e x} else {x | height e x < 1/2}
    isOpen := by
      rintro (_|_)
      · exact isOpen_lt (continuous_height e) continuous_const
      · exact isOpen_lt continuous_const (continuous_height e)
    covers := by
      intro x
      by_cases h : -1/2 < height e x
      · exact ⟨true,h⟩
      · exact ⟨false,show height e x < 1/2 by linarith⟩ }
  have cmp {a b : S q → ℝ} {ca : Continuous a} {cb : Continuous b}
      {na : ∀ x, |height e x| = 1 → a x ≠ 0} {nb : ∀ x, |height e x| = 1 → b x ≠ 0}
      (x : S q) (he : a x = b x) :
      (bend e a ca na).map x = (bend e b cb nb).map x := by
    apply Subtype.ext
    change NormedSpace.normalize (side e x + a x • e.val) = NormedSpace.normalize (side e x + b x • e.val)
    rw [he]
  let _ : IsEmpty (spherePair q).sub := ⟨fun x => x.property⟩
  have eq := localSum U f g l k (by
    rintro (_|_)
    · have neg (x) (hx : x ∈ U.sets false) : |c x| = -c x := by
        change height e x < 1/2 at hx
        apply abs_of_nonpos
        unfold c
        rw [max_eq_right (by linarith : 2*height e x-1 ≤ 0),zero_add]
        exact min_le_right _ _
      exact .inr ⟨fun x hx => cmp x (by simp only [neg x hx,neg_neg]),
        fun x hx => cmp x (neg x hx).symm⟩
    · have pos (x) (hx : x ∈ U.sets true) : |c x| = c x := by
        change -1/2 < height e x at hx
        apply abs_of_nonneg
        unfold c
        rw [min_eq_right (by linarith : 0 ≤ 2*height e x+1),add_zero]
        exact le_max_right _ _
      exact .inl ⟨fun x hx => cmp x (pos x hx).symm,
        fun x hx => cmp x (congrArg Neg.neg (pos x hx).symm)⟩) q
  rw [hf,hk,hg,hl,add_zero,add_comm] at eq
  exact eq_neg_of_add_eq_zero_left eq
end Pole

open JointTopology.Surgery.SDeckHomology.Spec

/-- Parameterize the second summand with the requested sign. -/
def signed (e : S q) (ε : ℤˣ) : spherePair q ⟶ spherePair q :=
  if ε = 1 then 𝟙 _ else Pole.flip e

theorem signedClass {Y E : Type} [TopologicalSpace E] {p : E → Y}
    {V A : Set Y} (hq : 1 ≤ q) (t : spherePair q ⟶ liftedPair p V A)
    (g : deckGroup p) (e : S q) (ε : ℤˣ) (z : H (spherePair q) q) :
    pushH q (signed e ε ≫ t ≫ (pairAction p V A g).asHom) z =
      (rep (action p (MonoidHom.id _) V A) q).asAlgebraHom
        (MonoidAlgebra.single g ε.val) (pushH q t z) := by
  have hs : pushH q (signed e ε) = ε.val • 𝟙 _ := by
    rcases Int.units_eq_one_or ε with rfl|rfl
    · simp [signed,pushH]
    · simpa [signed] using Pole.flip_homology e hq
  rw [show pushH q (signed e ε ≫ t ≫ (pairAction p V A g).asHom) =
    pushH q (signed e ε) ≫ pushH q t ≫ pushH q (pairAction p V A g).asHom by
      simp only [pushH,Functor.map_comp],hs]
  rw [Preadditive.zsmul_comp,Category.id_comp]
  rcases Int.units_eq_one_or ε with rfl|rfl <;> simp only [Units.val_one,Units.val_neg,one_smul,neg_smul,MonoidAlgebra.single_neg,map_neg,Representation.asAlgebraHom_single_one] <;> rfl

private theorem liftAt {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {p : E → Y} (hp : regularCover p)
    (l : C(S q × unitInterval,E)) (x : S q) (v : C(unitInterval,E))
    (h0 : l (x,0) = v 0) (hl : ∀ t, p (l (x,t)) = p (v t)) :
    l (x,1) = v 1 := by
  let u : C(unitInterval,E) := ⟨fun t => l (x,t),
    l.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let c : C(unitInterval,Y) := ⟨fun t => p (v t),
    (P202.Topology.coveringContinuous E Y p hp.1).comp v.continuous⟩
  have e := (JointTopology.Homotopy.HCover.pathLifting E Y p hp.1 c (v 0) rfl).unique
    (y₁ := u) (y₂ := v) ⟨hl,h0⟩ ⟨fun _ => rfl,rfl⟩
  exact congrArg (fun w : C(unitInterval,E) => w 1) e

private theorem joinMaps {Q : Pair.{0}} (hq : 1 ≤ q) (g h : spherePair q ⟶ Q)
    (y : Q.space) (U V : Set (S q)) (ou : IsOpen U) (ov : IsOpen V)
    (cov : U ∪ V = univ)
    (left : ∀ x ∈ U, h.map x = y) (right : ∀ x ∈ V, g.map x = y) :
    ∃ f : spherePair q ⟶ Q, EqOn f.map g.map U ∧ EqOn f.map h.map V ∧
      pushH q f = pushH q g + pushH q h := by
  classical
  let F := fun x : S q => if x ∈ U then g.map x else h.map x
  have l : EqOn F g.map U := fun x hx => ite_eq_left hx
  have r : EqOn F h.map V := by
    intro x hx
    by_cases hu : x ∈ U
    · exact (l hu).trans ((right x hx).trans (left x hu).symm)
    · exact ite_eq_right hu
  have c : Continuous F := by
    rw [← continuousOn_univ,← cov]
    exact (g.map.hom.continuous.continuousOn.congr l).union_of_isOpen
      (h.map.hom.continuous.continuousOn.congr r) ou ov
  let f : spherePair q ⟶ Q := ⟨TopCat.ofHom ⟨F,c⟩,fun _ e => False.elim e⟩
  exact ⟨f,l,r,pinchSum hq f g h y U V ou ov cov (fun x hx => ⟨l hx,left x hx⟩)
    (fun x hx => ⟨r hx,right x hx⟩)⟩

/-- Based homotopy to two lobes suffices for the lifted formula.
The maps c,d compress complementary portions of the sphere.
G carries the base of the second lobe back along the prescribed path.
J relates the pinched map to the rounded embedding relative to x. -/
theorem addition_of_pinch (hq : 1 ≤ q)
    (A B T : Datum M q r) (x y e : S q)
    (γ : Path (core A x) (core T y)) (ε : ℤˣ)
    (U V : Set (S q)) (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = univ) (xu : x ∈ U)
    (c d : spherePair q ⟶ spherePair q)
    (ec : pushH q c = 𝟙 _)
    (ed : pushH q d = 𝟙 _)
    (cx : c.map x = x) (cv : ∀ u ∈ V, c.map u = x)
    (du : ∀ u ∈ U, (signed e ε).map (d.map u) = y)
    (G J : C(unitInterval × S q,M))
    (g0 : ∀ u, G (0,u) = core T ((signed e ε).map (d.map u)))
    (gu : ∀ u ∈ U, ∀ t, G (t,u) = γ.symm t)
    (ju : ∀ u ∈ U, J (0,u) = core A (c.map u))
    (jv : ∀ u ∈ V, J (0,u) = G (1,u))
    (jx : ∀ t, J (t,x) = core A x)
    (j1 : ∀ u, J (1,u) = core B u)
    (previous : Set (Datum M q r)) : Addition previous A B T x y γ ε := by
  intro Y E _ _ p hp W D f hf _ a t ha ht g l hl
  let τ := signed e ε ≫ t ≫ (pairAction p W D g).asHom
  have start (u : S q) : p ((d ≫ τ).map u).val = f (G (0,u)) := by
    change p (g.val (t.map ((signed e ε).map (d.map u))).val) = _
    rw [g.property,ht,g0]
  obtain ⟨h,L,hL,endL,eh⟩ := liftMotion hp f hf G (d ≫ τ) start
  have left (u) (hu : u ∈ U) : h.map u = a.map x := by
    have eq := liftAt hp L u l.symm.toContinuousMap (by
      rw [(endL u).1]
      change g.val (t.map ((signed e ε).map (d.map u))).val = l.symm 0
      rw [du u hu,l.symm.source]) (by
        intro s
        change p (L (u,s)) = p (l (unitInterval.symm s))
        rw [hL,gu u hu,hl]
        rfl)
    exact Subtype.ext (((endL u).2.symm.trans eq).trans l.symm.target)
  have right (u) (hu : u ∈ V) : (c ≫ a).map u = a.map x :=
    congrArg a.map (cv u hu)
  obtain ⟨m,ml,mr,em⟩ := joinMaps hq (c ≫ a) h (a.map x) U V ou ov cov left right
  have m0 (u : S q) : p (m.map u).val = f (J (0,u)) := by
    rcases (show u ∈ U ∪ V by rw [cov]; trivial) with hu|hu
    · rw [ml hu,ju u hu]
      exact ha _
    · rw [mr hu,jv u hu,← (endL u).2,hL]
  obtain ⟨b,N,hN,endN,eb⟩ := liftMotion hp f hf J m m0
  have base : b.map x = a.map x := by
    have en := liftAt hp N x (.const _ (a.map x).val) (by
      rw [(endN x).1,ml xu]
      exact congrArg (fun v => (a.map v).val) cx) (by
        intro s
        change p (N (x,s)) = p (a.map x).val
        rw [hN,jx,ha])
    exact Subtype.ext ((endN x).2.symm.trans en)
  refine ⟨b,fun u => by rw [← (endN u).2,hN,j1],base,?_⟩
  have first : pushH q (c ≫ a) = pushH q a := by
    rw [show pushH q (c ≫ a) = pushH q c ≫ pushH q a from
      (relativeHomologyFunctor ℤ ℤ q).map_comp c a,ec,Category.id_comp]
  have second : pushH q h = pushH q τ := by
    rw [eh,show pushH q (d ≫ τ) = pushH q d ≫ pushH q τ from
      (relativeHomologyFunctor ℤ ℤ q).map_comp d τ,ed,Category.id_comp]
  intro z
  rw [eb,em,first,second]
  exact congrArg ((pushH q a z) + ·) (signedClass hq t g e ε z)

namespace Pole

lemma perp (hq : 1 ≤ q) (x : S q) : ∃ y : S q, height y x = 0 := by
  let A := innerₗ (V (q+1)) x.val
  have hk : 0 < Module.finrank ℝ (LinearMap.ker A) := by
    have h := A.finrank_range_add_finrank_ker
    have l := (LinearMap.range A).finrank_le
    rw [Module.finrank_self] at l
    rw [show Module.finrank ℝ (V (q+1)) = q+1 by simp [V]] at h
    omega
  have : Nontrivial (LinearMap.ker A) := Module.finrank_pos_iff.mp hk
  obtain ⟨v,hv⟩ := exists_ne (0 : LinearMap.ker A)
  have nz : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  refine ⟨⟨NormedSpace.normalize v.val,mem_sphere_zero_iff_norm.mpr (norm_normalize nz)⟩,?_⟩
  change ⟪‖v.val‖⁻¹ • v.val,x.val⟫_ℝ = 0
  have h : ⟪x.val,v.val⟫_ℝ = 0 := v.property
  rw [real_inner_smul_left,real_inner_comm,h,mul_zero]

private lemma swap (x y : S q) (hne : x ≠ y) :
    ∃ e : S q, (flip e).map x = y := by
  let v := x.val - y.val
  have nz : v ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
  let e : S q := ⟨NormedSpace.normalize v,mem_sphere_zero_iff_norm.mpr (norm_normalize nz)⟩
  have h : 2 * ⟪v,x.val⟫_ℝ = ‖v‖^2 := by
    unfold v
    rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp x.property,mem_sphere_zero_iff_norm.mp y.property,
      real_inner_comm y.val x.val]
    ring
  have c : 2 * height e x = ‖v‖ := by
    change 2 * ⟪‖v‖⁻¹ • v,x.val⟫_ℝ = ‖v‖
    rw [real_inner_smul_left,mul_left_comm,h,sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr nz)]
  refine ⟨e,Subtype.ext ?_⟩
  rw [flip_val,c,show e.val = NormedSpace.normalize v from rfl,norm_smul_normalize]
  exact sub_sub_cancel _ _

lemma rotate (hq : 1 ≤ q) (x y : S q) :
    ∃ R : spherePair q ⟶ spherePair q, R.map x = y ∧ pushH q R = 𝟙 _ := by
  by_cases h : x = y
  · exact ⟨𝟙 _,h,(relativeHomologyFunctor ℤ ℤ q).map_id _⟩
  obtain ⟨v,hv⟩ := perp hq x
  have fix : (flip v).map x = x := by
    apply Subtype.ext
    rw [flip_val,hv,mul_zero,zero_smul,sub_zero]
  obtain ⟨w,hw⟩ := swap x y h
  refine ⟨flip v ≫ flip w,(congrArg (flip w).map fix).trans hw,?_⟩
  rw [show pushH q (flip v ≫ flip w) = pushH q (flip v) ≫ pushH q (flip w) from
    (relativeHomologyFunctor ℤ ℤ q).map_comp _ _, flip_homology v hq,flip_homology w hq]
  simp

/-- Collapse a prescribed closed set missing one point. The map is
homotopic to the identity before the final pair of reflections. -/
lemma compress (hq : 1 ≤ q) (e y : S q) (K : Set (S q)) (ck : IsClosed K) (ne : -e ∉ K) :
    ∃ c : spherePair q ⟶ spherePair q, pushH q c = 𝟙 _ ∧ ∀ u ∈ K, c.map u = y := by
  obtain ⟨b,h0,h1,bnd⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := -e)) ck (Set.disjoint_singleton_left.mpr ne)
  let F := fun (t : unitInterval) (x : S q) =>
    (1-t.val*b x) • x.val + (t.val*b x) • e.val
  have cf : Continuous (fun z : unitInterval × S q => F z.1 z.2) := by unfold F; fun_prop
  have nz (t : unitInterval) (x : S q) : F t x ≠ 0 := by
    intro h
    have e' := eq_neg_of_add_eq_zero_left h
    have ht := congrArg norm e'
    have hl := mul_nonneg t.property.1 (bnd x).1
    have hu := (mul_le_of_le_one_right t.property.1 (bnd x).2).trans t.property.2
    rw [norm_neg,norm_smul,norm_smul,Real.norm_of_nonneg hl,
      Real.norm_of_nonneg (sub_nonneg.mpr hu),mem_sphere_zero_iff_norm.mp x.property,
      mem_sphere_zero_iff_norm.mp e.property,mul_one,mul_one] at ht
    have he : x = -e := by
      apply Subtype.ext
      apply smul_right_injective _ (show t.val*b x ≠ 0 by linarith)
      rw [ht] at e'
      exact e'.trans (smul_neg _ _).symm
    rw [h0 (show x ∈ {-e} from he)] at ht
    norm_num at ht
  let c := radial (F 1) (cf.comp (continuous_const.prodMk continuous_id)) (nz 1)
  have hc : pushH q c = 𝟙 _ := by
    let id' := radial (fun x : S q => x.val) continuous_subtype_val
      (fun x => norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.property]; norm_num))
    have hi : id' = 𝟙 _ := by
      apply PairMap.ext
      ext x
      exact Subtype.ext (normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property))
    have heq : pushH q id' = pushH q c := radialHom _ cf (fun z => nz z.1 z.2)
      (fun x => by simp [F]) (fun _ => rfl)
    rw [← heq,hi]
    exact (relativeHomologyFunctor ℤ ℤ q).map_id _
  obtain ⟨R,hr,er⟩ := rotate hq e y
  refine ⟨c ≫ R,?_,?_⟩
  · rw [show pushH q (c ≫ R) = pushH q c ≫ pushH q R from
      (relativeHomologyFunctor ℤ ℤ q).map_comp _ _,hc,Category.id_comp,er]
  intro x hx
  have ce : c.map x = e := by
    apply Subtype.ext
    change NormedSpace.normalize (F 1 x) = e.val
    rw [show F 1 x = e.val by simp [F,h1 hx]]
    exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp e.property)
  exact (congrArg R.map ce).trans hr

end Pole
open Pole

/-- Two disjoint caps with a connecting path in the intervening strip.
The parameter on the strip is zero towards the second cap and one
towards the first. -/
structure Pinch (x y : S q) (ε : ℤˣ) where
  pole : S q
  equator : height pole x = 0
  c : spherePair q ⟶ spherePair q
  d : spherePair q ⟶ spherePair q
  first : pushH q c = 𝟙 _
  second : pushH q d = 𝟙 _
  left : ∀ u : S q, height pole u ≤ 1/2 → c.map u = x
  right : ∀ u : S q, -1/2 ≤ height pole u → (signed y ε).map (d.map u) = y

theorem pinchExists (hq : 1 ≤ q) (x y : S q) (ε : ℤˣ) : Nonempty (Pinch x y ε) := by
  obtain ⟨p,hp⟩ := perp hq x
  have p1 : height p p = 1 := unit p
  have pn : height p (-p) = -1 := by
    change ⟪p.val,-p.val⟫_ℝ = -1
    rw [inner_neg_right,unit]
  obtain ⟨c,hc,lc⟩ := compress hq (-p) x {u | height p u ≤ 1/2}
    (isClosed_le (continuous_height p) continuous_const) (by norm_num [p1])
  have pre : ∃ z : S q, (signed y ε).map z = y := by
    rcases Int.units_eq_one_or ε with rfl|rfl
    · exact ⟨y,by simp [signed]; rfl⟩
    refine ⟨-y,?_⟩
    rw [signed,ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1)]
    apply Subtype.ext
    rw [flip_val]
    change -y.val - (2 * ⟪y.val,-y.val⟫_ℝ) • y.val = y.val
    rw [inner_neg_right,unit,mul_neg_one,neg_smul,sub_neg_eq_add,two_smul]
    abel
  obtain ⟨z,hz⟩ := pre
  obtain ⟨d,hd,rd⟩ := compress hq p z {u | -1/2 ≤ height p u}
    (isClosed_le continuous_const (continuous_height p)) (by norm_num [pn])
  exact ⟨⟨p,hp,c,d,hc,hd,lc,fun u h =>
    (congrArg (signed y ε).map (rd u h)).trans hz⟩⟩

namespace Pinch
variable {x y : S q} {ε : ℤˣ} (P : Pinch x y ε)

def time (u : S q) : unitInterval :=
  ⟨min 1 (max 0 (4*height P.pole u + 2)),le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

@[fun_prop] lemma time_cont : Continuous P.time := by
  unfold time
  fun_prop

lemma time_zero (u) (h : height P.pole u = -1/2) : P.time u = 0 := by
  apply Subtype.ext
  norm_num [time,h]

lemma time_one (u) (h : -1/4 ≤ height P.pole u) : P.time u = 1 := by
  apply Subtype.ext
  exact min_eq_left (le_max_of_le_right (by linarith))

variable (A T : Datum M q r) (γ : Path (core A x) (core T y))

theorem core_cont (A : Datum M q r) : Continuous (core A) :=
  A.embedding.continuous.comp (continuous_id.prodMk continuous_const)

def whisker : C(unitInterval × S q,M) where
  toFun z := if -1/2 ≤ height P.pole z.2 then γ.symm (z.1 * P.time z.2)
    else core T ((signed y ε).map (P.d.map z.2))
  continuous_toFun := by
    apply Continuous.if_le
    · exact γ.symm.continuous.comp
        (continuous_fst.mul (P.time_cont.comp continuous_snd))
    · exact (core_cont T).comp ((signed y ε).map.hom.continuous.comp
        (P.d.map.hom.continuous.comp continuous_snd))
    · exact continuous_const
    · exact (continuous_height P.pole).comp continuous_snd
    · intro z h
      rw [P.time_zero z.2 h.symm,mul_zero,γ.symm.source,P.right z.2 h.le]

lemma whisker_start (u) :
    P.whisker A T γ (0,u) = core T ((signed y ε).map (P.d.map u)) := by
  simp only [whisker,ContinuousMap.coe_mk,zero_mul,Path.source]
  split
  · rename_i h
    rw [P.right u h]
  · rfl

lemma whisker_strip (u) (h : -1/4 ≤ height P.pole u) (t) :
    P.whisker A T γ (t,u) = γ.symm t := by
  simp [whisker,show -1/2 ≤ height P.pole u by linarith,P.time_one u h]

def joined : C(S q,M) where
  toFun u := if 0 ≤ height P.pole u then core A (P.c.map u) else P.whisker A T γ (1,u)
  continuous_toFun := by
    apply Continuous.if_le
    · exact (core_cont A).comp P.c.map.hom.continuous
    · exact (P.whisker A T γ).continuous.comp (continuous_const.prodMk continuous_id)
    · exact continuous_const
    · exact continuous_height _
    · intro u h
      rw [P.left u (by linarith),P.whisker_strip A T γ u (by linarith),γ.symm.target]

lemma joined_base : P.joined A T γ x = core A x := by
  simp [joined,P.equator,P.left x (by rw [P.equator]; norm_num)]

theorem addition (hq : 1 ≤ q) (B : Datum M q r)
    (J : C(unitInterval × S q,M)) (j0 : ∀ u, J (0,u) = P.joined A T γ u)
    (jx : ∀ t, J (t,x) = core A x) (j1 : ∀ u, J (1,u) = core B u)
    (previous : Set (Datum M q r)) : Addition previous A B T x y γ ε := by
  let U := {u | -1/4 < height P.pole u}
  let V := {u | height P.pole u < 1/4}
  have cov : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro u
    change -1/4 < height P.pole u ∨ height P.pole u < 1/4
    by_cases h : -1/4 < height P.pole u
    · exact .inl h
    · exact .inr (by linarith)
  intro Y E tY tE p
  refine addition_of_pinch hq A B T x y y γ ε U V
    (isOpen_lt continuous_const (continuous_height P.pole))
    (isOpen_lt (continuous_height P.pole) continuous_const) cov
    (by norm_num [U,P.equator])
    P.c P.d P.first P.second (P.left x (by rw [P.equator]; norm_num))
    (fun u h => P.left u (by change height P.pole u < 1/4 at h; linarith))
    (fun u h => P.right u (by change -1/4 < height P.pole u at h; linarith))
    (P.whisker A T γ) J (P.whisker_start A T γ)
    (fun u h => P.whisker_strip A T γ u (le_of_lt h)) ?_ ?_ jx j1 previous (Y := Y) (E := E) (p := p)
  · intro u hu
    change -1/4 < height P.pole u at hu
    rw [j0]
    simp only [joined,ContinuousMap.coe_mk]
    split
    · rfl
    · rw [P.whisker_strip A T γ u hu.le,γ.symm.target,P.left u (by linarith)]
  · intro u hu
    change height P.pole u < 1/4 at hu
    rw [j0]
    simp only [joined,ContinuousMap.coe_mk]
    split
    · rw [P.whisker_strip A T γ u (by linarith),γ.symm.target,P.left u (by linarith)]
    · rfl

end Pinch
end Sum

/-- Changing a corridor by an endpoint-relative homotopy preserves the
actual deck label, including for paths whose endpoints lie on circles. -/
theorem addition_congr {A B T : Datum M q r} {x y : S q} {ε : ℤˣ}
    {previous : Set (Datum M q r)} {γ η : Path (core A x) (core T y)}
    (h : η.Homotopic γ) (add : Addition previous A B T x y η ε) :
    Addition previous A B T x y γ ε := by
  intro Y E _ _ p hp W D f hf prev a t ha ht g l hl
  have start : p (a.map x).val = f (η 0) := by rw [η.source,ha]
  obtain ⟨m,⟨hm,h0⟩,_⟩ := JointTopology.Homotopy.HCover.pathLifting E Y p hp.1
    (η.map f.continuous).toContinuousMap (a.map x).val start
  have e := P202.Topology.homotopicLiftEndpoints E Y p hp.1 _ _
    (η.map f.continuous) (γ.map f.continuous) (h.map f) m l.toContinuousMap
    hm hl (h0.trans l.source.symm)
  let l' : Path (a.map x).val (g.val (t.map y).val) := ⟨m,h0,e.trans l.target⟩
  exact add hp W D f hf prev a t ha ht g l' hm

open JointTopology.Surgery.SDeckHomology.Spec

/-- Add the contributions over a finite set of changes of one sphere.
Each edge is tested at the original based lift. The conclusion supplies
a single lift on which the equality holds for every input class. -/
theorem sumChanges {n : ℕ} (B : Set (Fin n) → Datum M q r)
    (T : Fin n → Datum M q r) (x : S q) (y : Fin n → S q)
    (γ : ∀ i, Path (core (B ∅) x) (core (T i) (y i))) (ε : Fin n → ℤˣ)
    (edges : ∀ s i, i ∉ s → ∃ h : core (B s) x = core (B ∅) x,
      Addition (T '' s) (B s) (B (insert i s)) (T i) x (y i) ((γ i).cast h rfl) (ε i))
    {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E] {p : E → Y}
    (hp : regularCover p) (W D : Set Y) (f : C(M,Y)) (hf : range f ⊆ W)
    (a : spherePair q ⟶ liftedPair p W D)
    (t : Fin n → (spherePair q ⟶ liftedPair p W D))
    (ha : ∀ u : S q, p (a.map u).val = f (core (B ∅) u))
    (ht : ∀ i (u : S q), p ((t i).map u).val = f (core (T i) u))
    (g : Fin n → deckGroup p)
    (l : ∀ i, Path (a.map x).val ((g i).val ((t i).map (y i)).val))
    (hl : ∀ i s, p (l i s) = f (γ i s)) (s : Finset (Fin n)) :
    ∃ b : spherePair q ⟶ liftedPair p W D,
      (∀ u : S q, p (b.map u).val = f (core (B s) u)) ∧ b.map x = a.map x ∧
      ∀ z : H (spherePair q) q, pushH q b z =
        (show H (liftedPair p W D) q from pushH q a z) +
          ∑ i ∈ s, (show H (liftedPair p W D) q from
            (rep (action p (MonoidHom.id _) W D) q).asAlgebraHom
              (MonoidAlgebra.single (g i) (ε i).val) (pushH q (t i) z)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty]
    exact ⟨a,ha,rfl,fun _ => by rw [Finset.sum_empty,add_zero]⟩
  | @insert i s hi ih =>
    obtain ⟨c,hc,ec,calcC⟩ := ih
    obtain ⟨h,step⟩ := edges (s : Set (Fin n)) i hi
    have earlier : ∀ A ∈ T '' (s : Set (Fin n)), ∃ w : spherePair q ⟶ liftedPair p W D,
        ∀ u : S q, p (w.map u).val = f (core A u) := by
      rintro _ ⟨k,_,rfl⟩
      exact ⟨t k,ht k⟩
    let path := (l i).cast (congrArg Subtype.val ec) rfl
    obtain ⟨b,hb,eb,calcB⟩ := step hp W D f hf earlier c (t i) hc (ht i) (g i) path (hl i)
    rw [Finset.coe_insert]
    refine ⟨b,hb,eb.trans ec,fun z => ?_⟩
    rw [calcB,calcC,Finset.sum_insert hi,add_assoc,add_comm _ (∑ _ ∈ s, _)]

section Loops
variable {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {p : E → Y} {a b c : M} {u v w : E}

private lemma projectTrans (f : C(M,Y)) {α : Path a b} {β : Path b c}
    {l : Path u v} {m : Path v w}
    (hl : ∀ s, p (l s) = f (α s)) (hm : ∀ s, p (m s) = f (β s)) :
    ∀ s, p ((l.trans m) s) = f ((α.trans β) s) := by
  intro s
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact hl _
  · exact hm _

/-- The lift of any conjugated loop through a previously lifted
attaching sphere closes at the specified starting point. This uses
regularity, without a simple connectivity hypothesis on the sphere. -/
theorem liftPrevious (hp : regularCover p) (f : C(M,Y)) (R : Datum M q r)
    (z : S q) (σ : Path a (core R z)) (α : Path z z)
    (h : p u = f a) (r₀ : C(S q,E)) (hr : ∀ x, p (r₀ x) = f (core R x)) :
    ∃ l : Path u u, ∀ s, p (l s) = f
      ((σ.trans ((α.map (Pinch.core_cont R)).trans σ.symm)) s) := by
  obtain ⟨m,⟨hm,h0⟩,_⟩ := JointTopology.Homotopy.HCover.pathLifting E Y p hp.1
    (σ.map f.continuous).toContinuousMap u (by change p u = f (σ 0); rwa [σ.source])
  let j : Path u (m 1) := ⟨m,h0,rfl⟩
  have hj : ∀ s, p (j s) = f (σ s) := hm
  obtain ⟨g,hg⟩ := hp.2 (r₀ z) (m 1) (by
    rw [hr,show p (m 1) = f (σ 1) from hm 1,σ.target])
  let r' : C(S q,E) := ⟨fun x => g.val (r₀ x),g.val.continuous.comp r₀.continuous⟩
  let k : Path (m 1) (m 1) := (α.map r'.continuous).cast hg.symm hg.symm
  have hk (s) : p (k s) = f ((α.map (Pinch.core_cont R)) s) :=
    (g.property (r₀ (α s))).trans (hr (α s))
  have rev (s) : p (j.symm s) = f (σ.symm s) := hj (unitInterval.symm s)
  exact ⟨j.trans (k.trans j.symm),projectTrans f hj (projectTrans f hk rev)⟩

/-- Transport the signed formula across an extra turn through an earlier
summand. Such a turn need not be nullhomotopic in the original level. -/
theorem addition_insert_previous {A B T R : Datum M q r} {x y : S q} {ε : ℤˣ}
    {previous : Set (Datum M q r)} (hR : R ∈ previous) (z : S q)
    (σ : Path (core A x) (core R z)) (α : Path z z)
    (γ : Path (core A x) (core T y))
    (add : Addition previous A B T x y
      ((σ.trans ((α.map (Pinch.core_cont R)).trans σ.symm)).trans γ) ε) :
    Addition previous A B T x y γ ε := by
  intro Y E _ _ p hp W D f hf prev a t ha ht g l hl
  obtain ⟨r₁,hr⟩ := prev R hR
  let r₀ : C(S q,E) := ⟨fun u => (r₁.map u).val,
    continuous_subtype_val.comp r₁.map.hom.continuous⟩
  obtain ⟨j,hj⟩ := liftPrevious hp f R z σ α (ha x) r₀ hr
  exact add hp W D f hf prev a t ha ht g (j.trans l) (projectTrans f hj hl)

end Loops

/-- Earlier summands can change the corridor on a partially modified
sphere. Each allowed change preserves its lifted endpoint when the
previous spheres lift, even for a one-dimensional attaching sphere. -/
theorem addition_of_adjust {A B T : Datum M q r} {x y : S q} {ε : ℤˣ}
    {previous : Set (Datum M q r)} {γ η : Path (core A x) (core T y)}
    (h : BandRoundingSpec.Adjust previous _ _ γ η) :
    Addition previous A B T x y η ε → Addition previous A B T x y γ ε := by
  induction h with
  | start => exact id
  | deform _ hom ih => exact fun add => ih (addition_congr hom.symm add)
  | @prefixLoop δ _ W hw z σ α ih =>
    exact fun add => ih (addition_insert_previous hw z σ α δ add)

open scoped InnerProductSpace

/-- Identify the reflection used in the rounded model with the map
whose action on homology was computed by folding hemispheres. -/
lemma eq_signed (e : S q) (ε : ℤˣ) (ρ : spherePair q ⟶ spherePair q)
    (h : ∀ v : S q, (ρ.map v : S q).val =
      if ε = 1 then v.val else v.val - (2 * ⟪e.val, v.val⟫_ℝ) • e.val) :
    ρ = signed e ε := by
  apply P202Specs.RelativeSingularChains.PairMap.ext
  ext v
  apply Subtype.ext
  rw [h, signed]
  split
  · rfl
  · exact (Pole.flip_val e v).symm

/-- First compute the signed sum on the two lobes, then undo the
changes of path to obtain the translate selected by the original path. -/
theorem addition_of_comparison (hq : 1 ≤ q) {A B T : Datum M q r}
    {x y : S q} {ε : ℤˣ} {previous : Set (Datum M q r)}
    {γ : Path (core A x) (core T y)}
    (h : BandRoundingSpec.Comparison previous A B T x y γ ε) :
    Addition previous A B T x y γ ε := by
  obtain ⟨η,adj,e,ρ,sign,U,V,ou,ov,cov,xu,c,d,ec,ed,cx,cv,du,G,J,g₀,gu,ju,jv,jx,j₁⟩ := h
  rw [eq_signed e ε ρ sign] at du g₀
  exact addition_of_adjust adj (addition_of_pinch hq A B T x y e η ε U V ou ov cov xu
    c d ec ed cx cv du G J g₀ gu ju jv jx j₁ previous)

/-- Choose one family of corridors and thickenings for all the given
paths and signs. The same rounded footprints serve for every order of
the slides and every test in lifted relative homology. -/
theorem geometry : BandSpec.geometry := by
  intro M q r cl orient dim hq hr I J K _ _ _ T A F family sep n i j x y γ ε
  obtain ⟨arcs⟩ := BandArcs.result BandArcs.standard exteriorPaths cl orient dim hq hr
    T A F sep n i j x y γ
  obtain ⟨tubes⟩ := BandTubes.result BandArcs.standard cl orient dim hq hr
    T A F sep n i j x y γ ε arcs
  obtain ⟨B,U,empty,patches,separate,disjoint,base,edges⟩ :=
    BandRounding.result cl orient dim hq hr T A F sep n i j x y γ ε BandArcs.standard arcs tubes
  refine ⟨B,U,empty,patches,separate,disjoint,base,?_⟩
  intro s k hk C R fixedSet
  obtain ⟨other,off,route,across,h,comparison⟩ := edges s k hk
  exact ⟨other,off,route,across,h,addition_of_comparison hq comparison⟩

/-- Each path determines a translate of the target lift by lifting
from the marked source point. No lift of the path has to be given. -/
theorem liftLabel {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {p : E → Y} (hp : regularCover p) (f : C(M,Y)) {x y : M} (γ : Path x y)
    {a b : E} (ha : p a = f x) (hb : p b = f y) :
    ∃ (g : deckGroup p) (l : Path a (g.val b)), ∀ s, p (l s) = f (γ s) := by
  obtain ⟨l,⟨hl,h₀⟩,_⟩ := JointTopology.Homotopy.HCover.pathLifting E Y p hp.1
    (γ.map f.continuous).toContinuousMap a (by change p a = f (γ 0); rwa [γ.source])
  obtain ⟨g,hg⟩ := hp.2 b (l 1) (by
    rw [hb,show p (l 1) = f (γ 1) from hl 1,γ.target])
  exact ⟨g,⟨l,h₀,hg.symm⟩,hl⟩

section Rows
open scoped Classical
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (cl : ClosedSpace M) (orient : Nonempty (GEO12.Orientation M))
    (dim : 5 ≤ M.dim) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (T : I → Datum M q r) (A : J → Datum M q r) (F : K → Datum M q r)
    (sep : let D := Sum.elim T (Sum.elim A F)
           Pairwise fun i j => Disjoint (range (D i).a) (range (D j).a))
    (x : J → S q) (y : I → S q)

include cl orient dim hq hr sep in
/-- Sum the slides on all sources simultaneously, retaining a based lift
on each and the disjointness of all the framed footprints. -/
theorem finiteRows {n : ℕ} (i : Fin n → I) (j : Fin n → J)
    (γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k))))
    (ε : Fin n → ℤˣ)
    {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E] {p : E → Y}
    (hp : regularCover p) (W D : Set Y) (f : C(M,Y)) (hf : range f ⊆ W)
    (a : J → (spherePair q ⟶ liftedPair p W D))
    (t : I → (spherePair q ⟶ liftedPair p W D))
    (ha : ∀ u (v : S q), p ((a u).map v).val = f (core (A u) v))
    (ht : ∀ u (v : S q), p ((t u).map v).val = f (core (T u) v))
    (g : Fin n → deckGroup p)
    (l : ∀ k, Path ((a (j k)).map (x (j k))).val
      ((g k).val ((t (i k)).map (y (i k))).val))
    (hl : ∀ k s, p (l k s) = f (γ k s)) :
    ∃ B : J → Datum M q r,
      (let D' := Sum.elim T (Sum.elim B F)
       Pairwise fun i j => Disjoint (range (D' i).a) (range (D' j).a)) ∧
      ∀ u, ∃ b : spherePair q ⟶ liftedPair p W D,
        (∀ v : S q, p (b.map v).val = f (core (B u) v)) ∧ b.map (x u) = (a u).map (x u) ∧
        ∀ z : H (spherePair q) q, pushH q b z =
          (show H (liftedPair p W D) q from pushH q (a u) z) +
            ∑ k, if j k = u then (show H (liftedPair p W D) q from
              (rep (action p (MonoidHom.id _) W D) q).asAlgebraHom
                (single (g k) (ε k).val) (pushH q (t (i k)) z)) else 0 := by
  obtain ⟨B,_,start,_,_,disjoint,_,edge⟩ :=
    geometry cl orient dim hq hr T A F sep n i j x y γ ε
  refine ⟨B (Finset.univ : Finset (Fin n)),disjoint _,fun u => ?_⟩
  let term (k : Fin n) (z : H (spherePair q) q) : H (liftedPair p W D) q :=
    (rep (action p (MonoidHom.id _) W D) q).asAlgebraHom
      (single (g k) (ε k).val) (pushH q (t (i k)) z)
  suffices ∀ s : Finset (Fin n), ∃ b : spherePair q ⟶ liftedPair p W D,
      (∀ v : S q, p (b.map v).val = f (core (B s u) v)) ∧ b.map (x u) = (a u).map (x u) ∧
      ∀ z : H (spherePair q) q, pushH q b z =
        (show H (liftedPair p W D) q from pushH q (a u) z) +
          ∑ k ∈ s, if j k = u then term k z else 0 from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty,start]
    exact ⟨a u,ha u,rfl,fun _ => by rw [Finset.sum_empty,add_zero]⟩
  | @insert k s hk ih =>
    obtain ⟨c,hc,ec,sumC⟩ := ih
    obtain ⟨other,_,_,_,_,add⟩ := edge (s : Set (Fin n)) k hk
    rw [Finset.coe_insert]
    by_cases e : j k = u
    · subst u
      have earlier : ∀ R ∈ (fun m => T (i m)) '' (s : Set (Fin n)),
          ∃ w : spherePair q ⟶ liftedPair p W D, ∀ v : S q, p (w.map v).val = f (core R v) := by
        rintro _ ⟨m,_,rfl⟩
        exact ⟨t (i m),ht _⟩
      let l' := (l k).cast (congrArg Subtype.val ec) rfl
      obtain ⟨b,hb,eb,sumB⟩ := add hp W D f hf earlier c (t (i k)) hc (ht _) (g k) l' (hl k)
      refine ⟨b,hb,eb.trans ec,fun z => ?_⟩
      rw [sumB,sumC,Finset.sum_insert hk,ite_eq_left rfl,add_assoc,add_comm _ (∑ _ ∈ s, _)]
    · rw [other u (Ne.symm e)]
      refine ⟨c,hc,ec,fun z => ?_⟩
      rw [sumC,Finset.sum_insert hk,ite_eq_right e,zero_add]

/-- List all signed terms of all entries in one finite index type.
The sum identity works for any additive evaluation of a column. -/
theorem expandRows (c : J → I → RingOf G) :
    ∃ (n : ℕ) (i : Fin n → I) (j : Fin n → J) (g : Fin n → G) (ε : Fin n → ℤˣ),
      ∀ {U : Type} [AddCommMonoid U] (f : I → RingOf G →+ U) (u : J),
        (∑ k, if j k = u then f (i k) (single (g k) (ε k).val) else 0) =
          ∑ v, f v (c u v) := by
  choose l hl using fun z : J × I => expansion (c z.1 z.2)
  let S := Σ z : J × I, Fin (l z).length
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let w (s : S) := (l s.1).get s.2
  refine ⟨_,fun k => (e k).1.2,fun k => (e k).1.1,fun k => (w (e k)).1,
    fun k => (w (e k)).2,?_⟩
  intro U _ f u
  let term (s : S) : U :=
    if s.1.1 = u then f s.1.2 (single (w s).1 (w s).2.val) else 0
  change (∑ k, term (e k)) = _
  rw [e.sum_comp term,Fintype.sum_sigma,Fintype.sum_prod_type,Finset.sum_eq_single u]
  · apply Finset.sum_congr rfl
    intro v _
    have eq : c u v = ∑ k : Fin (l (u,v)).length,
        single ((l (u,v)).get k).1 ((l (u,v)).get k).2.val := by
      refine (hl (u,v)).trans ?_
      rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
      rfl
    rw [eq,map_sum]
    simp only [term,w,ite_true]
  · intro j _ ne
    simp [term,ne]
  · simp

/-- If the inverse image of the level is path connected, a path there
from the marked lift to any chosen translate projects to the required
path in the level. In particular this applies to its universal cover. -/
theorem pathForLabel {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {p : E → Y} (hp : regularCover p) (f : C(M,Y)) (emb : Topology.IsEmbedding f)
    [PathConnectedSpace (fullLift p (range f))] {x y : M} {a b : E}
    (ha : p a = f x) (hb : p b = f y) (g : deckGroup p) :
    ∃ (γ : Path x y) (l : Path a (g.val b)), ∀ s, p (l s) = f (γ s) := by
  have h : p (g.val b) = f y := (g.property _).trans hb
  let path := PathConnectedSpace.somePath
    (⟨a,x,ha.symm⟩ : fullLift p (range f)) ⟨g.val b,y,h.symm⟩
  let l := path.map continuous_subtype_val
  choose d hd using fun s => (show ∃ v, f v = p (l s) from (path s).property)
  have cd : Continuous d := emb.continuous_iff.mpr
    (((P202.Topology.coveringContinuous E Y p hp.1).comp l.continuous).congr
      fun s => (hd s).symm)
  exact ⟨⟨⟨d,cd⟩,emb.injective ((hd 0).trans ((congrArg p l.source).trans ha)),
    emb.injective ((hd 1).trans ((congrArg p l.target).trans h))⟩,l,fun s => (hd s).symm⟩

include cl orient dim hq hr sep y in
/-- Realize all the coefficients at once. This is a consequence of the
prescribed-path theorem in the case in which every translate is accessible
in the lifted level. The row formula uses left multiplication. -/
theorem weightedRows {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {p : E → Y} (hp : regularCover p) (W D : Set Y) (f : C(M,Y)) (hf : range f ⊆ W)
    (emb : Topology.IsEmbedding f) [PathConnectedSpace (fullLift p (range f))]
    (a : J → (spherePair q ⟶ liftedPair p W D))
    (t : I → (spherePair q ⟶ liftedPair p W D))
    (ha : ∀ u (v : S q), p ((a u).map v).val = f (core (A u) v))
    (ht : ∀ u (v : S q), p ((t u).map v).val = f (core (T u) v))
    (c : J → I → RingOf (deckGroup p)) :
    ∃ B : J → Datum M q r,
      (let D' := Sum.elim T (Sum.elim B F)
       Pairwise fun i j => Disjoint (range (D' i).a) (range (D' j).a)) ∧
      ∀ u, ∃ b : spherePair q ⟶ liftedPair p W D,
        (∀ v : S q, p (b.map v).val = f (core (B u) v)) ∧ b.map (x u) = (a u).map (x u) ∧
        ∀ z : H (spherePair q) q, pushH q b z =
          (show H (liftedPair p W D) q from pushH q (a u) z) +
            ∑ v, (show H (liftedPair p W D) q from
              (rep (action p (MonoidHom.id _) W D) q).asAlgebraHom (c u v) (pushH q (t v) z)) := by
  obtain ⟨n,i,j,g,ε,eq⟩ := expandRows c
  choose γ l hl using fun k =>
    pathForLabel hp f emb (ha (j k) (x (j k))) (ht (i k) (y (i k))) (g k)
  obtain ⟨B,disj,rows⟩ := finiteRows cl orient dim hq hr T A F sep x y i j γ ε
    hp W D f hf a t ha ht g l hl
  refine ⟨B,disj,fun u => ?_⟩
  obtain ⟨b,hb,base,total⟩ := rows u
  refine ⟨b,hb,base,fun z => ?_⟩
  let ev (v : I) : RingOf (deckGroup p) →+ H (liftedPair p W D) q := {
    toFun := fun r =>
      (rep (action p (MonoidHom.id _) W D) q).asAlgebraHom r (pushH q (t v) z)
    map_zero' := by rw [map_zero]; rfl
    map_add' := by intro r s; rw [map_add]; rfl }
  rw [total]
  exact congrArg (pushH q (a u) z + ·) (eq ev u)

end Rows

/-- At each crossing take the ordered tangent basis in the level and
the two lifted points. Reversing the order and the level orientation
gives the adjoint counts, with one common unit for all entries. -/
theorem reversedIncidence (o : GEO12.Orientation M) (σ : Equiv.Perm (Fin M.dim)) :
    ∃ e : ℤˣ, ∀ {Y E : Type} [TopologicalSpace E] (p : E → Y)
      {I J : Type} (X : I → J → Type) [∀ i j, Fintype (X i j)]
      (x : ∀ i j, X i j → M) (b : ∀ i j z, GEO12.Frame M (x i j z))
      (a t : ∀ i j, X i j → E) (g : ∀ i j, X i j → deckGroup p),
      (∀ i j z, a i j z = (g i j z).val (t i j z)) →
      ∃ s r : ∀ i j, X i j → ℤˣ,
        (∀ i j z, t i j z = ((g i j z)⁻¹).val (a i j z) ∧
          ((s i j z).val : ℝ) = o.sign _ (b i j z) ∧
          ((r i j z).val : ℝ) = -o.sign _ ((b i j z).reindex σ)) ∧
        let A : Matrix I J (RingOf (deckGroup p)) := Matrix.of fun i j =>
          ∑ z, single (g i j z) (s i j z).val
        let B : Matrix J I (RingOf (deckGroup p)) := Matrix.of fun j i =>
          ∑ z, single (g i j z)⁻¹ (r i j z).val
        ∀ j i, B j i = e.val • bar (A i j) := by
  obtain ⟨e,he⟩ := orientation M o σ
  refine ⟨e,?_⟩
  intro Y E _ p I J X _ x b a t g label
  have signs (i j) (z : X i j) : ∃ s : ℤˣ, (s.val : ℝ) = o.sign _ (b i j z) := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (o.unit _ (b i j z)) with h | h
    · exact ⟨1,by simp [h]⟩
    · exact ⟨-1,by simp [h]⟩
  choose s hs using signs
  refine ⟨s,fun i j z => e * s i j z,?_,reversal.2.1 X g s e⟩
  intro i j z
  refine ⟨(reversal.1 p _ _ _).mp (label i j z),hs i j z,?_⟩
  rw [Units.val_mul,Int.cast_mul,hs,he]

theorem result : BandSpec.result := ⟨geometry, expansion, orientation, reversal⟩

end IndexGeometry.TOP08.Bands
