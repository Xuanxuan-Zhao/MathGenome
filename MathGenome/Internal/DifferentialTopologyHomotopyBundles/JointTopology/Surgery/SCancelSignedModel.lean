import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelRimChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRadialBall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelField

noncomputable section
namespace JointTopology.Cancellation
open HandleData SurgeryData FramedFilling FlowCollar Set Filter Topology
open CancelData (Point Width Radius Y P H Q B firstRegion secondRegion)
open Radial (longitude)
open SmoothManifolds RimData FramedExpansion
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}

namespace Prepared
variable (p : Prepared J N)

def wallPoint (v : Wall (k+1) q) : Point k q :=
  ((edge p.T p.δ.val v).1,(edge p.T p.δ.val v).2,p.δ.val • v.2.val)

lemma wallLabel (v : Wall (k+1) q) : ‖(p.wallPoint v).2.2‖ ≤ p.δ.val := by
  change ‖p.δ.val • v.2.val‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg p.δ.property.1.le]
  exact mul_le_of_le_one_right p.δ.property.1.le v.2.property

lemma wallLevel (v : Wall (k+1) q) :
    Y (p.wallPoint v) ≤ 3 ∧ H p.r p.w (p.wallPoint v) = 0 := by
  have hz : ‖p.δ.val • v.2.val‖ < 1/3 :=
    (p.wallLabel v).trans_lt (by linarith [p.δ.property.2])
  have hw : p.w.val < 1/4 := by linarith [p.cut,p.small]
  have hf := (p.T.forward _ hz _ v.1.property.le).2.2.2.mp v.1.property
  rw [Radial.frontier_eq p.r p.w _ hw hz] at hf
  exact hf

/-- The same label identifies the two parametrizations throughout their
overlap, including every point of the longitude cut. -/
lemma wallComparison (v : Wall (k+1) q) :
    let x := p.wallPoint v
    (-x.2.1 - P x ≤ p.σ → p.axial x (N.a v)) ∧
    (p.w.val < -x.2.1 - P x →
      x.2.1 = 0 ∧ ∃ b : band p.T p.ρ, flat p.T p.ρ b = (x.1,x.2.2) ∧
        p.N.a b.val = N.a v) := by
  obtain ⟨z,hz,eq,ha⟩ := p.restrict v
  let b : Wall (k+1) q := (v.1,z)
  have he : edge p.T p.ρ b = edge p.T p.δ.val v := by
    change p.T.toBall (p.ρ • z.val) v.1.val = _
    rw [eq]; rfl
  have hl : longitude (p.ρ • b.2.val) (edge p.T p.ρ b) =
      -(p.wallPoint v).2.1 - P (p.wallPoint v) := by
    rw [he, show p.ρ • b.2.val = _ from eq]; rfl
  constructor
  · intro h
    obtain ⟨x,hx,hb⟩ := (p.exterior b).1.mp (hl.trans_le h)
    have be : (p.e.symm x,z) = b := Prod.ext hb.symm rfl
    have hc := p.central z x (hx.trans p.gap.le)
    dsimp only at hc
    rw [be,he,eq] at hc
    obtain ⟨w,hw,hr,hs,hd,⟨t,ht,htx,s,hs',hsx⟩,hlong,_⟩ := hc
    refine ⟨w,ha.trans hw,hr,hs,hd,⟨t/s,div_pos ht hs',?_⟩,hlong⟩
    change w.2.val = (t/s) • (edge p.T p.δ.val v).1
    rw [hsx,smul_smul,div_mul_cancel₀ _ hs'.ne',htx]
  · intro h
    let c : band p.T p.ρ := ⟨b,hz,hl.symm ▸ h⟩
    obtain ⟨_,hi,_⟩ := p.old.2.2.2
    have h0 : (edge p.T p.ρ b).2 = 0 := (hi c).2.2
    rw [he] at h0
    have hx := congrArg Prod.fst he
    exact ⟨h0,c,Prod.ext hx eq,ha.symm⟩
end Prepared

namespace SignedChart
variable (r : DRound.Rounding) (w w' : Width) (δ : Radius)

/-- Closed part of the upper disks that must actually be adjoined. -/
def fill : Set (Point k q) :=
  {x | Y x ≤ 3 ∧ H r w x ≤ 0 ∧ -w'.val ≤ Q δ x ∧ x ∈ secondRegion r w w' δ}

lemma height_bound (x : Point k q) : -x.2.1 ≤ H r w x :=
  (le_max_left _ _).trans ((r w.val w.property).choose_spec.2.2.2.2 _ _).1

lemma fill_patch : fill (k := k) (q := q) r w w' δ ⊆ LocalField.patch w w' δ := by
  intro x hx
  exact ⟨neg_nonpos.mp ((height_bound r w x).trans hx.2.1),.inr ⟨hx.1,hx.2.2.1⟩⟩

lemma slices_patch (z : V q) (hz : ‖z‖^2 ≤ δ.val^2 + w'.val)
    (y : V k × ℝ) (hy : y ∈ B r w z) :
    (y.1,y.2,z) ∈ LocalField.patch w w' δ := by
  refine ⟨neg_nonpos.mp ((height_bound r w (y.1,y.2,z)).trans hy.2),.inr ⟨hy.1,?_⟩⟩
  change -w'.val ≤ δ.val^2 - ‖z‖^2
  linarith

lemma region_union :
    secondRegion (k := k) (q := q) r w w' δ = firstRegion r w ∪ fill r w w' δ := by
  ext x
  constructor
  · intro hx
    by_cases h : 0 ≤ H r w x
    · exact .inl h
    have hy : Y x ≤ 3 := by
      by_contra hn
      exact h ((SCancelModel.outer_mem_iff r w w' δ x (lt_of_not_ge hn)).mp hx)
    refine .inr ⟨hy,(lt_of_not_ge h).le,?_,hx⟩
    change (if Y x ≤ 3 then 0 ≤ CancelData.M r w' (H r w x) (Q δ x)
      else x ∈ firstRegion r w) at hx
    rw [ite_eq_left hy] at hx
    by_contra hn
    have ht := lt_of_not_ge hn
    have hu := (r w'.val w'.property).choose_spec
    have hs : H r w x - Q δ x ≤ w'.val := by
      by_contra hh
      have hd := lt_of_not_ge hh
      rw [show CancelData.M r w' (H r w x) (Q δ x) = _ from
        (hu.2.2.2.2 _ _).2.2.1 (hd.le.trans (le_abs_self _)),
        max_eq_left (by linarith [w'.property])] at hx
      exact h hx
    have lip := hu.2.1.dist_le_mul (H r w x - Q δ x) w'.val
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,
      (hu.2.2.1 w'.val).2.2.2 (le_abs_self _),abs_of_pos w'.property,
      abs_of_nonpos (sub_nonpos.mpr hs)] at lip
    unfold CancelData.M DRound.smoothMax at hx
    linarith! [(abs_le.mp lip).2]
  · rintro (hx|hx)
    · change (if Y x ≤ 3 then 0 ≤ CancelData.M r w' (H r w x) (Q δ x)
        else x ∈ firstRegion r w)
      split
      · exact (show 0 ≤ H r w x from hx).trans ((le_max_left _ _).trans
          ((r w'.val w'.property).choose_spec.2.2.2.2 _ _).1)
      exact hx
    exact hx.2.2.2

lemma compact_fill (hw : w'.val < δ.val^2) :
    IsCompact (fill (k := k) (q := q) r w w' δ) := by
  have hc : IsClosed (fill (k := k) (q := q) r w w' δ) := by
    have cy : Continuous (@Y k q _ _) := by unfold Y; fun_prop
    have cq : Continuous (@Q k q _ _ δ) := by unfold Q; fun_prop
    have ch : Continuous (@H k q _ _ r w) :=
      (r w.val w.property).choose_spec.2.2.2.1.continuous.comp
        (show Continuous (fun x : Point k q => (-x.2.1,P x)) by unfold P Y; fun_prop)
    have hf := SCancelField.outward (k := k) (q := q) r w w' δ hw _ le_rfl
    have cl : IsClosed (secondRegion (k := k) (q := q) r w w' δ) := by
      rw [show secondRegion (k := k) (q := q) r w w' δ =
        {x | 0 ≤ CancelData.level r w w' δ x} from Set.ext fun x => (hf.2.2 x).1]
      exact isClosed_le continuous_const hf.2.1.continuous
    exact (isClosed_le cy continuous_const).inter ((isClosed_le ch continuous_const).inter
      ((isClosed_le continuous_const cq).inter cl))
  refine (isCompact_closedBall (0 : Point k q) 4).of_isClosed_subset hc ?_
  intro x hx
  have hh := (fill_patch r w w' δ hx).1
  have hy : ‖x.1‖^2 + x.2.1 ≤ 3 := hx.1
  have hz : -w'.val ≤ δ.val^2 - ‖x.2.2‖^2 := hx.2.2.1
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,
    abs_of_nonneg hh]
  exact max_le (by nlinarith) (max_le (by nlinarith [sq_nonneg ‖x.1‖])
    (by nlinarith [δ.property.1,δ.property.2]))

variable {Z : Type u} [TopologicalSpace Z] {S₀ : Manifold (d+1) .euclidean Z}
  {D₁ : Set Z} {h : Z → ℝ}

structure Frame (S₀ : Manifold (d+1) .euclidean Z) (D₁ : Set Z) (h : Z → ℝ)
    (p : Prepared J N) where
  decode : ModelData.Euclidean (d+1) ≃L[ℝ] Point k q
  e : Z → ModelData.ModelChart (d+1) .euclidean Z
  valid : ∀ i, e i ∈ S₀.smoothStructure.val
  covers : ∀ i, i ∈ (e i).source
  main : Z → Bool
  i : Z
  chosen : main i = true
  same : ∀ i j, main i = true → main j = true → e i = e j
  height : ∀ i x, x ∈ (e i).source → h x = (decode (e i x).val).2.1
  first : ∀ x ∈ (e i).source, x ∈ D₁ ↔ decode (e i x).val ∈ firstRegion p.r p.w
  flat : ∀ j x, x ∈ (e j).source → main j = false → (x ∈ D₁ ↔ h x ≤ 0)
  patch : LocalField.patch p.w p.w' p.δ ⊆
    (fun z => decode (e i z).val) '' (e i).source
  U : Set (Point k q)
  opened : IsOpen U
  contains : LocalField.patch p.w p.w' p.δ ⊆ U
  apart : ∀ j x, x ∈ (e i).source → x ∈ (e j).source →
    main j = false → decode (e i x).val ∉ U
  vertical : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source →
    (main i = false ∨ main j = false) →
    ∃ γ : ℝ → Z, ContinuousAt γ 0 ∧ γ 0 = x ∧
      HasDerivAt (fun t => (e i (γ t)).val) (decode.symm (0,1,0)) 0 ∧
      HasDerivAt (fun t => (e j (γ t)).val) (decode.symm (0,1,0)) 0

namespace Frame
variable {p : Prepared J N} (F : Frame S₀ D₁ h p)
def read (x : Z) := F.decode (F.e F.i x).val
def lift (y : Point k q) : Z := (F.e F.i).symm ⟨F.decode.symm y,Set.mem_univ _⟩

lemma lift_read {x : Z} (hx : x ∈ (F.e F.i).source) : F.lift (F.read x) = x := by
  unfold lift read
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  exact (F.e F.i).left_inv hx

lemma inPatch {y : Point k q} (hy : y ∈ LocalField.patch p.w p.w' p.δ) :
    F.lift y ∈ (F.e F.i).source ∧ F.read (F.lift y) = y := by
  obtain ⟨x,hx,rfl⟩ := F.patch hy
  change F.lift (F.read x) ∈ _ ∧ F.read (F.lift (F.read x)) = F.read x
  rw [F.lift_read hx]
  exact ⟨hx,rfl⟩

lemma continuousLift : ContinuousOn F.lift (LocalField.patch p.w p.w' p.δ) := by
  refine (F.e F.i).continuousOn_symm.comp
    (F.decode.symm.continuous.subtype_mk (fun _ => Set.mem_univ _)).continuousOn ?_
  rintro y hy
  obtain ⟨x,hx,rfl⟩ := F.patch hy
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  exact (F.e F.i).map_source hx

def enlarged : Set Z := D₁ ∪ F.lift '' fill p.r p.w p.w' p.δ

lemma added_eq : CollarExit.added F.enlarged h =
    CollarExit.added D₁ h ∪ F.lift '' fill p.r p.w p.w' p.δ := by
  ext x
  constructor
  · rintro ⟨hx|hx,hh⟩
    · exact .inl ⟨hx,hh⟩
    exact .inr hx
  rintro (⟨hx,hh⟩|⟨y,hy,rfl⟩)
  · exact ⟨.inl hx,hh⟩
  have hp := fill_patch p.r p.w p.w' p.δ hy
  obtain ⟨hs,he⟩ := F.inPatch hp
  refine ⟨.inr ⟨y,hy,rfl⟩,?_⟩
  rw [F.height _ _ hs]
  change 0 ≤ (F.read (F.lift y)).2.1
  rw [he]
  exact hp.1

lemma compact (hc : IsCompact (CollarExit.added D₁ h)) :
    IsCompact (CollarExit.added F.enlarged h) := by
  rw [F.added_eq]
  exact hc.union ((compact_fill p.r p.w p.w' p.δ (by linarith [p.thin,p.w'.property])).image_of_continuousOn
    (F.continuousLift.mono (fill_patch _ _ _ _)))

lemma lower : below D₁ h = below F.enlarged h := by
  ext x
  constructor
  · exact fun hx => ⟨.inl hx.1,hx.2⟩
  rintro ⟨hx|⟨y,hy,rfl⟩,hh⟩
  · exact ⟨hx,hh⟩
  obtain ⟨hs,he⟩ := F.inPatch (fill_patch p.r p.w p.w' p.δ hy)
  refine ⟨(F.first _ hs).mpr ?_,hh⟩
  rw [F.height _ _ hs] at hh
  exact (neg_nonneg.mpr hh).trans (height_bound p.r p.w (F.read (F.lift y)))

lemma onlyMain : F.enlarged \ D₁ ⊆ (F.e F.i).source := by
  rintro x ⟨hx|⟨y,hy,rfl⟩,hn⟩
  · exact (hn hx).elim
  exact (F.inPatch (fill_patch _ _ _ _ hy)).1

def atlas : HeightAtlas (k := k) (q := q) S₀ F.enlarged h p.r p.w p.w' p.δ where
  decode := F.decode
  e := F.e
  valid := F.valid
  covers := F.covers
  main := F.main
  same := F.same
  height := F.height
  model := by
    intro j x hx hj
    rw [F.same j F.i hj F.chosen] at hx ⊢
    rw [region_union,mem_union,← F.first x hx]
    apply or_congr_right
    constructor
    · rintro ⟨y,hy,rfl⟩
      change F.read (F.lift y) ∈ _
      rwa [(F.inPatch (fill_patch _ _ _ _ hy)).2]
    exact fun hy => ⟨F.read x,hy,F.lift_read hx⟩
  flat := by
    intro j x hx hj
    rw [← F.flat j x hx hj]
    constructor
    · rintro (h1|⟨y,hy,rfl⟩)
      · exact h1
      have hp := fill_patch p.r p.w p.w' p.δ hy
      obtain ⟨hs,he⟩ := F.inPatch hp
      exact (F.apart j _ hs hx hj (show F.read (F.lift y) ∈ F.U from he.symm ▸ F.contains hp)).elim
    exact Or.inl
  U := F.U
  opened := F.opened
  contains := F.contains
  apart := by
    intro i j x hi hj mi mj
    rw [F.same i F.i mi F.chosen] at hi ⊢
    exact F.apart j x hi hj mj
  vertical := F.vertical

lemma slices (z : V q) (hz : ‖z‖^2 ≤ p.δ.val^2 + p.w'.val)
    (y : V k × ℝ) (hy : y ∈ B p.r p.w z) :
    (y.1,y.2,z) ∈ F.read '' (F.e F.i).source :=
  F.patch (slices_patch p.r p.w p.w' p.δ z hz y hy)

lemma wallChart (v : Wall (k+1) q) :
    F.lift (p.wallPoint v) ∈ D₁ ∩ (F.e F.i).source ∧
    F.read (F.lift (p.wallPoint v)) = p.wallPoint v := by
  have hh := p.wallLevel v
  have hp : p.wallPoint v ∈ LocalField.patch p.w p.w' p.δ := by
    refine ⟨neg_nonpos.mp ((height_bound p.r p.w _).trans hh.2.le),.inr ⟨hh.1,?_⟩⟩
    exact (neg_nonpos.mpr p.w'.property.le).trans
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (p.wallLabel v) 2))
  obtain ⟨hs,he⟩ := F.inPatch hp
  refine ⟨⟨(F.first _ hs).mpr ?_,hs⟩,he⟩
  change F.read (F.lift (p.wallPoint v)) ∈ firstRegion p.r p.w
  rw [he]
  exact hh.2.ge

end Frame

variable {A : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
    {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}

/-- Two local boundary formulas suffice. The first uses longitude through
the seam. The second uses the open chart on the remaining flat disk. -/
def assemble (F : Frame S₀ D₁ h p) (R : Realization S₀ D₁ h L C.W D.W)
    (hc : IsCompact (CollarExit.added D₁ h))
    (hg : ∀ x, R.lower.put (R.ground.i x) = C.outgoing.map x)
    (ho : R.upper.put '' (CollarExit.added D₁ h ∩ frontier D₁) = range D.outgoing.map)
    (hi : ∀ x, R.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old)
    (hem : IsOpenEmbedding (D₁.domRestrict R.upper.put))
    (axis : ∀ x : Point k q, ‖x.2.2‖ ≤ p.δ.val → Y x ≤ 3 → H p.r p.w x = 0 →
      -x.2.1 - P x ≤ p.σ → ∀ y, p.axial x y → R.upper.put (F.lift x) = D.outgoing.map y)
    (disk : ∀ b : band p.T p.ρ,
      p.σ < longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) →
      ‖(flat p.T p.ρ b).2‖ ≤ p.δ.val →
      R.upper.put (F.lift ((flat p.T p.ρ b).1,0,(flat p.T p.ρ b).2)) =
        D.outgoing.map (p.N.a b.val)) : SignedModel S p where
  Z := Z
  S₀ := S₀
  h := h
  D₁ := D₁
  D₂ := F.enlarged
  sub := subset_union_left
  below_eq := F.lower
  atlas := F.atlas
  compact := F.compact hc
  R₁ := R
  ground := hg
  outgoing := ho
  incoming := hi
  embedding := hem
  flat := F.flat
  i := F.i
  main := F.chosen
  first := F.first
  diff := F.onlyMain
  patch := F.patch
  slices := F.slices
  wall := by
    intro v
    obtain ⟨hs,he⟩ := F.wallChart v
    refine ⟨_,hs,he,?_⟩
    obtain ⟨ha,hb⟩ := p.wallComparison v
    rcases le_or_gt (-(p.wallPoint v).2.1 - P (p.wallPoint v)) p.σ with hcut|hcut
    · exact axis _ (p.wallLabel v) (p.wallLevel v).1 (p.wallLevel v).2 hcut _ (ha hcut)
    obtain ⟨h0,b,hb,ha'⟩ := hb (by linarith [p.cut,p.w.property])
    have hz : (edge p.T p.ρ b.val).2 = 0 := by
      obtain ⟨_,hi',_⟩ := p.old.2.2.2
      exact (hi' b).2.2
    have hl : p.σ < longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) := by
      have hfst := congrArg Prod.fst hb
      have hsnd := congrArg Prod.snd hb
      have eq : edge p.T p.ρ b.val = ((p.wallPoint v).1,(p.wallPoint v).2.1) :=
        Prod.ext hfst (hz.trans h0.symm)
      rw [eq,show p.ρ • b.val.2.val = (p.wallPoint v).2.2 from hsnd]
      exact hcut
    have hd := disk b hl (by rw [hb]; exact p.wallLabel v)
    rw [hb,ha'] at hd
    change R.upper.put (F.lift ((p.wallPoint v).1,0,(p.wallPoint v).2.2)) = _ at hd
    rwa [← h0] at hd

/-- On the unchanged free sheet the axial rule recovers the literal marked
block of the given step. This includes its belt, where the direction is zero. -/
lemma axial_block {x : Point k q} {y : M.X} (ha : p.axial x y)
    (hy : Y x ≤ 3) (hp : P x = 0) (hh : 0 ≤ x.2.1) :
    ∃ v : Wall (q+1) k, D.outgoing.map y = S.glue.block (free v) ∧
      FirstChart.block p.axes (v.2.val,v.1.val) = x := by
  obtain ⟨v,rfl,_,hs,hd,⟨t,ht,he⟩,hl⟩ := ha
  have hY : Y x = 3 - Real.sqrt (1 - ‖x.2.2‖^2) := by
    unfold P at hp
    rw [show 1 - ‖x.2.2‖^2 = (3-Y x)^2 by nlinarith,Real.sqrt_sq (sub_nonneg.mpr hy)]
    ring
  have hD := hd.trans hY.symm
  have hpos : 0 < Y x := by linarith [p.large v.1.val]
  unfold long at hl
  rw [hD,hp,sub_zero] at hl
  have hn : ‖v.2.val‖ ≤ 1 := by
    have hb := nonpos_of_mul_nonpos_right (hl.trans_le (neg_nonpos.mpr hh)) hpos
    nlinarith
  let w : Wall (q+1) k := (v.1,⟨v.2.val,hn⟩)
  have hw : p.j v = S.endMap.insert w := p.extendsFree w
  refine ⟨w,by rw [hw,S.newEnd],?_⟩
  have hx : Real.sqrt (Y x) • v.2.val = x.1 := by
    by_cases hz : x.1 = 0
    · rw [he,hz,smul_zero,smul_zero]
    have hn' : Y x * ‖v.2.val‖^2 = ‖x.1‖^2 := by
      linarith [show Y x = ‖x.1‖^2 + x.2.1 from rfl]
    rw [he,norm_smul,Real.norm_of_nonneg ht.le,mul_pow,← mul_assoc] at hn'
    have h1 : Y x * t^2 = 1 :=
      mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)) (hn'.trans (one_mul _).symm)
    have h2 : (Real.sqrt (Y x) * t)^2 = 1 := by
      rw [mul_pow,Real.sq_sqrt hpos.le,h1]
    have h3 : Real.sqrt (Y x) * t = 1 := by
      nlinarith [mul_pos (Real.sqrt_pos.mpr hpos) ht]
    rw [he,smul_smul,h3,one_smul]
  change (Real.sqrt (3 + (p.axes.split v.1.val).1) • v.2.val,
    (3 + (p.axes.split v.1.val).1) * (1 - ‖v.2.val‖^2), (p.axes.split v.1.val).2) = x
  have eq : 3 + (p.axes.split v.1.val).1 = Y x := by rw [hs,hY]; rfl
  rw [eq,hx,show Y x * (1 - ‖v.2.val‖^2) = x.2.1 by linarith,hs]

/-- Beyond the longitude cut the old boundary point is outside both the foot
and the closed portion of the extended free chart used in the comparison. -/
lemma exterior_old (b : band p.T p.ρ)
    (hb : p.σ < longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val)) :
    ∃ x : complement a, x.val ∉ range a.a ∧
      D.outgoing.map (p.N.a b.val) = S.glue.old (C.outgoing.map x.val) ∧
      ∀ v, S.endMap.keep x = p.j v → p.σ < long p.D v.1 v.2.val := by
  obtain ⟨i,hi,_⟩ := p.old.2.2.2
  obtain ⟨he,hx,_⟩ := hi b
  exact ⟨i b,hx,by rw [← he,S.oldEnd],fun v hv =>
    ((p.exterior b.val).2 hb).2 v (he.symm.trans hv)⟩

end SignedChart

namespace Prepared
variable (p : Prepared J N)

lemma axial_unique {x : Point k q} {y y' : M.X} (h : p.axial x y)
    (h' : p.axial x y') : y = y' := by
  obtain ⟨v,rfl,_,hv,_,⟨t,ht,et⟩,hl⟩ := h
  obtain ⟨u,rfl,_,hu,_,⟨s,hs,es⟩,hl'⟩ := h'
  have he : v.1 = u.1 := Subtype.ext (p.axes.split.injective (hv.trans hu.symm))
  have hd := hl.trans hl'.symm
  unfold long at hd
  rw [he] at hd
  have hp : 0 < p.D u.1.val := by linarith [p.large u.1.val]
  have hn := mul_left_cancel₀ hp.ne' hd
  refine congrArg p.j (Prod.ext he (Subtype.ext ?_))
  rw [et,es]
  by_cases hz : x.1 = 0
  · simp [hz]
  rw [et,es,norm_smul,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg hs.le,
    mul_pow,mul_pow] at hn
  have hsq := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    (show t^2 * ‖x.1‖^2 = s^2 * ‖x.1‖^2 by linarith)
  rw [show t = s by nlinarith]

/-- The comparison is an equality on a neighborhood in the full flat
coordinates, on both sides of the cut. The margin m-l is essential. -/
lemma cut_germ (b : band p.T p.ρ)
    (hb : longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) ≤ p.σ) :
    ∀ᶠ z in 𝓝 (flat p.T p.ρ b), ∃ c : band p.T p.ρ, flat p.T p.ρ c = z ∧
      ∀ y, p.axial (z.1,0,z.2) y ↔ y = p.N.a c.val := by
  obtain ⟨x,hx,he⟩ := (p.exterior b.val).1.mp hb
  have hm := hx.trans_lt p.gap
  have ht : x ∈ p.e.target := p.target ⟨x,hm.le.trans p.unit.le⟩ hm.le
  have hs : b.val.1 ∈ p.e.source := he.symm ▸ p.e.map_target ht
  have h0 : ‖p.e b.val.1‖ < p.m := by rw [he,p.e.right_inv ht]; exact hm
  have cf : Continuous (fun c : band p.T p.ρ => c.val.1) := continuous_subtype_val.fst
  have ce : ContinuousAt (fun c : band p.T p.ρ => p.e c.val.1) b :=
    (p.e.continuousAt hs).comp (f := fun c : band p.T p.ρ => c.val.1) cf.continuousAt
  have hopen := p.old.2.1
  rw [← hopen.map_nhds_eq b, eventually_map]
  filter_upwards [cf.continuousAt.eventually (p.e.open_source.eventually_mem hs),
    ce.norm.eventually (gt_mem_nhds h0)] with c hc hcm
  refine ⟨c,rfl,?_⟩
  have ha : p.axial ((flat p.T p.ρ c).1,0,(flat p.T p.ρ c).2) (p.N.a c.val) := by
    have hw := p.central c.val.2 (p.e c.val.1) hcm.le
    dsimp only at hw
    rw [p.e.left_inv hc,Prod.mk.eta] at hw
    obtain ⟨v,hv,hr,hsp,hd,⟨t,ht',et,s,hs',es⟩,hl,_⟩ := hw
    obtain ⟨_,hi,_⟩ := p.old.2.2.2
    have hzero := (hi c).2.2
    unfold longitude at hl
    rw [hzero] at hl
    refine ⟨v,hv,hr,hsp,hd,⟨t/s,div_pos ht' hs',?_⟩,hl⟩
    change v.2.val = (t/s) • (edge p.T p.ρ c.val).1
    rw [es,smul_smul,div_mul_cancel₀ _ hs'.ne',et]
  exact fun y => ⟨fun h => p.axial_unique h ha,fun h => h.symm ▸ ha⟩

end Prepared
end JointTopology.Cancellation

namespace JointTopology.Cancellation.SignedChart
open Set Topology Filter
universe u v

namespace UnionSpace
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set Y} {f : U → X}

private def joinRel (f : U → X) : X ⊕ Y → X ⊕ Y → Prop
  | .inl a, .inl b => a = b
  | .inr a, .inr b => a = b
  | .inl x, .inr y | .inr y, .inl x => ∃ a : U, f a = x ∧ a.val = y

private def joinSetoid (hf : IsOpenEmbedding f) : Setoid (X ⊕ Y) where
  r := joinRel f
  iseqv := by
    constructor
    · rintro (x|y) <;> rfl
    · rintro (x|y) (a|b) h <;> simp only [joinRel] at * <;> first | assumption | exact h.symm
    · rintro (a|a) (b|b) (c|c) h g <;> simp only [joinRel] at *
      all_goals try subst_vars; first | assumption | rfl
      · obtain ⟨x,rfl,rfl⟩ := h
        obtain ⟨y,rfl,he⟩ := g
        rw [Subtype.ext he]
      · obtain ⟨x,rfl,rfl⟩ := h
        obtain ⟨y,he,rfl⟩ := g
        rw [hf.injective he]

theorem existsUnion [T2Space X] [T2Space Y] [SecondCountableTopology X]
    [SecondCountableTopology Y] (hu : IsOpen U) (hf : IsOpenEmbedding f)
    (hc : IsClosed (range (fun a : U => (f a,a.val)))) : Nonempty (UnionSpace f) := by
  let Z := Quotient (joinSetoid hf)
  let π : X ⊕ Y → Z := Quotient.mk _
  let l : X → Z := π ∘ Sum.inl
  let r : Y → Z := π ∘ Sum.inr
  have q : IsQuotientMap π := isQuotientMap_quotient_mk'
  have li : Function.Injective l := fun _ _ h => Quotient.exact h
  have ri : Function.Injective r := fun _ _ h => Quotient.exact h
  have eq (x y) : l x = r y ↔ ∃ a : U, f a = x ∧ a.val = y :=
    ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
  have lo : IsOpenMap l := by
    intro s hs
    rw [← q.isCoinducing.isOpen_preimage,isOpen_sum_iff]
    change IsOpen (l ⁻¹' (l '' s)) ∧ IsOpen (r ⁻¹' (l '' s))
    rw [preimage_image_eq _ li]
    refine ⟨hs,?_⟩
    have h : r ⁻¹' (l '' s) = Subtype.val '' (f ⁻¹' s) := by
      ext y
      simp only [mem_preimage,mem_image,eq]
      constructor
      · rintro ⟨_,hx,a,rfl,ha⟩
        exact ⟨a,hx,ha⟩
      · rintro ⟨a,hx,ha⟩
        exact ⟨_,hx,a,rfl,ha⟩
    rw [h]
    exact hu.isOpenMap_subtype_val _ (hs.preimage hf.continuous)
  have ro : IsOpenMap r := by
    intro s hs
    rw [← q.isCoinducing.isOpen_preimage,isOpen_sum_iff]
    change IsOpen (l ⁻¹' (r '' s)) ∧ IsOpen (r ⁻¹' (r '' s))
    rw [preimage_image_eq _ ri]
    refine ⟨?_,hs⟩
    have h : l ⁻¹' (r '' s) = f '' (Subtype.val ⁻¹' s) := by
      ext x
      simp only [mem_preimage,mem_image]
      constructor
      · rintro ⟨y,hy,h⟩
        obtain ⟨a,ha,rfl⟩ := (eq x y).mp h.symm
        exact ⟨a,hy,ha⟩
      · rintro ⟨a,hy,rfl⟩
        exact ⟨_,hy,((eq _ _).mpr ⟨a,rfl,rfl⟩).symm⟩
    rw [h]
    exact hf.isOpenMap _ (hs.preimage continuous_subtype_val)
  have oq : IsOpenQuotientMap π := ⟨q.surjective,q.continuous,isOpenMap_sum.mpr ⟨lo,ro⟩⟩
  have ht : T2Space Z := by
    apply (t2Space_iff_of_isOpenQuotientMap oq).mpr
    let T : Set ((X ⊕ Y) × (X ⊕ Y)) :=
      Prod.map Sum.inl Sum.inr '' range (fun a : U => (f a,a.val))
    have ct : IsClosed T :=
      (IsClosedEmbedding.inl.prodMap IsClosedEmbedding.inr).isClosedMap _ hc
    have e : {z : (X ⊕ Y) × (X ⊕ Y) | π z.1 = π z.2} =
        diagonal _ ∪ T ∪ Prod.swap ⁻¹' T := by
      ext ⟨x,y⟩
      have h (a b : X ⊕ Y) : π a = π b ↔ joinRel f a b :=
        ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
      cases x <;> cases y <;>
        simp [h,joinRel,diagonal,T,Prod.ext_iff]
    rw [e]
    exact (isClosed_diagonal.union ct).union (ct.preimage continuous_swap)
  refine ⟨Z,ht,oq.secondCountableTopology,l,r,
    .of_continuous_injective_isOpenMap (q.continuous.comp continuous_inl) li lo,
    .of_continuous_injective_isOpenMap (q.continuous.comp continuous_inr) ri ro,eq,?_⟩
  intro z
  obtain ⟨x|y,rfl⟩ := q.surjective z
  · exact .inl ⟨x,rfl⟩
  exact .inr ⟨y,rfl⟩
end UnionSpace

/-- Agreement of heights puts every limit of the overlap graph back
inside the domain on which the transition is defined. -/
theorem graphClosed {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] {U : Set Y} (hu : IsOpen U) (f : U → X) (hf : Continuous f)
    {s : X → ℝ} {t : Y → ℝ} (hs : Continuous s) (ht : Continuous t)
    (agree : ∀ a, s (f a) = t a.val) (inside : ∀ x y, s x = t y → y ∈ U) :
    IsClosed (range (fun a : U => (f a,a.val))) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨x,y⟩ h
  by_cases he : s x = t y
  · let a : U := ⟨y,inside x y he⟩
    let j : X × U → X × Y := Prod.map id Subtype.val
    have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap hu.isOpenEmbedding_subtypeVal
    have hn : x ≠ f a := fun e => h ⟨a,Prod.ext e.symm rfl⟩
    change _ ∈ 𝓝 (j (x,a))
    rw [← hj.map_nhds_eq,mem_map]
    have ho : IsOpen {z : X × U | z.1 ≠ f z.2} :=
      (isClosed_eq continuous_fst (hf.comp continuous_snd)).isOpen_compl
    filter_upwards [ho.mem_nhds (show (x,a) ∈ _ from hn)] with z hz
    rintro ⟨b,hb⟩
    exact hz (by rw [← hj.injective (show j (f b,b) = j z from hb)])
  · have ho : IsOpen {z : X × Y | s z.1 ≠ t z.2} :=
      (isClosed_eq (hs.comp continuous_fst) (ht.comp continuous_snd)).isOpen_compl
    filter_upwards [ho.mem_nhds (show (x,y) ∈ _ from he)] with z hz
    rintro ⟨b,rfl⟩
    exact hz (agree b)

open HandleData SurgeryData SmoothManifolds
open CancelData (Point Width Radius P Q Y H firstRegion)
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}

namespace PlaneChart
variable {p : Prepared J N} (B : PlaneChart p)

variable (w : B.WidthChoice)
namespace WidthChoice

variable {B}

lemma transitionOpen : IsOpenEmbedding w.transition := by
  have hp : IsOpenEmbedding w.pair := by
    apply IsOpenEmbedding.of_comp w.pair
      (B.opened.isOpenEmbedding_subtypeVal.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
    exact (splitHeight k q).isOpenEmbedding.comp (w.mainOpen.isOpenEmbedding_subtypeVal.comp
      w.overlapOpen.isOpenEmbedding_subtypeVal)
  exact (B.product.1.prodMap IsOpenEmbedding.id).comp hp

lemma glued : Nonempty (UnionSpace w.transition) := by
  let := L.smooth.topologicalManifold.hausdorff
  let := L.smooth.topologicalManifold.secondCountable
  apply UnionSpace.existsUnion w.overlapOpen w.transitionOpen
  exact graphClosed w.overlapOpen w.transition w.transitionOpen.continuous
    (s := fun x => x.2.val) (t := fun y => y.val.2.1)
    continuous_snd.subtype_val continuous_subtype_val.snd.fst (fun _ => rfl)
    (fun x y e => e.symm.trans_lt x.2.property.2)

end WidthChoice

lemma patchCompact : IsCompact (LocalField.patch (k := k) (q := q) p.w p.w' p.δ) := by
  have cP : Continuous (@P k q _ _) := by unfold P Y; fun_prop
  have cY : Continuous (@Y k q _ _) := by unfold Y; fun_prop
  have cQ : Continuous (@Q k q _ _ p.δ) := by unfold Q; fun_prop
  refine (isCompact_closedBall (0 : Point k q) 6).of_isClosed_subset
    ((isClosed_le continuous_const continuous_snd.fst).inter
      ((isClosed_le continuous_const cP).union ((isClosed_le cY continuous_const).inter
        (isClosed_le continuous_const cQ)))) ?_
  rintro x ⟨hh,h⟩
  have bounds : Y x ≤ 6 ∧ ‖x.2.2‖ ≤ 6 := by
    rcases h with h|⟨hy,hz⟩
    · change -p.w.val ≤ 1 - (Y x - 3)^2 - ‖x.2.2‖^2 at h
      have hw : p.w.val < 1 := by linarith [p.cut,p.small]
      exact ⟨by nlinarith [sq_nonneg ‖x.2.2‖],by nlinarith [sq_nonneg (Y x - 3)]⟩
    · change -p.w'.val ≤ p.δ.val^2 - ‖x.2.2‖^2 at hz
      exact ⟨by linarith,by nlinarith [p.thin,p.δ.property.1,p.δ.property.2]⟩
  have he : ‖x.1‖^2 + x.2.1 ≤ 6 := bounds.1
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,
    abs_of_nonneg hh]
  exact max_le (by nlinarith) (max_le (by linarith [sq_nonneg ‖x.1‖]) bounds.2)

lemma widthExists : Nonempty B.WidthChoice := by
  let K : Set (Point k q) := LocalField.patch p.w p.w' p.δ ∩ (horizontal ⁻¹' B.U)ᶜ
  have ck : IsCompact K := (patchCompact (p := p)).inter_right
    (B.opened.preimage (show Continuous (@horizontal k q) by unfold horizontal; fun_prop)).isClosed_compl
  have hc := (ck.image continuous_snd.fst).isClosed
  have hz : (0:ℝ) ∈ (Prod.fst ∘ Prod.snd '' K)ᶜ := by
    rintro ⟨x,⟨hx,hn⟩,e⟩
    exact hn (B.room x hx e)
  obtain ⟨a,b,ha,hb,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (hc.isOpen_compl.mem_nhds hz)
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hb
  refine ⟨b,hb.2,?_⟩
  intro x hx he
  by_contra hn
  exact hs ⟨ha.1.trans hx.1,he⟩ ⟨x,⟨hx,hn⟩,rfl⟩

variable {B} {w : B.WidthChoice} (G : UnionSpace w.transition)

namespace Domain
open CollarExit FlowCollar

lemma height_cont : Continuous (height G) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases G.cover z with ⟨x,rfl⟩|⟨y,rfl⟩
  · rw [ContinuousAt,← G.oldOpen.map_nhds_eq,tendsto_map'_iff]
    simp only [Function.comp_def,height_old]
    exact continuous_snd.subtype_val.continuousAt
  rw [ContinuousAt,← G.chartOpen.map_nhds_eq,tendsto_map'_iff]
  simp only [Function.comp_def,height_chart]
  exact continuous_subtype_val.snd.fst.continuousAt

def zero (x : L.X) : G.Z := G.old (x,⟨0,neg_lt_zero.mpr w.pos,w.pos⟩)

lemma zero_injective : Function.Injective (zero G) :=
  fun _ _ h => congrArg Prod.fst (G.oldOpen.injective h)

lemma zero_cont : Continuous (zero G) :=
  G.oldOpen.continuous.comp (continuous_id.prodMk continuous_const)

lemma first_chart (y : w.main) :
    G.chart y ∈ first G ↔ y.val ∈ firstRegion p.r p.w := by
  unfold first
  rw [mem_union,G.chartOpen.injective.mem_set_image,mem_ofPred_eq,height_chart]
  exact or_iff_right_of_imp fun h => (neg_nonneg.mpr h).trans (height_bound _ _ _)

lemma low_old {z : G.Z} (hz : height G z < w.ε) : z ∈ range G.old := by
  rcases G.cover z with h|⟨y,rfl⟩
  · exact h
  rw [height_chart] at hz
  exact ⟨_,(G.meet _ _).mpr ⟨⟨y,hz⟩,rfl,rfl⟩⟩

lemma base_eq : range (zero G) = base (first G) (height G) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    have h : height G (zero G x) = 0 := height_old _ _
    exact ⟨.inl h.le,h⟩
  rintro ⟨_,h⟩
  obtain ⟨x,rfl⟩ := low_old G (h.trans_lt w.pos)
  rw [height_old] at h
  exact ⟨x.1,congrArg G.old (Prod.ext rfl (Subtype.ext h.symm))⟩

lemma below_eq : below (first G) (height G) = G.old '' {x | x.2.val ≤ 0} := by
  ext z
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨x,rfl⟩ := low_old G (h.trans_lt w.pos)
    exact ⟨x,(height_old G x).symm.trans_le h,rfl⟩
  rintro ⟨x,h,rfl⟩
  have e := (height_old G x).trans_le h
  exact ⟨.inl e,e⟩

end Domain

namespace Domain
open CollarExit
lemma active {x : Point k q} (hh : 0 < x.2.1) (hx : x ∈ firstRegion p.r p.w) :
    x ∈ LocalField.patch p.w p.w' p.δ := by
  refine ⟨hh.le,.inl ?_⟩
  by_contra hn
  have h := lt_of_not_ge hn
  have hu := (p.r p.w.val p.w.property).choose_spec
  change 0 ≤ CancelData.M p.r p.w (-x.2.1) (P x) at hx
  by_cases hd : p.w.val ≤ -x.2.1 - P x
  · rw [show CancelData.M p.r p.w (-x.2.1) (P x) = _ from
        (hu.2.2.2.2 _ _).2.2.1 (hd.trans (le_abs_self _)),
        max_eq_left (by linarith [p.w.property])] at hx
    linarith
  have lip := hu.2.1.dist_le_mul (-x.2.1 - P x) p.w.val
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,
    (hu.2.2.1 p.w.val).2.2.2 (le_abs_self _),abs_of_pos p.w.property,
    abs_of_nonpos (by linarith : -x.2.1 - P x - p.w.val ≤ 0)] at lip
  unfold CancelData.M DRound.smoothMax at hx
  linarith! [(abs_le.mp lip).2]

def core : Set G.Z :=
  G.chart '' {x | x.val ∈ LocalField.patch p.w p.w' p.δ}

lemma coreCompact : IsCompact (core G) := by
  apply IsCompact.image _ G.chartOpen.continuous
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' {x : w.main | x.val ∈ LocalField.patch p.w p.w' p.δ} =
      LocalField.patch p.w p.w' p.δ := by
    exact Set.Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx)
      (fun y hy => ⟨⟨y,w.patchMain hy⟩,hy,rfl⟩)
  rw [he]
  exact patchCompact

lemma outside {z : G.Z} (hz : z ∉ core G) : z ∈ first G ↔ height G z ≤ 0 := by
  constructor
  · rintro (h|⟨x,hx,rfl⟩)
    · exact h
    rw [height_chart]
    exact le_of_not_gt fun h => hz ⟨x,active h hx,rfl⟩
  exact Or.inl

lemma compact : IsCompact (added (first G) (height G)) := by
  let := L.closed.1
  have hc : IsCompact (base (first G) (height G)) := by
    rw [← base_eq]
    exact isCompact_range (zero_cont G)
  let T : Set w.main := {x | x.val ∈ LocalField.patch p.w p.w' p.δ}
  have ht : IsCompact T := G.chartOpen.isEmbedding.isCompact_iff.mpr (coreCompact G)
  have hH : Continuous (@H k q _ _ p.r p.w) :=
    (p.r p.w.val p.w.property).choose_spec.2.2.2.1.continuous.comp
      (show Continuous (fun x : Point k q => (-x.2.1,P x)) by unfold P Y; fun_prop)
  have he : added (first G) (height G) = base (first G) (height G) ∪
      G.chart '' (T ∩ {x | 0 ≤ H p.r p.w x.val}) := by
    ext z
    constructor
    · rintro ⟨hz,hh⟩
      rcases hh.eq_or_lt with h|h
      · exact .inl ⟨hz,h.symm⟩
      rcases hz with h'|⟨x,hx,rfl⟩
      · exact (h.not_ge h').elim
      rw [height_chart] at h
      exact .inr ⟨x,⟨active h hx,hx⟩,rfl⟩
    rintro (⟨hz,hh⟩|⟨x,⟨hx,hh⟩,rfl⟩)
    · exact ⟨hz,hh.ge⟩
    exact ⟨.inr ⟨x,hh,rfl⟩,hx.1.trans_eq (height_chart G x).symm⟩
  rw [he]
  exact hc.union ((ht.inter_right (isClosed_le continuous_const
    (hH.comp continuous_subtype_val))).image G.chartOpen.continuous)

end Domain

namespace Atlas
open InteriorInverse
open scoped ContDiff
local notation "E" => ModelData.Euclidean
variable {m : ℕ} {s : Set (E m)} {z : s}
  {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

def decode (_p : Prepared J N) : E (d+1) ≃L[ℝ] Point k q :=
  (LinearEquiv.ofFinrankEq _ _ (by
    simp [Point,V,Module.finrank_prod]
    have := a.dim
    omega)).toContinuousLinearEquiv

def plane (_p : Prepared J N) : E d ≃L[ℝ] V k × V q :=
  (LinearEquiv.ofFinrankEq _ _ (by
    simp [V,Module.finrank_prod]
    have := a.dim
    omega)).toContinuousLinearEquiv

def combine (p : Prepared J N) : (E d × ℝ) ≃L[ℝ] E (d+1) :=
  ((plane p).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    ((splitLinear k q).symm.trans (decode p).symm)

abbrev Chart (G : UnionSpace w.transition) := ModelChart (d+1) .euclidean G.Z
abbrev Base (L : Closed d) := ModelChart d L.kind L.X

def toModel (n : ℕ) : E n ≃ₜ ModelSpace n .euclidean := (Homeomorph.Set.univ _).symm

def primary : Chart G :=
  ((modelRead G).trans w.mainOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph).trans
    ((decode p).symm.toHomeomorph.trans (toModel _)).toOpenPartialHomeomorph

lemma primary_source : (primary G).source = (modelRead G).source := by
  ext x
  change (x ∈ (modelRead G).source ∧ modelRead G x ∈ Set.univ) ∧
    (modelRead G x).val ∈ Set.univ ↔ _
  simp

lemma primary_apply (x : G.Z) :
    (primary G x).val = (decode p).symm (modelRead G x).val := rfl

lemma primary_test : DGlue.Tests (plots G) (primary G) := by
  intro m s f z hz
  rw [primary_source] at hz
  change _ ↔ ContinuousAt f z ∧ Good z ((decode p).symm ∘ (fun y => (modelRead G (f y)).val))
  rw [goodEquiv]
  exact ⟨fun h => ⟨h.1,h.2.1 hz⟩,fun h => ⟨h.1,fun _ => h.2,
    fun ho => (overlap_test G h.1 hz ho).mp h.2⟩⟩

def timeChart (w : B.WidthChoice) : OpenPartialHomeomorph (Ioo (-w.ε) w.ε) ℝ :=
  letI : Nonempty (Ioo (-w.ε) w.ε) := ⟨⟨0,neg_lt_zero.mpr w.pos,w.pos⟩⟩
  isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph

def flat (c : Base L) : Chart G :=
  ((oldRead G).trans ((ambientChart c).prod (timeChart w))).trans
    ((combine p).toHomeomorph.trans (toModel _)).toOpenPartialHomeomorph

lemma flat_source (c : Base L) (x : G.Z) :
    x ∈ (flat G c).source ↔ x ∈ (oldRead G).source ∧
      (oldRead G x).1 ∈ (ambientChart c).source := by
  change (x ∈ (oldRead G).source ∧
    ((oldRead G x).1 ∈ (ambientChart c).source ∧ (oldRead G x).2 ∈ Set.univ)) ∧
    ((c (oldRead G x).1).val,(oldRead G x).2.val) ∈ Set.univ ↔ _
  simp

lemma flat_apply (c : Base L) (x : G.Z) :
    (flat G c x).val = combine p ((c (oldRead G x).1).val,(oldRead G x).2.val) := rfl

lemma flat_test (c : Base L) (hc : c ∈ L.smooth.smoothStructure.val) :
    DGlue.Tests (plots G) (flat G c) := by
  intro m s f z hz
  obtain ⟨ho,hh⟩ := (flat_source G c _).mp hz
  have ht := DGlue.testChart L.smooth hc s (fun y => (oldRead G (f y)).1) z hh.1
  change _ ↔ ContinuousAt f z ∧ Good z (combine p ∘
    (fun y => ((c (oldRead G (f y)).1).val,(oldRead G (f y)).2.val)))
  rw [goodEquiv,goodPair]
  constructor
  · intro h
    have hs := h.2.2 ho
    exact ⟨h.1,(ht.mp hs.1).2,hs.2⟩
  rintro ⟨hf,hc',hg⟩
  have hs : stripPlots s (oldRead G ∘ f) z :=
    ⟨ht.mpr ⟨((oldRead G).continuousAt ho |>.comp hf).fst,hc'⟩,hg⟩
  exact ⟨hf,fun hm => (overlap_test G hf hm ho).mpr hs,fun _ => hs⟩

lemma flat_cover {x : G.Z} (hx : x ∈ (oldRead G).source) :
    ∃ c ∈ L.smooth.smoothStructure.val, x ∈ (flat G c).source := by
  obtain ⟨c,hc,hy⟩ := L.smooth.smoothStructure.property.1.1 (oldRead G x).1
  refine ⟨c,hc,(flat_source G c x).mpr ⟨hx,hy,?_⟩⟩
  apply not_not.mp
  intro hn
  exact L.closed.2.subset (show (oldRead G x).1 ∈ boundary L.smooth from
    ⟨c,hc,hy,(mem_modelFace_iff_not_mem_interior _).mpr hn⟩)

/-- The smooth structure contains all charts with the common test.
This includes further open restrictions of our flat charts. -/
def tested : Set (Chart G) := {c | DGlue.Tests (plots G) c}

lemma covers : AtlasData.IsAtlas (tested G) := by
  intro x
  rcases G.cover x with ho|hm
  · rw [← old_source] at ho
    obtain ⟨c,hc,hx⟩ := flat_cover G ho
    exact ⟨_,flat_test G c hc,hx⟩
  exact ⟨_,primary_test G,by rwa [primary_source,model_source]⟩

lemma smoothSpace :
    ∃ S₀ : Manifold (d+1) .euclidean G.Z, tested G ⊆ S₀.smoothStructure.val ∧
      ∀ {m : ℕ} (s : Set (E m)) (f : s → G.Z) (z : s),
        charts S₀ s f z ↔ plots G s f z := by
  obtain ⟨S₀,sub,_,tests⟩ := DGlue.assemble (plots G) ∅ (covers G) (fun _ h => h)
    (by intro c hc x hx; exact iff_of_false id id)
    (by intro _ _ _ _ x hx; exact hx.elim)
  exact ⟨S₀,sub,tests⟩

open Domain
lemma primary_height (x : G.Z) (hx : x ∈ (primary G).source) :
    height G x = (decode p (primary G x).val).2.1 := by
  rw [primary_source,model_source] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [height_chart,primary_apply,model_chart,ContinuousLinearEquiv.apply_symm_apply]

lemma primary_first (x : G.Z) (hx : x ∈ (primary G).source) :
    x ∈ first G ↔ decode p (primary G x).val ∈ firstRegion p.r p.w := by
  rw [primary_source,model_source] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [first_chart,primary_apply,model_chart,ContinuousLinearEquiv.apply_symm_apply]

lemma primary_patch : LocalField.patch p.w p.w' p.δ ⊆
    (fun x => decode p (primary G x).val) '' (primary G).source := by
  intro x hx
  let y : w.main := ⟨x,w.patchMain hx⟩
  refine ⟨G.chart y,by rw [primary_source,model_source]; exact ⟨y,rfl⟩,?_⟩
  dsimp only
  rw [primary_apply,model_chart,ContinuousLinearEquiv.apply_symm_apply]

lemma flat_height (c : Base L) (x : G.Z) (hx : x ∈ (flat G c).source) :
    height G x = (decode p (flat G c x).val).2.1 := by
  have ho := (flat_source G c x).mp hx |>.1
  rw [old_source] at ho
  obtain ⟨y,rfl⟩ := ho
  rw [height_old,flat_apply,old_strip]
  change _ = (decode p ((decode p).symm _)).2.1
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

def move (a : w.Strip) (t : ℝ) : w.Strip :=
  (a.1,(timeChart w).symm (a.2.val+t))

lemma move_time (a : w.Strip) : ∀ᶠ t in 𝓝 (0:ℝ), (move a t).2.val = a.2.val + t := by
  have ht : a.2.val ∈ (timeChart w).target := (timeChart w).map_source (x := a.2) (mem_univ _)
  have hc : ContinuousAt (fun t : ℝ => a.2.val + t) 0 := by fun_prop
  filter_upwards [hc.eventually ((timeChart w).open_target.eventually_mem
    (by simpa using ht : a.2.val + 0 ∈ (timeChart w).target))] with t h
  exact (timeChart w).right_inv h

lemma move_zero (a : w.Strip) : move a 0 = a :=
  Prod.ext rfl (Subtype.ext ((move_time a).self_of_nhds.trans (add_zero _)))

lemma move_cont (a : w.Strip) : ContinuousAt (move a) 0 := by
  have ht : a.2.val ∈ (timeChart w).target := (timeChart w).map_source (x := a.2) (mem_univ _)
  exact continuousAt_const.prodMk (((timeChart w).symm.continuousAt
    (show a.2.val + 0 ∈ (timeChart w).target by simpa using ht)).comp
      (f := fun t => a.2.val + t) (by fun_prop))

def rising (a : w.Strip) := G.old ∘ move a

lemma rising_zero (a : w.Strip) : rising G a 0 = G.old a := by
  simp [rising,move_zero]

lemma rising_cont (a : w.Strip) : ContinuousAt (rising G a) 0 :=
  G.oldOpen.continuous.continuousAt.comp (move_cont a)

lemma direction {g : ℝ → E (d+1)} {b : V k × V q} {h : ℝ}
    (he : ∀ᶠ t in 𝓝 (0:ℝ), decode p (g t) = (b.1,h+t,b.2)) :
    HasDerivAt g ((decode p).symm (0,1,0)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => ((b.1,h+t,b.2) : Point k q)) (0,1,0) 0 := by
    exact (hasDerivAt_const _ _).prodMk
      (((hasDerivAt_id' (0:ℝ)).const_add h).prodMk (hasDerivAt_const _ _))
  apply ((decode p).symm.hasFDerivAt.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  exact ((decode p).symm_apply_apply _).symm.trans (congrArg (decode p).symm ht)

def Straight (c : Chart G) : Prop :=
  ∀ a : w.Strip, G.old a ∈ c.source →
    HasDerivAt (fun t => (c (rising G a t)).val) ((decode p).symm (0,1,0)) 0

lemma flat_straight (c : Base L) : Straight G (flat G c) := by
  intro a _
  apply direction (b := plane p (c a.1).val) (h := a.2.val)
  filter_upwards [move_time a] with t ht
  rw [rising,Function.comp_apply,flat_apply,old_strip]
  change decode p ((decode p).symm _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext rfl (Prod.ext ht rfl)

lemma primary_straight : Straight G (primary G) := by
  intro a ha
  rw [primary_source,model_source] at ha
  obtain ⟨y,hy⟩ := ha
  obtain ⟨b,rfl,rfl⟩ := (G.meet _ _).mp hy.symm
  apply direction (b := horizontal b.val.val) (h := b.val.val.2.1)
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), rising G (w.transition b) t ∈ range G.chart := by
    apply (rising_cont G _).eventually
    rw [rising_zero]
    exact G.chartOpen.isOpen_range.eventually_mem ⟨_,hy⟩
  filter_upwards [hn,move_time (w.transition b)] with t ht he
  obtain ⟨y,hy⟩ := ht
  obtain ⟨a,h1,h2⟩ := (G.meet _ _).mp hy.symm
  have hh : horizontal a.val.val = horizontal b.val.val :=
    congrArg Subtype.val (B.product.1.injective (show B.put (w.pair a).1 = B.put (w.pair b).1
      from congrArg Prod.fst h1))
  have hv := congrArg (fun x : w.Strip => x.2.val) h1
  rw [← hy,primary_apply,model_chart,ContinuousLinearEquiv.apply_symm_apply,← h2]
  have hfst := congrArg Prod.fst hh
  have hsnd := congrArg Prod.snd hh
  exact Prod.ext hfst (Prod.ext (hv.trans he) hsnd)

def Narrow (U : Set (Point k q)) (c : Chart G) : Prop :=
  c.source ⊆ range G.old ∧
  (∀ x ∈ c.source, x ∈ first G ↔ height G x ≤ 0) ∧
  ∀ x ∈ (primary G).source, x ∈ c.source → decode p (primary G x).val ∉ U

lemma select :
    ∃ U : Set (Point k q), IsOpen U ∧ LocalField.patch p.w p.w' p.δ ⊆ U ∧
      ∀ z : G.Z, ∃ c : Chart G, c ∈ tested G ∧ z ∈ c.source ∧ Straight G c ∧
        (∀ x ∈ c.source, height G x = (decode p (c x).val).2.1) ∧
        (z ∈ (primary G).source → c = primary G) ∧
        (z ∉ (primary G).source → Narrow G U c) := by
  obtain ⟨U,ho,hp,hs,hc⟩ := exists_open_between_and_isCompact_closure
    (patchCompact (p := p)) w.mainOpen w.patchMain
  let K : Set G.Z := G.chart '' {x | x.val ∈ closure U}
  have hk : IsCompact K := by
    apply IsCompact.image _ G.chartOpen.continuous
    rw [Subtype.isCompact_iff]
    have e : Subtype.val '' {x : w.main | x.val ∈ closure U} = closure U :=
      Set.Subset.antisymm (by rintro _ ⟨x,h,rfl⟩; exact h)
        (fun y hy => ⟨⟨y,hs hy⟩,hy,rfl⟩)
    rwa [e]
  refine ⟨U,ho,hp,fun z => ?_⟩
  by_cases hz : z ∈ (primary G).source
  · exact ⟨_,primary_test G,hz,primary_straight G,primary_height G,fun _ => rfl,
      fun h => (h hz).elim⟩
  have hn : z ∉ range G.chart := by rwa [primary_source,model_source] at hz
  have hx : z ∈ (oldRead G).source := by rw [old_source]; exact (G.cover z).resolve_right hn
  obtain ⟨c,hc',hz'⟩ := flat_cover G hx
  refine ⟨(flat G c).restrOpen Kᶜ hk.isClosed.isOpen_compl,?_,
    ⟨hz',fun h => hn (image_subset_range _ _ h)⟩,?_,?_,fun h => (hz h).elim,fun _ => ?_⟩
  · exact fun s f z h => flat_test G c hc' s f z h.1
  · exact fun a h => flat_straight G c a h.1
  · exact fun x h => flat_height G c x h.1
  refine ⟨?_,?_,?_⟩
  · intro x h
    rw [← old_source]
    exact ((flat_source G c _).mp h.1).1
  · intro x h
    apply outside
    rintro ⟨y,hy,rfl⟩
    exact h.2 ⟨y,subset_closure (hp hy),rfl⟩
  intro x hx h
  rw [primary_source,model_source] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [primary_apply,model_chart,ContinuousLinearEquiv.apply_symm_apply]
  exact fun hy => h.2 ⟨y,subset_closure hy,rfl⟩

lemma makeFrame {S₀ : Manifold (d+1) .euclidean G.Z} (sub : tested G ⊆ S₀.smoothStructure.val) :
    ∃ F : Frame S₀ (first G) (height G) p,
      ∀ y : w.main, F.lift y.val = G.chart y := by
  classical
  obtain ⟨U,ho,hp,h⟩ := select G
  choose c hc using h
  let i := G.chart (⟨0,w.patchMain zero_patch⟩ : w.main)
  have hi : i ∈ (primary G).source := by rw [primary_source,model_source]; exact ⟨_,rfl⟩
  have ci := (hc i).2.2.2.2.1 hi
  let flag := fun x => decide (x ∈ (primary G).source)
  have main (x) (hx : flag x = true) : c x = primary G :=
    (hc x).2.2.2.2.1 (of_decide_eq_true hx)
  have other (x) (hx : flag x = false) : Narrow G U (c x) :=
    (hc x).2.2.2.2.2 (of_decide_eq_false hx)
  let F : Frame S₀ (first G) (height G) p := {
    decode := decode p
    e := c
    valid := fun x => sub (hc x).1
    covers := fun x => (hc x).2.1
    main := flag
    i := i
    chosen := decide_eq_true hi
    same := fun x y hx hy => (main x hx).trans (main y hy).symm
    height := fun x => (hc x).2.2.2.1
    first := by rw [ci]; exact primary_first G
    flat := fun j x hx hj => (other j hj).2.1 x hx
    patch := by rw [ci]; exact primary_patch G
    U := U
    opened := ho
    contains := hp
    apart := by rw [ci]; exact fun j x hx hy hj => (other j hj).2.2 x hx hy
    vertical := by
      intro j l x hj hl h
      have h1 : x ∈ range G.old :=
        h.elim (fun e => (other j e).1 hj) (fun e => (other l e).1 hl)
      obtain ⟨a,rfl⟩ := h1
      exact ⟨rising G a,rising_cont G a,rising_zero G a,
        (hc j).2.2.1 a hj,(hc l).2.2.1 a hl⟩
  }
  refine ⟨F,fun y => ?_⟩
  have hs : G.chart y ∈ (F.e F.i).source := by
    change G.chart y ∈ (c i).source
    rw [ci,primary_source,model_source]
    exact ⟨y,rfl⟩
  have he : F.read (G.chart y) = y.val := by
    change decode p (c i (G.chart y)).val = _
    rw [ci,primary_apply,model_chart,ContinuousLinearEquiv.apply_symm_apply]
  exact (congrArg F.lift he.symm).trans (F.lift_read hs)

open FlowCollar Absorption

/-- Convert chart plots into the pointwise germ used in Region.test. -/
lemma germ_iff {n l : ℕ} {α β : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {S : Manifold n α X} {T : Manifold l β Y}
    {f : X → Y} {x : X} :
    MapData.ManifoldContDiffAt (⊤ : ℕ∞) S.smoothStructure.val T.smoothStructure.val f x ↔
    ∀ c ∈ S.smoothStructure.val, x ∈ c.source →
      charts T (ModelData.modelSet n α) (f ∘ c.symm) (c x) := by
  constructor
  · intro h c hc hx
    have e := c.left_inv hx
    refine ⟨(show ContinuousAt f (c.symm (c x)) by rw [e]; exact h.1).comp
      (c.symm.continuousAt (c.map_source hx)),?_⟩
    intro b hb hby
    obtain ⟨U,hu,hm,g,hg,he⟩ := h.2 c hc b hb hx (by rwa [Function.comp_apply,e] at hby)
    refine ⟨U,hu,hm,g,hg,?_⟩
    have h1 : ∀ᶠ y in 𝓝 x, g (c y).val = (b (f y)).val := he
    have h2 : ∀ᶠ y in 𝓝 (c x), g (c (c.symm y)).val = (b (f (c.symm y))).val :=
      (c.symm.continuousAt (c.map_source hx)).eventually (by rwa [e])
    filter_upwards [h2,c.open_target.eventually_mem (c.map_source hx)] with y hy ht
    rw [c.right_inv ht] at hy
    exact hy
  intro h
  constructor
  · obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
    apply ((h c hc hx).1.comp (c.continuousAt hx)).congr
    filter_upwards [c.open_source.eventually_mem hx] with y hy
    exact congrArg f (c.left_inv hy)
  intro c hc b hb hx hy
  obtain ⟨U,hu,hm,g,hg,he⟩ := (h c hc hx).2 b hb (by rwa [Function.comp_apply,c.left_inv hx])
  refine ⟨U,hu,hm,g,hg,?_⟩
  filter_upwards [(c.continuousAt hx).eventually he,c.open_source.eventually_mem hx] with y he' hy'
  exact he'.trans (congrArg (fun t => (b (f t)).val) (c.left_inv hy'))

variable {S₀ : Manifold (d+1) .euclidean G.Z}

def Adapted (S₀ : Manifold (d+1) .euclidean G.Z) : Prop :=
  ∀ {m : ℕ} (s : Set (E m)) (f : s → G.Z) (z : s), charts S₀ s f z ↔ plots G s f z

lemma strip_test (ad : Adapted G S₀) (f : s → w.Strip) (x : s) :
    charts S₀ s (G.old ∘ f) x ↔ stripPlots s f x := by
  have ho : (G.old ∘ f) x ∈ (oldRead G).source := by rw [old_source]; exact ⟨_,rfl⟩
  have eq : oldRead G ∘ (G.old ∘ f) = f := funext fun y => old_strip G (f y)
  rw [ad]
  constructor
  · intro h
    exact eq ▸ h.2.2 ho
  intro h
  have hc : ContinuousAt (G.old ∘ f) x := by
    apply G.oldOpen.continuous.continuousAt.comp
    have ht : ContinuousAt (fun y => (f y).2.val) x := by
      obtain ⟨U,hU,hx,g,hg,he⟩ := h.2
      exact ((hg.continuousOn.continuousAt (hU.mem_nhds hx)).comp
        continuousAt_subtype_val).congr he
    exact h.1.1.prodMk_nhds (IsInducing.subtypeVal.continuousAt_iff.mpr ht)
  have hs : stripPlots s (oldRead G ∘ (G.old ∘ f)) x := by rwa [eq]
  exact ⟨hc,fun hm => (overlap_test G hc hm ho).mpr hs,fun _ => hs⟩

lemma ground_test (ad : Adapted G S₀) (f : s → L.X) (x : s) :
    charts S₀ s (zero G ∘ f) x ↔ charts L.smooth s f x := by
  let b : s → w.Strip := fun y => (f y,⟨0,neg_lt_zero.mpr w.pos,w.pos⟩)
  change charts S₀ s (G.old ∘ b) x ↔ _
  rw [strip_test G ad]
  exact ⟨fun h => h.1,fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => 0,
    contDiffOn_const,EventuallyEq.rfl⟩⟩

lemma ground_germ (ad : Adapted G S₀) (X : Body.{u} (d+1)) (f : X.X → L.X) x :
    InSpace S₀ X (zero G ∘ f) x ↔ BaseGerm (n := d+1) L X f x := by
  unfold InSpace BaseGerm
  rw [germ_iff,germ_iff]
  exact forall_congr' fun c => forall_congr' fun _ => forall_congr' fun _ =>
    ground_test G ad (f ∘ c.symm) (c x)

def ground (ad : Adapted G S₀) : Ground S₀ (first G) (height G) L where
  i := zero G
  inj := zero_injective G
  image := base_eq G
  push X f x := (ground_germ G ad X f x).mpr
  lift := by
    intro X g x hg hb
    let f := fun y => (oldRead G (g y)).1
    have he : zero G ∘ f =ᶠ[𝓝 x] g := by
      filter_upwards [hb] with y hy
      rw [← base_eq] at hy
      obtain ⟨a,ha⟩ := hy
      change zero G (oldRead G (g y)).1 = g y
      rw [← ha]
      unfold zero
      rw [old_strip]
    refine ⟨f,(ground_germ G ad X f x).mp ?_,he⟩
    unfold InSpace at *
    rw [germ_iff] at hg ⊢
    intro c hc hx
    have e : zero G ∘ f ∘ c.symm =ᶠ[𝓝 (c x)] g ∘ c.symm :=
      he.comp_tendsto (by
        have ht := (c.symm.continuousAt (c.map_source hx)).tendsto
        rwa [c.left_inv hx] at ht)
    exact (DGlue.chartsCongr S₀ e).mpr (hg c hc hx)

section Region
variable {W : Body.{u} (d+1)} {A : Type u} [TopologicalSpace A]
  {i : A → G.Z} {j : A → W.X}
  (matchPlots : ∀ {m : ℕ} (s : Set (E m)) (g : s → A) (x : s),
    charts S₀ s (i ∘ g) x ↔ charts W.smooth s (j ∘ g) x)

include matchPlots in
omit [TopologicalSpace A] in
lemma transferGerm (X : Body.{u} (d+1)) (g : X.X → A) (x : X.X) :
    InSpace S₀ X (i ∘ g) x ↔ Germ X W (j ∘ g) x := by
  unfold InSpace Absorption.Germ
  rw [germ_iff,germ_iff]
  exact forall_congr' fun c => forall_congr' fun _ => forall_congr' fun _ =>
    matchPlots _ (g ∘ c.symm) (c x)

lemma germCongr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {l n : ℕ} {α β : ModelKind} {S : Manifold n α X} {T : Manifold l β Y}
    {x : X} {f g : X → Y} (he : f =ᶠ[𝓝 x] g) :
    MapData.ManifoldContDiffAt (⊤ : ℕ∞) S.smoothStructure.val T.smoothStructure.val f x ↔
    MapData.ManifoldContDiffAt (⊤ : ℕ∞) S.smoothStructure.val T.smoothStructure.val g x := by
  rw [germ_iff,germ_iff]
  refine forall_congr' fun c => forall_congr' fun _ => forall_congr' fun hx => ?_
  exact DGlue.chartsCongr T (he.comp_tendsto (by
    have ht := (c.symm.continuousAt (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at ht))

include matchPlots in
lemma buildRegion [Nonempty A] {R : Set G.Z} (hi : IsEmbedding i) (hj : IsOpenEmbedding j)
    (hr : R = range i) :
    ∃ T : Region S₀ R W, ∀ y, T.put (i y) = j y := by
  subst R
  let put := j ∘ Function.invFun i
  have eq (y : A) : put (i y) = j y := congrArg j (Function.leftInverse_invFun hi.injective y)
  have ct : ContinuousOn (Function.invFun i) (range i) := by
    rw [continuousOn_iff_continuous_domRestrict,hi.isInducing.continuous_iff]
    exact continuous_subtype_val.congr (fun y => (Function.invFun_eq y.property).symm)
  refine ⟨⟨put,?_,hj.continuous.comp_continuousOn ct,?_⟩,eq⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    rw [eq,eq] at h
    rw [hj.injective h]
  rintro X f x _ ⟨a,rfl⟩ hx
  rw [eq] at hx
  constructor
  · intro hf
    let g := Function.invFun j ∘ f
    have he : j ∘ g =ᶠ[𝓝 x] f := by
      filter_upwards [hf.1.eventually (hj.isOpen_range.eventually_mem ⟨a,hx.symm⟩)] with y hy
      exact Function.invFun_eq hy
    refine ⟨i ∘ g,(transferGerm G matchPlots X g x).mpr
      ((germCongr (S := X.smooth) (T := W.smooth) he).mpr hf),?_⟩
    filter_upwards [he] with y hy
    exact ⟨⟨g y,rfl⟩,hy.symm.trans (eq _).symm⟩
  rintro ⟨g,hg,he⟩
  let b := Function.invFun i ∘ g
  have hb : i ∘ b =ᶠ[𝓝 x] g := he.mono fun _ hy => Function.invFun_eq hy.1
  have h : InSpace S₀ X (i ∘ b) x := (germCongr (S := X.smooth) (T := S₀) hb).mpr hg
  have ef : f =ᶠ[𝓝 x] j ∘ b := he.mono fun _ hy => hy.2
  exact (germCongr (S := X.smooth) (T := W.smooth) ef).mpr
    ((transferGerm G matchPlots X b x).mp h)
end Region

section Lower
variable {W : Body.{u} (d+1)} {b : L.X → W.X} (C : Collar L.smooth W b)

lemma inward_emb : IsEmbedding (inward G C) := by
  have he : IsEmbedding (inside C w) := by
    apply IsEmbedding.subtypeVal.of_comp_iff.mp
    exact (Homeomorph.mulLeft₀ _ (scale_neg (w := w) C).ne).isEmbedding.comp IsEmbedding.subtypeVal
  exact G.oldOpen.isEmbedding.comp (IsEmbedding.id.prodMap he)

lemma inward_range : below (first G) (height G) = range (inward G C) := by
  rw [below_eq]
  ext z
  constructor
  · rintro ⟨⟨x,t⟩,ht,rfl⟩
    have hn := scale_neg (w := w) C
    have h1 : 0 ≤ t.val / scale C w := div_nonneg_of_nonpos ht hn.le
    have h2 : t.val / scale C w < C.width := by
      rw [div_lt_iff_of_neg hn,mul_comm,scale_width]
      exact t.property.1
    refine ⟨(x,⟨_,h1,h2⟩),congrArg G.old (Prod.ext rfl (Subtype.ext ?_))⟩
    exact mul_div_cancel₀ _ hn.ne
  rintro ⟨x,rfl⟩
  exact ⟨_,mul_nonpos_of_nonpos_of_nonneg (scale_neg (w := w) C).le x.2.property.1,rfl⟩

lemma inward_test (ad : Adapted G S₀) (f : s → CollarDom C) (x : s) :
    charts S₀ s (inward G C ∘ f) x ↔ charts W.smooth s (C.j ∘ f) x := by
  let g := fun y => ((f y).1,inside C w (f y).2)
  change charts S₀ s (G.old ∘ g) x ↔ _
  rw [strip_test G ad]
  refine Iff.trans ?_ (C.product.2 _ m s f x rfl)
  apply and_congr Iff.rfl
  let t := fun y => (f y).2.val
  change Good x (fun y => scale C w * t y) ↔ Good x t
  constructor
  · intro h
    have hd := goodMap h (fun u => u / scale C w) (contDiff_id.div_const _)
    simpa only [Function.comp_def,mul_div_cancel_left₀ _ (scale_neg (w := w) C).ne] using hd
  exact fun h => goodMap h (fun u => scale C w * u) (contDiff_const.mul contDiff_id)

lemma lowerRegion (ad : Adapted G S₀) :
    ∃ R : Region S₀ (below (first G) (height G)) W,
      (∀ x, R.put (inward G C x) = C.j x) ∧
      (∀ x, R.put (zero G x) = b x) ∧
      (∀ z ∈ below (first G) (height G), R.put z ∈ boundary W.smooth ↔ height G z = 0) := by
  let : Nonempty (CollarDom C) :=
    ⟨B.put ⟨horizontal 0,B.room 0 zero_patch rfl⟩,⟨0,le_rfl,C.pos⟩⟩
  obtain ⟨R,hr⟩ := buildRegion G (i := inward G C) (j := C.j) (W := W)
    (S₀ := S₀) (fun _ => inward_test G C ad) (inward_emb G C) C.product.1 (inward_range G C)
  refine ⟨R,hr,?_,?_⟩
  · intro x
    have e : zero G x = inward G C (x,⟨0,le_rfl,C.pos⟩) :=
      congrArg G.old (Prod.ext rfl (Subtype.ext (mul_zero _).symm))
    rw [e,hr,C.base]
  intro z hz
  rw [inward_range G C] at hz
  obtain ⟨y,rfl⟩ := hz
  rw [hr,C.inward,inward,height_old]
  change y.2.val = 0 ↔ scale C w * y.2.val = 0
  simp [mul_eq_zero,(scale_neg (w := w) C).ne]
end Lower

/-- All of the ambient and lower-side structures share the same projection
onto the old plane. The formula for lift fixes the upper wall coordinates. -/
theorem ambientLower {W : Body.{u} (d+1)} {b : L.X → W.X} (C : Collar L.smooth W b) :
    ∃ (S₀ : Manifold (d+1) .euclidean G.Z)
      (F : Frame S₀ (first G) (height G) p)
      (A : Ground S₀ (first G) (height G) L)
      (R : Region S₀ (below (first G) (height G)) W),
      Adapted G S₀ ∧ (∀ y : w.main, F.lift y.val = G.chart y) ∧ A.i = zero G ∧
      (∀ x, R.put (inward G C x) = C.j x) ∧ (∀ x, R.put (A.i x) = b x) ∧
      (∀ z ∈ below (first G) (height G), R.put z ∈ boundary W.smooth ↔ height G z = 0) ∧
      IsCompact (CollarExit.added (first G) (height G)) := by
  obtain ⟨S₀,sub,ad⟩ := smoothSpace G
  obtain ⟨F,hF⟩ := makeFrame G sub
  obtain ⟨R,hi,hb,hR⟩ := lowerRegion G C (S₀ := S₀) ad
  exact ⟨S₀,F,ground G (S₀ := S₀) ad,R,ad,hF,rfl,hi,hb,hR,Domain.compact G⟩

section Comparison
variable {A : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition)
  {S₀ : Manifold (d+1) .euclidean G.Z} (c : Collared C)

namespace Comparison
variable {G c} (K : Comparison G c)

lemma upper (ad : Adapted G S₀) :
    ∃ T : Region S₀ (first G) D.W, EqOn T.put K.put (first G) := by
  let : Nonempty (first G) := by
    obtain ⟨x⟩ := stripNonempty (w := w)
    have he : height G (zero G x.1) = 0 := height_old _ _
    exact ⟨_,.inl he.le⟩
  obtain ⟨T,hT⟩ := buildRegion G (A := ↥(first G)) (i := fun x : first G => x.val) (j := (first G).domRestrict K.put) (W := D.W) (S₀ := S₀)
    (fun s g x => (ad _ _ _).trans (K.test s g x))
    IsEmbedding.subtypeVal K.embedding Subtype.range_val.symm
  exact ⟨T,fun x hx => hT ⟨x,hx⟩⟩

def extend (x : C.W.X) : D.W.X := by
  classical
  exact if h : x ∈ range c.right.j then K.put (inward G c.right h.choose) else K.old x

lemma at_collar (t : CollarDom c.right) :
    K.extend (c.right.j t) = K.put (inward G c.right t) := by
  unfold extend
  split
  · rename_i h
    rw [c.right.product.1.injective h.choose_spec]
  · rename_i h; exact (h ⟨t,rfl⟩).elim

lemma at_old {x} (hx : x ∈ K.V) : K.extend x = K.old x := by
  by_cases h : x ∈ range c.right.j
  · obtain ⟨t,rfl⟩ := h
    exact (K.at_collar t).trans (K.overlap t hx).symm
  simp [extend,h]

lemma in_first (t : CollarDom c.right) : inward G c.right t ∈ first G := by
  have ht : inward G c.right t ∈ below (first G) (height G) := by
    rw [inward_range G c.right]
    exact ⟨_,rfl⟩
  exact ht.1

lemma put_inj : InjOn K.put (first G) := by
  intro x hx y hy he
  exact congrArg Subtype.val (K.embedding.injective
    (show K.put (⟨x,hx⟩ : first G).val = K.put (⟨y,hy⟩ : first G).val from he))

lemma meets {x} (h : K.extend x ∈ K.put '' first G) : x ∈ range c.right.j := by
  rcases K.oldCover x with hx|hx
  · rw [K.at_old hx] at h
    exact K.separate x hx h
  exact hx

lemma extend_inj : Function.Injective K.extend := by
  intro x y he
  by_cases h : K.extend x ∈ K.put '' first G
  · obtain ⟨t,rfl⟩ := K.meets h
    obtain ⟨s,rfl⟩ := K.meets (he ▸ h : K.extend y ∈ K.put '' first G)
    rw [K.at_collar,K.at_collar] at he
    exact congrArg c.right.j ((inward_emb G c.right).injective
      (K.put_inj (in_first t) (in_first s) he))
  have aux (z) (hz : K.extend z = K.extend x) : z ∈ K.V := by
    rcases K.oldCover z with h'|⟨t,rfl⟩
    · exact h'
    exact (h ⟨_,in_first t,(K.at_collar t).symm.trans hz⟩).elim
  have hx := aux x rfl
  have hy := aux y he.symm
  exact K.inj hx hy ((K.at_old hx).symm.trans (he.trans (K.at_old hy)))

lemma same {R : Region S₀ (below (first G) (height G)) C.W}
    (hr : ∀ x, R.put (inward G c.right x) = c.right.j x)
    {z} (hz : z ∈ below (first G) (height G)) : K.extend (R.put z) = K.put z := by
  rw [inward_range G c.right] at hz
  obtain ⟨t,rfl⟩ := hz
  rw [hr,K.at_collar]

lemma meet {z} (hz : z ∈ first G) (hy : K.put z ∈ range K.extend) : height G z ≤ 0 := by
  obtain ⟨x,hx⟩ := hy
  obtain ⟨t,rfl⟩ := K.meets (x := x) ⟨z,hz,hx.symm⟩
  rw [K.at_collar] at hx
  rw [← K.put_inj (in_first t) hz hx]
  exact (show inward G c.right t ∈ below (first G) (height G) by
    rw [inward_range G c.right]; exact ⟨_,rfl⟩).2

lemma extend_cont : Continuous K.extend := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases K.oldCover x with hx|⟨t,rfl⟩
  · exact (K.continuous.continuousAt (K.opened.mem_nhds hx)).congr
      ((K.opened.eventually_mem hx).mono fun y hy => (K.at_old hy).symm)
  rw [ContinuousAt,← c.right.product.1.map_nhds_eq,tendsto_map'_iff]
  let i : CollarDom c.right → first G := fun y => ⟨_,in_first y⟩
  have hi : Continuous i := (inward_emb G c.right).continuous.subtype_mk _
  rw [show K.extend ∘ c.right.j = (first G).domRestrict K.put ∘ i from
    funext K.at_collar,K.at_collar]
  exact (K.embedding.continuous.comp hi).continuousAt

lemma extend_emb : IsEmbedding K.extend := by
  let := C.compact
  let := D.W.smooth.topologicalManifold.hausdorff
  exact (K.extend_cont.isClosedEmbedding K.extend_inj).toIsEmbedding

lemma off_old (X : Body.{u} (d+1)) (f : X.X → C.W.X) (x : X.X)
    (hf : ContinuousAt f x) (hx : f x ∈ K.V) :
    Absorption.Germ X C.W f x ↔ Absorption.Germ X D.W (K.extend ∘ f) x := by
  have he : K.extend ∘ f =ᶠ[𝓝 x] K.old ∘ f :=
    (hf.eventually (K.opened.eventually_mem hx)).mono fun y hy => K.at_old hy
  refine Iff.trans ?_ (germCongr (S := X.smooth) (T := D.W.smooth) he).symm
  unfold Absorption.Germ
  rw [germ_iff,germ_iff]
  refine forall_congr' fun a => forall_congr' fun ha => forall_congr' fun hax => ?_
  exact K.smooth _ hx _ _ (f ∘ a.symm) _ (congrArg f (a.left_inv hax))

lemma unchanged {R : Region S₀ (below (first G) (height G)) C.W}
    (hr : ∀ x, R.put (inward G c.right x) = c.right.j x)
    {T : Region S₀ (first G) D.W} (ht : EqOn T.put K.put (first G))
    (X : Body.{u} (d+1)) (f : X.X → C.W.X) (x : X.X)
    (hx : f x ∉ R.put '' CollarExit.base (first G) (height G)) :
    Absorption.Germ X C.W f x ↔ Absorption.Germ X D.W (K.extend ∘ f) x := by
  by_cases hc : ContinuousAt f x
  · rcases K.oldCover (f x) with h|⟨t,h⟩
    · exact K.off_old X f x hc h
    let z := inward G c.right t
    have hz : z ∈ below (first G) (height G) := by
      rw [inward_range G c.right]
      exact ⟨t,rfl⟩
    have hf : f x = R.put z := h.symm.trans (hr t).symm
    have hn : height G z < 0 := hz.2.lt_of_ne fun h0 => hx ⟨z,⟨hz.1,h0⟩,hf.symm⟩
    have hh : (K.extend ∘ f) x = T.put z :=
      (congrArg K.extend hf).trans ((K.same hr hz).trans (ht hz.1).symm)
    rw [R.test X f x z hz hf,T.test X _ x z hz.1 hh]
    constructor
    · rintro ⟨g,hg,he⟩
      refine ⟨g,hg,?_⟩
      filter_upwards [he] with y hy
      exact ⟨hy.1.1,(congrArg K.extend hy.2).trans
        ((K.same hr hy.1).trans (ht hy.1.1).symm)⟩
    rintro ⟨g,hg,he⟩
    have he' := he.self_of_nhds
    have heq := T.inj he'.1 hz.1 (he'.2.symm.trans hh)
    have hneg : height G (g x) < 0 := heq.symm ▸ hn
    refine ⟨g,hg,?_⟩
    filter_upwards [he,((height_cont G).continuousAt.comp hg.1).eventually (gt_mem_nhds hneg)]
      with y hy hy'
    have hgy : g y ∈ below (first G) (height G) := ⟨hy.1,le_of_lt hy'⟩
    exact ⟨hgy,K.extend_inj (hy.2.trans ((ht hy.1).trans (K.same hr hgy).symm))⟩
  exact iff_of_false (fun h => hc h.1)
    (fun h => hc (K.extend_emb.isInducing.continuousAt_iff.mpr h.1))

lemma cover (y : D.W.X) :
    y ∈ range K.extend ∨ y ∈ K.put '' CollarExit.added (first G) (height G) := by
  rcases K.newCover y with ⟨x,hx,rfl⟩|⟨z,hz,rfl⟩
  · exact .inl ⟨x,K.at_old hx⟩
  rcases le_total 0 (height G z) with h|h
  · exact .inr ⟨z,⟨hz,h⟩,rfl⟩
  have he : z ∈ below (first G) (height G) := ⟨hz,h⟩
  rw [inward_range G c.right] at he
  obtain ⟨t,rfl⟩ := he
  exact .inl ⟨_,K.at_collar t⟩

lemma outgoing (hS : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    K.put '' (CollarExit.added (first G) (height G) ∩ frontier (first G)) =
      range D.outgoing.map := by
  ext y
  constructor
  · rintro ⟨z,⟨hz,hf⟩,rfl⟩
    let b : boundary D.W.smooth := ⟨K.put z,(K.face z hz.1).mpr hf⟩
    have hb : b ∈ range D.incoming.incl ∪ range D.outgoing.incl := D.cover.symm ▸ mem_univ _
    rcases hb with ⟨x,hx⟩|⟨x,hx⟩
    · have he : K.old (C.incoming.map x) = K.put z :=
        (K.fixed x).eq_of_nhds.trans ((congrFun hS x).trans (congrArg Subtype.val hx))
      exact (incoming_away c x (K.separate _ (K.away x) ⟨z,hz.1,he.symm⟩)).elim
    exact ⟨x,congrArg Subtype.val hx⟩
  rintro ⟨x,rfl⟩
  have hm := (K.newCover (D.outgoing.map x)).resolve_left
    (fun h => Set.disjoint_left.mp K.outer h ⟨x,rfl⟩)
  obtain ⟨z,hz,he⟩ := hm
  have hb : K.put z ∈ boundary D.W.smooth := by rw [he]; exact (D.outgoing.incl x).property
  have hf := (K.face z hz).mp hb
  refine ⟨z,⟨⟨hz,le_of_not_gt ?_⟩,hf⟩,he⟩
  intro h
  apply (mem_frontier_iff_notMem_interior hz).mp hf
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(height_cont G).continuousAt.eventually (gt_mem_nhds h)] with t ht
  exact Or.inl (le_of_lt ht)

open FramedFilling Radial

theorem finish (hS : S.glue.old ∘ C.incoming.map = D.incoming.map) (mark : K.Marked) :
    Nonempty (SignedModel S p) := by
  obtain ⟨S₀,F,A₀,R,ad,lift,_,hr,hg,hb,hc⟩ := ambientLower G c.right
  obtain ⟨T,ht⟩ := K.upper ad
  let R₁ : Realization S₀ (first G) (height G) L C.W D.W := {
    ground := A₀
    lower := R
    upper := T
    lowerBoundary := hb
    upperBoundary := fun z hz => by rw [ht hz]; exact K.face z hz
    old := K.extend
    inj := K.extend_inj
    same := fun z hz => (K.same hr hz).trans (ht hz.1).symm
    meet := fun z hz h => K.meet hz (by rwa [ht hz] at h)
    cover := by
      intro y
      have he : EqOn T.put K.put (CollarExit.added (first G) (height G)) :=
        fun _ h => ht h.1
      rw [he.image_eq]
      exact K.cover y
    unchanged := K.unchanged hr ht
  }
  have he : EqOn T.put K.put (CollarExit.added (first G) (height G) ∩ frontier (first G)) :=
    fun _ h => ht h.1.1
  refine ⟨assemble F R₁ hc hg (he.image_eq.trans (K.outgoing hS)) ?_ ?_ ?_ ?_⟩
  · intro x
    exact EventuallyEq.trans (show K.extend =ᶠ[𝓝 (C.incoming.map x)] K.old from
      (K.opened.eventually_mem (K.away x)).mono fun y hy => K.at_old hy) (K.fixed x)
  · change IsOpenEmbedding ((first G).domRestrict T.put)
    rw [show (first G).domRestrict T.put = (first G).domRestrict K.put from
      funext fun x => ht x.property]
    exact K.embedding
  · intro x hx hy hh hl y ha
    have hp : x ∈ LocalField.patch p.w p.w' p.δ :=
      ⟨neg_nonpos.mp ((height_bound _ _ _).trans hh.le),.inr ⟨hy,
        (neg_nonpos.mpr p.w'.property.le).trans
          (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2))⟩⟩
    let t : w.main := ⟨x,w.patchMain hp⟩
    have h1 : G.chart t ∈ first G := (first_chart G t).mpr hh.ge
    exact (congrArg T.put (lift t)).trans ((ht h1).trans (mark.axis t hx hy hh hl y ha))
  intro b hl hz
  let y := FramedFilling.flat p.T p.ρ b
  have h0 : y ∈ range (FramedFilling.flat p.T p.ρ) := ⟨b,rfl⟩
  rw [p.old.2.2.1] at h0
  have hp : (y.1,0,y.2) ∈ LocalField.patch p.w p.w' p.δ := by
    refine ⟨le_rfl,.inr ⟨?_,(neg_nonpos.mpr p.w'.property.le).trans
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2))⟩⟩
    simpa only [Y,add_zero] using h0.2.1.le
  let t : w.main := ⟨_,w.patchMain hp⟩
  have h1 : G.chart t ∈ first G := .inl (height_chart G t).le
  exact (congrArg T.put (lift t)).trans ((ht h1).trans (mark.disk b hl hz t rfl))

end Comparison
end Comparison
end Atlas
end PlaneChart
end JointTopology.Cancellation.SignedChart

namespace JointTopology.Cancellation.SignedChart.PlaneChart
open Set Topology Filter HandleData SurgeryData FramedFilling FramedExpansion RimData
open CancelData (Point P Y Q)
open Radial (longitude)
open SmoothManifolds
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}
  (p : Prepared J N)

lemma opened_rim : IsOpen (rimOpen p) := by
  unfold rimOpen
  apply isOpen_lt _ continuous_const
  unfold longitude P Y
  fun_prop

variable {p}
namespace Annulus
variable (B : Annulus p)
  (i : band p.T p.ρ → complement a)
  (hi : ∀ b, J.keep (i b) = p.N.a b.val ∧ (i b).val ∉ range a.a ∧
    (edge p.T p.ρ b.val).2 = 0)

include hi in
lemma flat_long (b : band p.T p.ρ) :
    longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) =
      longitude (FramedFilling.flat p.T p.ρ b).2 ((FramedFilling.flat p.T p.ρ b).1,0) := by
  exact congrArg (longitude _) (Prod.ext rfl (hi b).2.2)

include hi in
lemma axial_flat (b : band p.T p.ρ)
    (h : longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) ≤ p.σ) :
    p.axial ((FramedFilling.flat p.T p.ρ b).1,0,(FramedFilling.flat p.T p.ρ b).2)
      (J.keep (i b)) := by
  obtain ⟨c,he,hc⟩ := (p.cut_germ b h).self_of_nhds
  rw [p.old.2.1.injective he] at hc
  exact (hc _).mpr (hi b).1

include hi in
lemma agrees (b : band p.T p.ρ) (x : rimOpen p) (he : x.val = FramedFilling.flat p.T p.ρ b) :
    B.put x = (i b).val := by
  have hx : x.val ∈ range (FramedFilling.flat p.T p.ρ) := ⟨b,he.symm⟩
  rw [p.old.2.2.1] at hx
  obtain ⟨z,hz,ha⟩ := B.through x hx.1 hx.2.1 hx.2.2
  have hb := axial_flat i hi b (by rw [flat_long i hi,← he]; exact x.property.le)
  rw [he] at ha
  rw [hz,J.kept.injective (p.axial_unique ha hb)]

include hi in
lemma intersection (b : band p.T p.ρ) (x : rimOpen p) :
    B.put x = (i b).val ↔ x.val = FramedFilling.flat p.T p.ρ b := by
  refine ⟨fun he => ?_,B.agrees i hi b x⟩
  obtain ⟨v,hv,hl⟩ := B.bound x _ he
  have hcut : longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) ≤ p.σ := by
    by_contra! hn
    exact hl.not_ge (((p.exterior b.val).2 hn).2 v ((hi b).1.symm.trans hv)).le
  have hs : FramedFilling.flat p.T p.ρ b ∈ rimOpen p := by
    obtain ⟨u,hu,_,_,_,_,he'⟩ := axial_flat i hi b hcut
    rw [p.full.1.injective (hu.symm.trans hv)] at he'
    exact he'.symm.trans_lt hl
  let y : rimOpen p := ⟨_,hs⟩
  have hy := B.agrees i hi b y rfl
  exact congrArg Subtype.val (B.product.1.injective (he.trans hy.symm))

def area (p : Prepared J N) : Set (V k × V q) :=
  rimOpen p ∪ range (FramedFilling.flat p.T p.ρ)

lemma area_room (x : Point k q) (hx : x ∈ LocalField.patch p.w p.w' p.δ)
    (h : x.2.1 = 0) : horizontal x ∈ area p := by
  have e : longitude x.2.2 (x.1,0) = -P x := by
    unfold longitude
    rw [neg_zero,zero_sub]
    exact congrArg (fun z => -P z) (Prod.ext rfl (Prod.ext h.symm rfl))
  by_cases he : -P x < p.σ
  · exact .inl (e.trans_lt he)
  apply Or.inr
  rw [p.old.2.2.1]
  have hn : p.w.val < -P x := by linarith [p.cut,p.w.property]
  obtain ⟨hy,hq⟩ := hx.2.resolve_left (by linarith)
  have hz : ‖x.2.2‖ < p.ρ := by
    unfold Q at hq
    nlinarith [p.labelRoom,p.w'.property,p.margin,p.δ.property.1]
  refine ⟨hz,?_,hn.trans_eq e.symm⟩
  have h3 : Y x < 3 := by
    refine hy.lt_of_ne ?_
    intro h3
    unfold P at hn
    rw [h3] at hn
    nlinarith [p.rhoSmall,norm_nonneg x.2.2,p.w.property]
  unfold Y at h3
  rwa [h,add_zero] at h3

def left (x : rimOpen p) : area p := ⟨x.val,.inl x.property⟩
def right (b : band p.T p.ρ) : area p := ⟨_,.inr ⟨b,rfl⟩⟩

lemma areaOpen : IsOpen (area p) := (opened_rim p).union p.old.2.1.isOpen_range

lemma leftOpen : IsOpenEmbedding (left (p := p)) :=
  IsOpenEmbedding.of_comp _ areaOpen.isOpenEmbedding_subtypeVal
    (opened_rim p).isOpenEmbedding_subtypeVal

lemma rightOpen : IsOpenEmbedding (right (p := p)) :=
  IsOpenEmbedding.of_comp _ areaOpen.isOpenEmbedding_subtypeVal p.old.2.1

lemma sides (y : area p) : y ∈ range left ∨ y ∈ range right := by
  rcases y with ⟨y,h|⟨b,rfl⟩⟩
  · exact .inl ⟨⟨y,h⟩,rfl⟩
  exact .inr ⟨b,rfl⟩

def combined (y : area p) : L.X := by
  classical
  exact if h : y ∈ range left then B.put h.choose else
    (i ((sides y).resolve_left h).choose).val

lemma onLeft (x : rimOpen p) : B.combined i (left x) = B.put x := by
  unfold combined
  split
  · rename_i h; rw [leftOpen.injective h.choose_spec]
  · rename_i h; exact (h ⟨x,rfl⟩).elim

include hi in
lemma onRight (b : band p.T p.ρ) : B.combined i (right b) = (i b).val := by
  unfold combined
  split
  · rename_i h
    exact B.agrees i hi b _ (congrArg Subtype.val h.choose_spec)
  · rename_i h
    rw [rightOpen.injective ((sides _).resolve_left h).choose_spec]

variable (hp : openProduct (ambient (FramedFilling.flat p.T p.ρ)) (charts L.smooth)
  (Subtype.val ∘ i))

include hi hp in
lemma combined_open : IsOpenEmbedding (B.combined i) := by
  have he : ∀ x, Filter.map (B.combined i) (𝓝 x) = 𝓝 (B.combined i x) := by
    intro x
    rcases sides x with ⟨t,rfl⟩|⟨b,rfl⟩
    · rw [← leftOpen.map_nhds_eq,Filter.map_map,
        show B.combined i ∘ left = B.put from funext (B.onLeft i),
        B.onLeft,B.product.1.map_nhds_eq]
    rw [← rightOpen.map_nhds_eq,Filter.map_map,
      show B.combined i ∘ right = Subtype.val ∘ i from funext (B.onRight i hi),
      B.onRight i hi,hp.1.map_nhds_eq]
    rfl
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (he x).le) ?_
    (isOpenMap_iff_nhds_le.mpr fun x => (he x).ge)
  intro x y h
  rcases sides x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases sides y with ⟨y,rfl⟩|⟨y,rfl⟩
  · rw [B.onLeft,B.onLeft] at h
    rw [B.product.1.injective h]
  · rw [B.onLeft,B.onRight i hi] at h
    exact Subtype.ext ((B.intersection i hi y x).mp h)
  · rw [B.onRight i hi,B.onLeft] at h
    exact Subtype.ext ((B.intersection i hi x y).mp h.symm).symm
  rw [B.onRight i hi,B.onRight i hi] at h
  rw [hp.1.injective h]

lemma local_test {A : Type} [TopologicalSpace A] (f : A → area p) (hf : IsOpenEmbedding f)
    {j : area p → L.X} (hj : IsOpenEmbedding j)
    (h : ∀ x, matchesAt (ambient (Subtype.val ∘ f)) (charts L.smooth) (j ∘ f) x)
    (x : A) : matchesAt (ambient Subtype.val) (charts L.smooth) j (f x) := by
  intro m s g z hg
  have hc : ContinuousAt g z → (ambient Subtype.val s g z ↔ charts L.smooth s (j ∘ g) z) := by
    intro hc
    let : Nonempty A := ⟨x⟩
    let r := (hf.toOpenPartialHomeomorph f).symm ∘ g
    have he : f ∘ r =ᶠ[𝓝 z] g := by
      filter_upwards [hc.eventually (hf.isOpen_range.eventually_mem ⟨x,hg.symm⟩)] with y hy
      exact hf.toOpenPartialHomeomorph_right_inv _ hy
    exact (Atlas.goodCongr (he.fun_comp Subtype.val)).symm.trans
      ((h _ m s r z rfl).trans (DGlue.chartsCongr L.smooth (he.fun_comp j)))
  constructor
  · intro ha
    refine (hc ?_).mp ha
    obtain ⟨U,hU,hz,G,hG,he⟩ := ha
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact ((hG.continuousOn.continuousAt (hU.mem_nhds hz)).comp
      continuousAt_subtype_val).congr he
  exact fun ha => (hc (hj.isInducing.continuousAt_iff.mpr ha.1)).mpr ha

include hi hp in
lemma combined_product :
    openProduct (ambient Subtype.val) (charts L.smooth) (B.combined i) := by
  have he := B.combined_open i hi hp
  refine ⟨he,fun x => ?_⟩
  rcases sides x with ⟨t,rfl⟩|⟨b,rfl⟩
  · apply local_test left leftOpen he _ t
    rw [show B.combined i ∘ left = B.put from funext (B.onLeft i)]
    exact B.product.2
  apply local_test right rightOpen he _ b
  rw [show B.combined i ∘ right = Subtype.val ∘ i from funext (B.onRight i hi)]
  exact hp.2

theorem extend : ∃ D : PlaneChart p,
    (∀ x : rimOpen p, ∃ y : D.U, y.val = x.val ∧ D.put y = B.put x) ∧
    ∀ b : band p.T p.ρ, ∃ y : D.U, y.val = FramedFilling.flat p.T p.ρ b ∧
      ∃ t : complement a, D.put y = t.val ∧ J.keep t = p.N.a b.val := by
  obtain ⟨i,hi,hp⟩ := p.old.2.2.2
  let D : PlaneChart p := ⟨area p,areaOpen,B.combined i,B.combined_product i hi hp,area_room⟩
  exact ⟨D,fun x => ⟨left x,rfl,B.onLeft i x⟩,
    fun b => ⟨right b,rfl,i b,B.onRight i hi b,(hi b).1⟩⟩

end Annulus
end JointTopology.Cancellation.SignedChart.PlaneChart

namespace JointTopology.Cancellation
open HandleData SignedChart

/-- The rim chart and the flat disks give the two markings needed to
compare the signed model with the given rounded first attachment. -/
theorem signedModel_conditional.{u}
    (firstCompare : PlaneChart.Atlas.firstCompareType.{u})
    (rimChart : PlaneChart.rimChartType.{u}) : signedModelType.{u} := by
  intro d k q _ _ A L M C D a N c₀ S hS p
  obtain ⟨R, hR⟩ := rimChart S p
  obtain ⟨B, hleft, hdisk⟩ := R.extend
  have foot : ∀ v : Wall k (q+1),
      let x := FirstChart.block p.axes (v.1.val,v.2.val)
      ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v := by
    intro v
    obtain ⟨x, hx, hput⟩ := hR v
    obtain ⟨y, hy, he⟩ := hleft x
    exact ⟨y, hy.trans hx, he.trans hput⟩
  obtain ⟨w⟩ := B.widthExists
  obtain ⟨G⟩ := w.glued
  obtain ⟨c, K, mark⟩ := firstCompare S p c₀ hS B foot hdisk w G
  exact K.finish hS mark

end JointTopology.Cancellation

section
universe manual_level0
theorem _root_.«JointTopology».«Cancellation».«signedModel» : _root_.«JointTopology».«Cancellation».«signedModelType».{manual_level0} :=
  @_root_.«JointTopology».«Cancellation».«signedModel_conditional».{manual_level0} (@_root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«firstCompare».{manual_level0}) (@_root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«rimChart».{manual_level0})
end
