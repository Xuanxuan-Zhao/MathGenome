import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactLimits
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GlobalApprox
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Analysis.SpecificLimits.Basic

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SectionTopology
noncomputable section
open CategoryTheory TopologicalSpace Topology Filter Set
namespace FourVolumes.AN05.GlobalApprox
open SectionTopology Operations

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- At stage j keep the first j+1 coordinates within geometric distances.
The first coordinate also stays inside the interior of a fixed closed
neighborhood, so its limit satisfies the requested final tolerance. -/
private theorem diagonal {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {B : ℕ → Type*} {Y : ℕ → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, IsCompletelyMetrizableSpace (Y i)]
    (f : ∀ j, B j → ∀ i, Y i) (good : ∀ j, B (j+1) → Prop)
    (step : ∀ j (x : B j), ∃ u : ι → B (j+1), (∀ m, good j (u m)) ∧
      ∀ i ≤ j, Tendsto (fun m => f (j+1) (u m) i) atTop (𝓝 (f j x i)))
    (x : B 0) (N : Set (Y 0)) (hn : N ∈ 𝓝 (f 0 x 0))
    (E : ℕ → Y 0 → Set (Y 0)) (he : ∀ j z, E j z ∈ 𝓝 z) :
    ∃ (b : ∀ j, B j) (y : ∀ i, Y i), b 0 = x ∧ y 0 ∈ N ∧
      (∀ j, good j (b (j+1))) ∧ (∀ j, f (j+1) (b (j+1)) 0 ∈ E j (f j (b j) 0)) ∧
      ∀ i, Tendsto (fun j => f j (b j) i) atTop (𝓝 (y i)) := by
  let : ∀ i, UpgradedIsCompletelyMetrizableSpace (Y i) := fun i =>
    upgradeIsCompletelyMetrizable (Y i)
  obtain ⟨S,hs,cs,sub⟩ := exists_mem_nhds_isClosed_subset hn
  let C := fun j => {z : B j // f j z 0 ∈ interior S}
  have succ (j) (z : C j) : ∃ w : C (j+1), good j w.val ∧
      f (j+1) w.val 0 ∈ E j (f j z.val 0) ∧
      ∀ i ≤ j, dist (f j z.val i) (f (j+1) w.val i) ≤ (1/2:ℝ)^j := by
    obtain ⟨u,hg,hu⟩ := step j z.val
    have near : ∀ᶠ m in atTop, ∀ i ∈ Iic j,
        dist (f j z.val i) (f (j+1) (u m) i) ≤ (1/2:ℝ)^j := by
      apply (eventually_all_finite (finite_Iic j)).mpr
      intro i hi
      filter_upwards [Metric.tendsto_nhds.mp (hu i hi) ((1/2:ℝ)^j) (by positivity)] with m hm
      exact (dist_comm _ _).trans_le hm.le
    obtain ⟨m,hm,hm',d⟩ := (((hu 0 (Nat.zero_le _)).eventually
      (isOpen_interior.eventually_mem z.property)).and
      (((hu 0 (Nat.zero_le _)).eventually (he j _)).and near)).exists
    exact ⟨⟨u m,hm⟩,hg m,hm',d⟩
  choose next hnext using succ
  let c : ∀ j, C j := Nat.rec (motive := C) ⟨x,mem_interior_iff_mem_nhds.mpr hs⟩ next
  have lim (i) : ∃ y, Tendsto (fun j => f j (c j).val i) atTop (𝓝 y) := by
    apply (show (∃ y, Tendsto (fun j => f (j+i) (c (j+i)).val i) atTop (𝓝 y)) → _ from
      fun ⟨y,h⟩ => ⟨y,(tendsto_add_atTop_iff_nat i).mp h⟩)
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_dist_le_of_summable (fun j => (1/2:ℝ)^(j+i))
    · intro j
      rw [Nat.succ_add]
      exact (hnext (j+i) (c (j+i))).2.2 i (Nat.le_add_left _ _)
    · exact (summable_nat_add_iff i).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  choose y hy using lim
  exact ⟨fun j => (c j).val,y,rfl,sub (cs.mem_of_tendsto (hy 0)
    (Eventually.of_forall fun j => interior_subset (c j).property)),
    fun j => (hnext j (c j)).1,fun j => (hnext j (c j)).2.1,hy⟩

variable {X : TopCat.{0}} {n : ℕ} {A : ComplexSpace X} (D : Domain A n)
  (F : Modules A.ring) {a : Cn n} {R r : Polyradius n}

private abbrev Domain.O : FunctionRingSheaf D.P :=
  ⟨A.ring,D.eval,D.inj,D.image,D.res⟩

private theorem radii (rangeD : range D.e = polydisc a R) (hr : ∀ i, r.val i < R.val i) :
    ∃ ρ : ℕ → Polyradius n, ρ 0 = r ∧
      (∀ j l, (ρ j).val l < (ρ (j+1)).val l ∧ (ρ j).val l < R.val l) ∧
      (⋃ j, (region D a (ρ j) : Set X)) = univ := by
  choose u hu hmem ht using fun i => exists_seq_strictMono_tendsto' (hr i)
  let ρ : ℕ → Polyradius n
    | 0 => r
    | j+1 => ⟨fun i => u i j,fun i => (r.property i).trans (hmem i j).1⟩
  refine ⟨ρ,rfl,?_,eq_univ_of_forall ?_⟩
  · rintro (_|j) i
    · exact ⟨(hmem i 0).1,hr i⟩
    · exact ⟨hu i (Nat.lt_succ_self j),(hmem i j).2⟩
  · intro x
    have hx : D.e x ∈ polydisc a R := rangeD ▸ mem_range_self x
    have ev : ∀ᶠ j in atTop, ∀ i, ‖D.e x i - a i‖ < u i j :=
      eventually_all.mpr fun i => (ht i).eventually (lt_mem_nhds (hx i))
    obtain ⟨j,hj⟩ := ev.exists
    exact mem_iUnion.mpr ⟨j+1,hj⟩

private def disk (a : Cn n) (r : Polyradius n) : Opens (Cn n) :=
  ⟨polydisc a r,by
    simp only [polydisc, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const⟩

private def coeff {V : Set (Cn n)} (sub : polydisc a r ⊆ V) {g : Cn n → ℂ}
    (hg : DifferentiableOn ℂ g V) : Coeff (disk a r) :=
  ⟨⟨fun z => g z.val, (hg.mono sub).continuousOn.domRestrict⟩,
    g,(holomorphicIff (disk a r).isOpen).mpr (hg.mono sub),fun _ => rfl⟩

private def poly (a : Cn n) (c : MultiIndex n → ℂ) (L : Finset (MultiIndex n)) (z : Cn n) :=
  ∑ α ∈ L, c α * multiPow (z-a) α

private lemma diffPoly (a : Cn n) (c : MultiIndex n → ℂ) (L : Finset (MultiIndex n)) :
    Differentiable ℂ (poly a c L) := by
  unfold poly multiPow
  simp only [Pi.sub_apply]
  fun_prop

open private separateOfDiff from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.HoloLimits

private lemma taylor {V : Set (Cn n)} (ho : IsOpen V) (sub : closedPolydisc a r ⊆ V)
    {g : Cn n → ℂ} (hg : DifferentiableOn ℂ g V) :
    ∃ c : MultiIndex n → ℂ, Tendsto
      (fun L => coeff (a := a) (r := r) (Subset.refl _) (diffPoly a c L).differentiableOn)
      atTop (𝓝 (coeff (a := a) (r := r) (fun _ hx => sub (fun i => (hx i).le)) hg)) := by
  obtain ⟨_,_,c,_,_,hu⟩ := (productCauchy sub hg.continuousOn (separateOfDiff ho hg)).2
  refine ⟨c,tendsto_subtype_rng.mpr
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr ?_)⟩
  intro K hk
  have small (i : Fin n) : ∃ b : ℝ, 0 < b ∧ b < r.val i ∧
      ∀ z ∈ K, ‖z.val i - a i‖ ≤ b := by
    rcases K.eq_empty_or_nonempty with h|h
    · exact ⟨_,half_pos (r.property i),half_lt_self (r.property i),by simp [h]⟩
    obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn h
      (show Continuous (fun z : disk a r => ‖z.val i - a i‖) from (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).norm).continuousOn
    obtain ⟨b,hb,hb'⟩ := exists_between (show ‖z.val i - a i‖ < r.val i from z.property i)
    exact ⟨b,(norm_nonneg _).trans_lt hb,hb',fun w hw => (hm hw).trans hb.le⟩
  choose b pos lt bound using small
  intro S hS
  filter_upwards [hu ⟨b,pos⟩ lt S hS] with L hL z hz
  exact hL z.val (fun i => bound i z hz)

private lemma complete [SecondCountableTopology X] (hm : matchingType) (hf : coherent F)
    (U : Opens X) :
    letI := canonical A F U
    IsCompletelyMetrizableSpace (Sections F U) ∧ IsTopologicalAddGroup (Sections F U) := by
  let := canonical A F U
  obtain ⟨hg,_,_,ht,hc,h⟩ := (hm A F hf U).1
  let := IsTopologicalAddGroup.rightUniformSpace (Sections F U)
  have : IsUniformAddGroup (Sections F U) := isUniformAddGroup_of_addCommGroup
  have := IsUniformAddGroup.uniformity_countably_generated (α := Sections F U)
  exact ⟨inferInstance,hg⟩

/-- On one coordinate polydisc the singleton cover identifies the
canonical topology with the quotient topology of this generating row. -/
private lemma liftContinuous [SecondCountableTopology X] (hm : matchingType) (hf : coherent F)
    (hD : polydisc a r ⊆ range D.e) {p : ℕ} (t : Fin p → Sections F (region D a r))
    (ht : generates F t) :
    ∃ q : Coeff (disk a r) → Scalars A.ring (region D a r),
      (∀ b (x : region D a r), D.eval _ (q b) x = b.val ⟨D.e x.val,x.property⟩) ∧
      @Continuous _ _ _ (canonical A F (region D a r))
        (fun b : Fin p → Coeff (disk a r) => ∑ i, q (b i) • t i) := by
  let W := region D a r
  have im : D.e '' (W : Set X) = polydisc a r := by
    change D.e '' (D.e ⁻¹' polydisc a r) = _
    rw [image_preimage_eq_inter_range, inter_eq_self_of_subset_left hD]
  have ex (b : Coeff (disk a r)) : ∃ s : Scalars A.ring W,
      ∀ x : W, D.eval W s x = b.val ⟨D.e x.val,x.property⟩ := by
    obtain ⟨g,hg,eg⟩ := b.property
    have pred := (D.holo W (fun x => b.val ⟨D.e x.val,x.property⟩)).mpr
      ⟨g,by rw [im]; exact hg,fun x => eg ⟨_,x.property⟩⟩
    obtain ⟨s,hs⟩ := (D.image W _).mpr pred
    exact ⟨s,congrFun hs⟩
  choose q eq using ex
  have full : W ≤ D.chart.domain := by rw [D.full]; exact le_top
  let P : Patch A F := {
    dim := n
    e := D.chart
    D := disk a r
    disk := ⟨a,r,rfl⟩
    inside := by
      intro z hz
      obtain ⟨x,rfl⟩ := hD hz
      let y : D.chart.domain := ⟨x,by rw [D.full]; trivial⟩
      exact D.coord y ▸ D.chart.inside y
    W := W
    sub := full
    cut := fun z => by rw [D.coord]; rfl
    q := q
    germs := fun b g hg eg x => D.germs W (q b) _ g hg
      (fun y => (eg ⟨_,y.property⟩).trans (eq b y).symm) x _ _ im.subset
    rank := p
    row := t
    gen := ht }
  let B : On A F W := ⟨P,le_rfl⟩
  refine ⟨q,eq,?_⟩
  change @Continuous _ _ _ (canonical A F W) P.lift
  rw [(hm A F hf W).2 {B} (countable_singleton B) (fun x hx => ⟨B,rfl,hx⟩)]
  apply continuous_iInf_rng.mpr
  rintro ⟨Q,hQ⟩
  obtain rfl : Q = B := hQ
  apply continuous_induced_rng.mpr
  change @Continuous _ _ _ P.space (fun b => restrict F le_rfl (P.lift b))
  simp only [rid]
  exact continuous_coinduced_rng

private abbrev closed (a : Cn n) (r : Polyradius n) := D.e ⁻¹' closedPolydisc a r

private lemma imageClosed (hd : closedPolydisc a r ⊆ range D.e) :
    D.e '' closed D a r = closedPolydisc a r :=
  (image_preimage_eq_inter_range).trans (inter_eq_self_of_subset_left hd)

/-- Lift a neighborhood representative through the larger row, then
take Taylor sums of its coefficients in the ambient coordinates. -/
private lemma oneStep [SecondCountableTopology X] (hm : matchingType) (hf : coherent F)
    {b : Polyradius n} (hd : closedPolydisc a r ⊆ range D.e)
    (lt : ∀ i, r.val i < b.val i) (T : CompactLimits.Row D.O F (closed D a b))
    {V : Opens X} (h : closed D a r ⊆ V) (s : Sections F V) :
    let U := region D a r
    let W := region D a b
    letI := canonical A F U
    ∃ u : Finset (MultiIndex n) → Sections F W, (∀ L, PolynomialSection D F a W (u L)) ∧
      Tendsto (fun L => restrict F (show U ≤ W from fun _ hx i => (hx i).trans (lt i)) (u L))
        atTop (𝓝 (restrict F (show U ≤ V from fun _ hx => h (fun i => (hx i).le)) s)) := by
  let U := region D a r
  let W := region D a b
  let := canonical A F U
  have uw : U ≤ W := fun _ hx i => (hx i).trans (lt i)
  have cw : (W : Set X) ⊆ closed D a b := fun _ hx i => (hx i).le
  have cu : (U : Set X) ⊆ closed D a r := fun _ hx i => (hx i).le
  have w : W ≤ T.U := cw.trans T.gen.1
  have u := uw.trans w
  have gen {Z : Opens X} (l : Z ≤ W) : generates F (fun i => restrict F (l.trans w) (T.s i)) := by
    intro Y k y x hx
    obtain ⟨B,j,m,v,e⟩ := T.gen.2 Y (k.trans (l.trans w)) y x (cw (l (k hx))) hx
    exact ⟨B,j,m,v,(shrink T.s _ _ _).trans e⟩
  obtain ⟨q,eq,cont⟩ := liftContinuous D F hm hf (fun _ hx => hd (fun i => (hx i).le))
    (fun i => restrict F u (T.s i)) (gen uw)
  have inc : closed D a r ⊆ closed D a b := fun _ hx i => (hx i).trans (lt i).le
  obtain ⟨Z,zT,zV,zK,hl⟩ := T.lift _ inc ⟨n,D.e,a,r,D.emb,imageClosed D hd,D.holo⟩
    V h 1 (fun _ => s)
  obtain ⟨v,hv⟩ := hl 0
  have uz : U ≤ Z := cu.trans zK
  have hZ := D.emb.isOpenMap _ Z.isOpen
  have sub : closedPolydisc a r ⊆ D.e '' (Z : Set X) := by
    rw [← imageClosed D hd]
    exact image_mono zK
  choose g hg eg using fun i => (D.holo Z _).mp ((D.image Z _).mp ⟨v i,rfl⟩)
  let dg := fun i => (holomorphicIff hZ).mp (hg i)
  choose c hc using fun i => taylor hZ sub (dg i)
  have get (L : Finset (MultiIndex n)) (i : Fin T.p) :
      ∃ d : Scalars A.ring W, ∀ x : W, D.eval W d x = poly a (c i) L (D.e x.val) := by
    obtain ⟨d,ed⟩ := (D.image W (fun x => poly a (c i) L (D.e x.val))).mpr
      ((D.holo W _).mpr ⟨_,(holomorphicIff (D.emb.isOpenMap _ W.isOpen)).mpr
        (diffPoly a (c i) L).differentiableOn,fun _ => rfl⟩)
    exact ⟨d,congrFun ed⟩
  choose d ed using get
  refine ⟨fun L => familyMap F T.s w (d L),fun L =>
    ⟨T.p,_,d L,gen (le_refl W),shrink T.s _ _ _,fun i => ⟨c i,L,ed L i⟩⟩,?_⟩
  let f := fun L i => coeff (a := a) (r := r) (Subset.refl _)
    (diffPoly a (c i) L).differentiableOn
  let f₀ := fun i => coeff (a := a) (r := r) (fun _ hx => sub (fun j => (hx j).le)) (dg i)
  have cv : Tendsto f atTop (𝓝 f₀) := tendsto_pi_nhds.mpr hc
  have e₀ : (fun i => q (f₀ i)) = restrictTuple A.ring uz v := by
    funext i
    apply D.inj
    funext x
    rw [eq]
    exact (eg i ⟨x.val,uz x.property⟩).trans (D.res (homOfLE uz) (v i) x).symm
  have e (L) : (fun i => q (f L i)) = restrictTuple A.ring uw (d L) := by
    funext i
    apply D.inj
    funext x
    rw [eq]
    exact ((ed L i ⟨x.val,uw x.property⟩).symm).trans (D.res (homOfLE uw) (d L i) x).symm
  have lim := (cont.tendsto f₀).comp cv
  change Tendsto (fun L => familyMap F T.s u (fun i => q (f L i))) atTop
    (𝓝 (familyMap F T.s u (fun i => q (f₀ i)))) at lim
  rw [e₀,← familyMap_restrict F T.s zT uz,hv,rr] at lim
  exact lim.congr' (Eventually.of_forall fun L => by rw [e]; exact (familyMap_restrict F T.s w uw (d L)).symm)

/-- Eventually both sections on any overlap come from the same stage.
Uniqueness of limits makes the limiting sections compatible. -/
private lemma glue [SecondCountableTopology X] (hm : matchingType) (hr : restrictionType)
    (hf : coherent F) (U : ℕ → Opens X) (cov : (⋃ i, (U i : Set X)) = univ)
    (W : ℕ → Opens X) (t : ∀ j, Sections F (W j)) (inc : ∀ i j, i ≤ j → U i ≤ W j)
    (y : ∀ i, Sections F (U i))
    (lim : ∀ i, letI := canonical A F (U i)
                Tendsto (fun j => if h : i ≤ j then restrict F (inc i j h) (t j) else 0)
                  atTop (𝓝 (y i))) :
    ∃ g : Sections F ⊤, ∀ i, restrict F le_top g = y i := by
  have c : TopCat.Presheaf.IsCompatible (underlying F).presheaf U y := by
    intro i j
    let Z := U i ⊓ U j
    let := canonical A F Z
    obtain ⟨_,_,_,ht,_⟩ := (hm A F hf Z).1
    have left : Z ≤ U i := inf_le_left
    have right : Z ≤ U j := inf_le_right
    let : ∀ k, TopologicalSpace (Sections F (U k)) := fun k => canonical A F (U k)
    have li := ((hr A F hf _ _ left).tendsto _).comp (lim i)
    have lj := ((hr A F hf _ _ right).tendsto _).comp (lim j)
    change restrict F left (y i) = restrict F right (y j)
    apply tendsto_nhds_unique li
    apply lj.congr'
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with k hi hj
    simp only [Function.comp_apply,dite_eq_left hi,dite_eq_left hj,rr]
  have cover : (⊤ : Opens X) ≤ iSup U := by
    intro x _
    exact Opens.mem_iSup.mpr (mem_iUnion.mp (show x ∈ ⋃ i, (U i : Set X) by rw [cov]; trivial))
  obtain ⟨g,hg,_⟩ := (underlying F).existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) cover y c
  exact ⟨g,hg⟩

private structure Near (K : Set X) where
  V : Opens X
  sub : K ⊆ V
  s : Sections F V

private theorem exhaust (hm : matchingType) (hr : restrictionType)
    (rows : ∀ {X : TopCat.{0}} {n} {A : ComplexSpace X} (D : Domain A n)
      (F : Modules A.ring), coherent F → ∀ (a : Cn n) (b : Polyradius n),
      closedPolydisc a b ⊆ range D.e → Nonempty (CompactLimits.Row D.O F (closed D a b))) :
    statement := by
  intro X n A D F hf a R r rangeD lt V h s
  let := D.emb.isEmbedding.secondCountableTopology
  obtain ⟨ρ,rfl,hρ,cov⟩ := radii D rangeD lt
  intro U₀ i₀ N hn E he
  let U := fun j => region D a (ρ j)
  let K := fun j => closed D a (ρ j)
  let B := fun j => Near F (K j)
  let Y := fun i => ↥(Sections F (U i))
  let : ∀ i, TopologicalSpace (Y i) := fun i => canonical A F (U i)
  have : ∀ i, IsCompletelyMetrizableSpace (Y i) := fun i => (complete F hm hf (U i)).1
  have : IsTopologicalAddGroup (Y 0) := (complete F hm hf (U 0)).2
  have hd (j) : closedPolydisc a (ρ j) ⊆ range D.e := by
    rw [rangeD]
    exact fun _ hx i => (hx i).trans_lt (hρ j i).2
  have incl (j) : K j ⊆ U (j+1) := fun _ hx i => (hx i).trans_lt (hρ j i).1
  have inner (j) : (U j : Set X) ⊆ K j := fun _ hx i => (hx i).le
  have mono : Monotone U := monotone_nat_of_le_succ fun j => (inner j).trans (incl j)
  have sub (j) (x : B j) (i) (hi : i ≤ j) : U i ≤ x.V :=
    (mono hi).trans (show U j ≤ x.V from (inner j).trans x.sub)
  let f : ∀ j, B j → ∀ i, Y i := fun j x i =>
    if hi : i ≤ j then restrict F (sub j x i hi) x.s else 0
  let good := fun (j : ℕ) (x : B (j+1)) => PolynomialSection D F a x.V x.s
  have step (j) (x : B j) : ∃ u : Finset (MultiIndex n) → B (j+1),
      (∀ m, good j (u m)) ∧ ∀ i ≤ j,
        Tendsto (fun m => f (j+1) (u m) i) atTop (𝓝 (f j x i)) := by
    let T := Classical.choice (rows D F hf a (ρ (j+2)) (hd _))
    obtain ⟨v,hv,cv⟩ := oneStep D F hm hf (hd j)
      (fun l => (hρ j l).1.trans (hρ (j+1) l).1) T x.sub x.s
    refine ⟨fun L => ⟨U (j+2),incl (j+1),v L⟩,hv,?_⟩
    intro i hi
    have c := ((hr A F hf (U j) (U i) (mono hi)).tendsto _).comp cv
    simp only [f,dite_eq_left hi,dite_eq_left (Nat.le_succ_of_le hi)]
    simp only [Function.comp_def,rr] at c
    exact c
  let x : B 0 := ⟨V,h,s⟩
  let E' := fun j (z : Y 0) => {w : Y 0 | w - z ∈ E j}
  have he' (j) (z : Y 0) : E' j z ∈ 𝓝 z := by
    have d : Tendsto (fun w : Y 0 => w - z) (𝓝 z) (𝓝 (0 : Y 0)) := by
      simpa only [sub_self] using (show Continuous (fun w : Y 0 => w - z) from
        continuous_id.sub continuous_const).tendsto z
    exact d (he j)
  have init : f 0 x 0 = restrict F i₀ s := by simp [f,x]
  obtain ⟨b,y,hb,hy,hg,err,lim⟩ := diagonal (Y := Y) f good step x N
    (by rw [init]; exact hn) E' he'
  obtain ⟨g,gl⟩ := glue F hm hr hf U cov (fun j => (b j).V) (fun j => (b j).s)
    (fun i j => sub j (b j) i) y lim
  refine ⟨g,ρ,fun j => (b j).V,fun j => (b j).s,fun j => sub j (b j) 0 (Nat.zero_le _),
    ?_,rfl,hρ,cov,fun j => (b j).sub,?_,?_,hg,?_,?_⟩
  · exact (gl 0).symm ▸ hy
  · exact congrArg Near.V hb
  · have eq := (congrArg (fun z => f 0 z 0) hb).trans init
    simpa only [f,dite_eq_left le_rfl] using eq
  · intro j
    simpa only [E',mem_ofPred_eq,f,dite_eq_left (Nat.zero_le _)] using err j
  · have l := lim 0
    rw [← gl 0] at l
    simpa only [f,dite_eq_left (Nat.zero_le _)] using l

/-- Use block generation and lifting on a larger compact at each step. -/
theorem approximate_conditional (hm : SectionTopology.matchingType)
    (hr : SectionTopology.restrictionType) : statement := by
  apply exhaust hm hr
  intro X n A D F hf a b hd
  exact (CompactLimits.rows (O := D.O) BlockAB.cartan D.emb D.holo hf (imageClosed D hd)).2

end FourVolumes.AN05.GlobalApprox

theorem _root_.«FourVolumes».«AN05».«GlobalApprox».«approximate» : _root_.«FourVolumes».«AN05».«GlobalApprox».«statement» :=
  @_root_.«FourVolumes».«AN05».«GlobalApprox».«approximate_conditional» (@_root_.«FourVolumes».«AN05».«SectionTopology».«matching») (@_root_.«FourVolumes».«AN05».«SectionTopology».«restriction»)
