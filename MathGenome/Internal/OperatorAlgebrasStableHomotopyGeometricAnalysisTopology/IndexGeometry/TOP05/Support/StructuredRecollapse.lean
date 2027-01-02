import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StructuredZeroCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredRecollapse

noncomputable section
open Set Filter Topology JointGeometry.Spectra.Specs
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.StructuredRecollapse
open BordismSpec StructuredZeroSpec StructuredZeroCore JointGeometry.UniversalBundle
variable {G : StructureGroup} {n : ℕ} {X : TopCat.{0}} {A : Cycle G n X}

open FramedCollapseSpec

private lemma extendClosed {U Y Z : Type} [TopologicalSpace U] [TopologicalSpace Y]
    [TopologicalSpace Z] {j : U → Y} (hj : IsOpenEmbedding j) {K : Set Y}
    (hk : IsClosed K) (hs : K ⊆ range j) {g : U → Z} (cg : Continuous g)
    (z : Z) (hz : ∀ u, j u ∉ K → g u = z) :
    ∃ F : C(Y,Z), (∀ u, F (j u) = g u) ∧ ∀ y ∉ range j, F y = z := by
  let F := Function.extend j g (fun _ => z)
  have inside (u : U) : F (j u) = g u := hj.injective.extend_apply _ _ _
  have outside (y : Y) (hy : y ∉ range j) : F y = z := Function.extend_apply' _ _ _ hy
  refine ⟨⟨F,continuous_iff_continuousAt.mpr ?_⟩,inside,outside⟩
  intro y
  by_cases h : y ∈ range j
  · obtain ⟨u,rfl⟩ := h
    rw [← hj.continuousAt_iff, show F ∘ j = g from funext inside]
    exact cg.continuousAt
  · apply continuousAt_const.congr
    filter_upwards [hk.isOpen_compl.mem_nhds (show y ∈ Kᶜ from mt (@hs y) h)] with w hw
    by_cases e : w ∈ range j
    · obtain ⟨u,rfl⟩ := e
      exact ((inside u).trans (hz u hw)).symm
    exact (outside w e).symm

variable {b c : ℝ} {f : Map G A.r A.q A.d X}

private def loc (p : Normal A) : S A.d := ↑(offset A p)

private lemma cloc (A : Cycle G n X) : Continuous (loc (A := A)) :=
  OnePoint.continuous_coe.comp ((A.embedded.2.1.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).add (continuous_snd.comp continuous_subtype_val))

private lemma unshrink {p : Normal A} (hp : 0 < denom (-b) p) :
    shrink b (shrink (-b) p) = p := by simpa using shrink_cancel hp

private lemma inside (hb : 0 < b) (p : Normal A) : 0 < denom (-b) (shrink b p) :=
  (denom_cancel (denom_pos hb p)).symm ▸ inv_pos.mpr (denom_pos hb p)

private lemma zeroRead (h : Extracts f A) (x : A.M) :
    Reads (f.f ↑(A.emb x)) (A.data x).plane 0 (A.label x) := by
  obtain ⟨_,_,_,_,h⟩ := h
  obtain ⟨P,v,e,hp,_⟩ := h x
  rw [eq_of_heq e]
  exact hp

private lemma hitCenter (h : Extracts f A) {y : V A.d} (hy : Hit (f.f ↑y)) :
    ∃ x, A.emb x = y := by
  obtain ⟨_,_,_,e,_⟩ := h
  have hy' : y ∈ zeros f := hy
  rw [e] at hy'
  exact hy'

private def diskMap (A : Cycle G n X) (b : ℝ) (p : Normal A) := loc (shrink b p)

private lemma center_loc (x : A.M) : loc (StructuredZeroCore.center A x) = ↑(A.emb x) := by
  simp [loc,offset,StructuredZeroCore.center]

private lemma center_pos (x : A.M) : 0 < denom c (StructuredZeroCore.center A x) := by
  simp [denom,StructuredZeroCore.center,squaredLength]

private lemma disk_mem {p : Normal A} (hp : 0 < denom (-b) p) :
    loc p ∈ range (diskMap A b) :=
  ⟨shrink (-b) p, congrArg loc (unshrink hp)⟩

/-- The smaller tube (parameter c) lies in K, a closed subset of the larger tube. -/
private structure Window (f : Map G A.r A.q A.d X) where
  b : ℝ
  c : ℝ
  hb : 0 < b
  hc : 0 < c
  big : IsOpenEmbedding (diskMap A b)
  small : IsOpenEmbedding (tube A c)
  finite : ∀ p : Normal A, 0 < denom (-b) p →
    ∃ P a, Reads (f.f (loc p)) P (vectorAt f (offset A p)) a
  K : Set (S A.d)
  closed : IsClosed K
  sub : K ⊆ range (diskMap A b)
  covers : ∀ p, diskMap A c p ∈ K
  less : b < c

private lemma window (hf : Regular f) (h : Extracts f A) : Nonempty (Window f) := by
  let P := fun p : Normal A => ∃ Q a, Reads (f.f (loc p)) Q (vectorAt f (offset A p)) a
  have co : Continuous (offset A) := (A.embedded.2.1.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).add (continuous_snd.comp continuous_subtype_val)
  have hp (x : A.M) : ∀ᶠ p in 𝓝 (StructuredZeroCore.center A x), P p := by
    have hz : A.emb x ∈ zeros f := ⟨_,_,zeroRead h x⟩
    have ct : Tendsto (offset A) (𝓝 (StructuredZeroCore.center A x)) (𝓝 (A.emb x)) := by
      simpa only [show offset A (StructuredZeroCore.center A x) = A.emb x by
          simp [offset,StructuredZeroCore.center]] using (co.continuousAt (x := StructuredZeroCore.center A x)).tendsto
    exact ct.eventually (vector_germ hf ⟨_,hz⟩).2
  obtain ⟨b,hb,eb,pb⟩ := (tube_open A hp).exists
  have ej : IsOpenEmbedding (diskMap A b) := OnePoint.isOpenEmbedding_coe.comp eb
  let : CompactSpace A.M := A.closed.1
  have ck : IsCompact (range (loc ∘ StructuredZeroCore.center A)) := isCompact_range ((cloc A).comp
    ((continuous_id.prodMk continuous_const).subtype_mk _))
  obtain ⟨O,ho,hs,hk⟩ := ck.exists_isOpen_closure_subset
    (ej.isOpen_range.mem_nhdsSet.mpr (by rintro _ ⟨x,rfl⟩; exact disk_mem (center_pos x)))
  have po (x : A.M) : ∀ᶠ p in 𝓝 (StructuredZeroCore.center A x), loc p ∈ O :=
    (cloc A).continuousAt.eventually (ho.eventually_mem (hs ⟨x,rfl⟩))
  obtain ⟨c,⟨hc,ec,pc⟩,hlt⟩ := ((tube_open A po).and (eventually_gt_atTop b)).exists
  refine ⟨⟨b,c,hb,hc,ej,ec,?_,closure O,isClosed_closure,hk,
    fun p => subset_closure (pc p),hlt⟩⟩
  intro p hpos
  simpa only [unshrink hpos,P] using pb (shrink (-b) p)


private def weight (c : ℝ) (p : Normal A) := Real.sqrt (denom (-c) p)

namespace Window
variable (W : Window f)

private lemma small_mem {p : Normal A} (hp : 0 < denom (-W.c) p) : loc p ∈ W.K := by
  have e : diskMap A W.c (shrink (-W.c) p) = loc p := congrArg loc (unshrink hp)
  exact e ▸ W.covers _

private lemma nested {p : Normal A} (hp : 0 < denom (-W.c) p) :
    0 < denom (-W.b) p := by
  unfold denom at *
  exact hp.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (neg_le_neg W.less.le) (squaredLength_nonneg _)))

private lemma cutoff :
    ∃ β : C(S A.d,ℝ), (∀ p : Normal A, 0 < denom (-W.b) p → β (loc p) = weight W.c p) ∧
      (∀ y ∉ W.K, β y = 0) ∧ ∀ y, 0 ≤ β y := by
  have cz : Continuous (fun p : Normal A => weight W.c (shrink W.b p)) :=
    (denom_cont A (-W.c)).sqrt.comp (shrink_open A W.hb).continuous
  have vanish (p : Normal A) (hp : diskMap A W.b p ∉ W.K) :
      weight W.c (shrink W.b p) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (le_of_not_gt (fun e => hp (W.small_mem e)))
  obtain ⟨β,hβ,he⟩ := extendClosed W.big W.closed W.sub cz 0 vanish
  refine ⟨β,?_,?_,?_⟩
  · intro p hp
    simpa only [diskMap,unshrink hp] using hβ (shrink (-W.b) p)
  · intro y hy
    by_cases h : y ∈ range (diskMap A W.b)
    · obtain ⟨p,rfl⟩ := h
      exact (hβ p).trans (vanish p hy)
    exact he y h
  · intro y
    by_cases h : y ∈ range (diskMap A W.b)
    · obtain ⟨p,rfl⟩ := h
      rw [hβ]
      exact Real.sqrt_nonneg _
    rw [he y h]

private lemma inj {p q : Normal A} (hp : 0 < denom (-W.b) p)
    (hq : 0 < denom (-W.b) q) (e : loc p = loc q) : p = q := by
  have he := W.big.injective (a₁ := shrink (-W.b) p) (a₂ := shrink (-W.b) q)
    (by simpa only [diskMap,unshrink hp,unshrink hq] using e)
  simpa only [unshrink hp,unshrink hq] using congrArg (shrink W.b) he
end Window


private def scale (p : Normal A) (t : I) : Normal A :=
  ⟨(p.val.1,t.val • p.val.2),Submodule.smul_mem _ _ p.property⟩

private lemma scale_pos {p : Normal A} (hb : 0 < b) (hp : 0 < denom (-b) p) (t : I) :
    0 < denom (-b) (scale p t) := by
  change 0 < 1 + -b * squaredLength (t.val • p.val.2)
  rw [squaredLength_smul]
  exact hp.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_left
    (mul_le_of_le_one_left (squaredLength_nonneg _) (pow_le_one₀ t.property.1 t.property.2))
    (neg_nonpos.mpr hb.le)))

private def input (f : Map G A.r A.q A.d X) (y : I × Normal A) :=
  f.f (loc (scale y.2 y.1))

private def num (f : Map G A.r A.q A.d X) (y : I × Normal A) :=
  (secantField (vectorAt f) ∘ alongNormal A) (y.2,y.1.val)

private lemma cinput (f : Map G A.r A.q A.d X) : Continuous (input f) := by
  have cs : Continuous (fun y : I × Normal A => scale y.2 y.1) :=
    ((continuous_subtype_val.comp continuous_snd).fst.prodMk
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd).snd)).subtype_mk _
  exact f.f.continuous.comp ((cloc A).comp cs)

private lemma input0 (p : Normal A) :
    input f (0,p) = f.f ↑(A.emb p.val.1) := by simp [input,scale,loc,offset]

private lemma num0 (h : Extracts f A) (p : Normal A) :
    num f (0,p) = ((A.data p.val.1).iso ⟨p.val.2,p.property⟩).val :=
  (divided_normal h p).2.1

variable (D : FiberTarget G A.r A.q X) (W : Window f)

/-- A noncentral normal ray cannot hit another zero inside the larger tube.
At time zero the normal isomorphism gives the same nonvanishing conclusion. -/
private lemma readNum (h : Extracts f A) {p : Normal A} (hp : 0 < denom (-W.b) p)
    (t : I) : ∃ P u a, Reads (input f (t,p)) P u a ∧ num f (t,p) ∈ P.space ∧
      (weight W.c p = 0 → num f (t,p) ≠ 0) := by
  have hn (hw : weight W.c p = 0) (hz : p.val.2 = 0) : False := by
    simp [weight,denom,hz,squaredLength] at hw
  by_cases ht : t.val = 0
  · have e : t = 0 := Subtype.ext ht
    subst t
    rw [input0,num0 h]
    refine ⟨_,_,_,zeroRead h _,((A.data p.val.1).iso
      ⟨p.val.2,p.property⟩).property,?_⟩
    intro hw he
    have he' := (A.data p.val.1).iso.map_eq_zero_iff.mp
      (show (A.data p.val.1).iso ⟨p.val.2,p.property⟩ = 0 from Subtype.ext he)
    exact hn hw (congrArg Subtype.val he')
  have hs := scale_pos W.hb hp t
  obtain ⟨P,a,hr⟩ := W.finite _ hs
  have he : vectorAt f (offset A (scale p t)) = t.val • num f (t,p) :=
    (divided_normal h p).2.2 _
  refine ⟨P,_,a,hr,?_,?_⟩
  · have hm := P.space.smul_mem t.val⁻¹ hr.1
    rwa [he,inv_smul_smul₀ ht] at hm
  intro hw hz
  rw [hz,smul_zero] at he
  rw [he] at hr
  obtain ⟨x,hx⟩ := hitCenter h (y := offset A (scale p t)) ⟨_,_,hr⟩
  have eq := W.inj hs (center_pos x) (by rw [center_loc,hx]; rfl)
  have ez : t.val • p.val.2 = 0 := congrArg (fun z : Normal A => z.val.2) eq
  exact hn hw ((smul_eq_zero.mp ez).resolve_left ht)

private lemma coordNum (h : Extracts f A) {p : Normal A} (hp : 0 < denom (-W.b) p)
    (t : I) : D.coord (input f (t,p)) = ↑(t.val • num f (t,p)) := by
  obtain ⟨P,a,hr⟩ := W.finite _ (scale_pos W.hb hp t)
  exact (D.coord_read hr).trans (congrArg OnePoint.some ((divided_normal h p).2.2 _))


include D in
private lemma cnum (h : Extracts f A) {y : I × Normal A} (hp : 0 < denom (-W.b) y.2) :
    ContinuousAt (num f) y := by
  have ct : Continuous (fun z : I × Normal A => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  by_cases ht : y.1.val = 0
  · exact (divided_normal h y.2).1.comp_of_eq
      (continuous_snd.prodMk ct).continuousAt (Prod.ext rfl ht)
  obtain ⟨g,cg,eg⟩ := finite_germ (D.coord_cont.comp (cinput f)).continuousAt
    (coordNum D W h hp y.1)
  apply ((ct.continuousAt.inv₀ ht).smul cg).congr
  filter_upwards [eg,ct.continuousAt.eventually (eventually_ne_nhds ht),
    ((denom_cont A (-W.b)).comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds hp)] with z hz ht' hp'
  have e := OnePoint.coe_injective (hz.symm.trans (coordNum D W h hp' z.1))
  change z.1.val⁻¹ • g z = num f z
  rw [e,inv_smul_smul₀ ht']

private def radial (y : I × Normal A) :=
  D.move (input f y) ↑(num f y) (weight W.c y.2)

private lemma radialPole (h : Extracts f A) {p : Normal A} (hp : 0 < denom (-W.b) p)
    (t : I) (hw : weight W.c p = 0) :
    radial D W (t,p) = (Target G A.r A.q X).point := by
  obtain ⟨_,_,_,_,_,hn⟩ := readNum W h hp t
  unfold radial
  dsimp only
  rw [hw]
  exact D.move_zero _ _ (OnePoint.coe_injective.ne (hn hw))

private lemma cradial (h : Extracts f A) {y : I × Normal A} (hp : 0 < denom (-W.b) y.2) :
    ContinuousAt (radial D W) y := by
  apply D.move_cont (cinput f).continuousAt
    (OnePoint.continuous_coe.continuousAt.comp (cnum D W h hp))
    ((denom_cont A (-W.c)).sqrt.comp continuous_snd).continuousAt
  filter_upwards [((denom_cont A (-W.b)).comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds hp)] with z hz
  obtain ⟨_,_,_,hr,hm,hn⟩ := readNum W h hz z.1
  exact D.move_ok hr hm hn


/-- Extend across the exterior by the pole. Time runs from the derivative to
the pinched map, so the final based homotopy uses this family in reverse. -/
private lemma radialFamily (h : Extracts f A) :
    ∃ H : C(I × S A.d, Target G A.r A.q X),
      (∀ t p, 0 < denom (-W.b) p → H (t,loc p) = radial D W (t,p)) ∧
      ∀ t y, y ∉ range (diskMap A W.b) → H (t,y) = (Target G A.r A.q X).point := by
  let j := Prod.map (id : I → I) (diskMap A W.b)
  let k := Prod.map (id : I → I) (@shrink G n X A W.b)
  have cj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap W.big
  have ck : Continuous k := continuous_id.prodMap (shrink_open A W.hb).continuous
  have cr : Continuous (radial D W ∘ k) := continuous_iff_continuousAt.mpr fun y =>
    (cradial D W h (y := k y) (inside W.hb y.2)).comp ck.continuousAt
  have hs : Prod.snd ⁻¹' W.K ⊆ range j := by
    rintro ⟨t,y⟩ hy
    obtain ⟨p,rfl⟩ := W.sub (show y ∈ W.K from hy)
    exact ⟨(t,p),rfl⟩
  have hz (u : I × Normal A) (hu : j u ∉ Prod.snd ⁻¹' W.K) :
      (radial D W ∘ k) u = (Target G A.r A.q X).point :=
    radialPole D W h (inside W.hb u.2) u.1
      (Real.sqrt_eq_zero_of_nonpos (le_of_not_gt (fun e => hu (W.small_mem e))))
  obtain ⟨H,hi,ho⟩ := extendClosed cj (W.closed.preimage continuous_snd) hs cr _ hz
  refine ⟨H,?_,?_⟩
  · intro t p hp
    simpa only [j,k,Prod.map_apply,id_eq,Function.comp_apply,diskMap,unshrink hp]
      using hi (t,shrink (-W.b) p)
  · intro t y hy
    apply ho
    rintro ⟨u,e⟩
    exact hy ⟨u.2,congrArg Prod.snd e⟩

private lemma poleCoord :
    D.coord (Target G A.r A.q X).point = ∞ := by
  unfold FiberTarget.coord
  rw [D.point]
  rfl


/-- Pinch the complement by interpolating the divisor from one to the cutoff. -/
private lemma first (hg : Admissible G A.r A.q) (h : Extracts f A)
    (β : C(S A.d,ℝ)) (hb : ∀ y, 0 ≤ β y)
    (hc : ∀ x, 0 < β ↑(A.emb x)) :
    ∃ H : C(I × S A.d, Target G A.r A.q X),
      (∀ t, H (t,∞) = (Target G A.r A.q X).point) ∧ (∀ y, H (0,y) = f.f y) ∧
      ∀ y, H (1,y) = D.move (f.f y) (D.coord (f.f y)) (β y) := by
  let a := fun z : I × S A.d => (1-z.1.val) + z.1.val * β z.2
  have ca : Continuous a := by unfold a; fun_prop
  let g := fun z : I × S A.d => f.f z.2
  have cg : Continuous g := f.f.continuous.comp continuous_snd
  let H := fun z => D.move (g z) (D.coord (g z)) (a z)
  have ch : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply D.move_cont cg.continuousAt (D.coord_cont.comp cg).continuousAt ca.continuousAt
    apply Eventually.of_forall
    intro y
    by_cases e : g y = (Target G A.r A.q X).point
    · simp only [Function.comp_apply,e,poleCoord,D.move_pole,D.point]
      exact Or.inl ⟨Or.inl rfl,(OnePoint.coe_ne_infty _).symm,rfl⟩
    obtain ⟨P,v,x,hr⟩ := reads_exists hg _ e
    simp only [Function.comp_apply,D.coord_read hr]
    apply D.move_ok hr hr.1
    intro ha hv
    subst v
    have pos : 0 < β y.2 := by
      have hit : Hit (f.f y.2) := ⟨P,x,hr⟩
      have ne : f.f y.2 ≠ (Target G A.r A.q X).point := e
      generalize y.2 = w at hit ne ⊢
      induction w using OnePoint.rec with
      | infty => exact (ne f.based).elim
      | coe w =>
        obtain ⟨x,rfl⟩ := hitCenter h hit
        exact hc x
    have ht := y.1.property
    unfold a at ha
    have eq : y.1.val = 1 := le_antisymm ht.2 (by linarith [mul_nonneg ht.1 (hb y.2)])
    rw [eq,sub_self,zero_add,one_mul] at ha
    exact pos.ne' ha
  refine ⟨⟨H,ch⟩,?_,?_,?_⟩
  · intro t
    change D.move (f.f ∞) (D.coord (f.f ∞)) _ = _
    rw [f.based,poleCoord,D.move_pole]
  · intro y
    change H (0,y) = _
    simp [H,g,a,D.move_one]
  · intro y
    change H (1,y) = _
    simp [H,g,a]


private lemma finalRead (h : Extracts f A) (p : Normal A) :
    Reads (radial D W (0,shrink W.c p)) (A.data p.val.1).plane
      ((A.data p.val.1).iso ⟨p.val.2,p.property⟩).val (A.label p.val.1) := by
  let a := (Real.sqrt (denom W.c p))⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (denom_pos W.hc p)).ne'
  have hw : weight W.c (shrink W.c p) = a := by
    rw [weight,denom_cancel (denom_pos W.hc p),Real.sqrt_inv]
  let v : (A.data p.val.1).normal := ⟨p.val.2,p.property⟩
  have hn : num f (0,shrink W.c p) = a • ((A.data p.val.1).iso v).val := by
    rw [num0 h]
    exact congrArg Subtype.val ((A.data p.val.1).iso.map_smul a v)
  unfold radial
  dsimp only
  rw [input0,hn,hw]
  have hr := D.move_read (zeroRead h p.val.1)
    ((A.data p.val.1).plane.space.smul_mem a ((A.data p.val.1).iso v).property) ha
  rw [inv_smul_smul₀ ha] at hr
  exact hr

private lemma matchOne (h : Extracts f A) {p : Normal A} (hp : 0 < denom (-W.b) p) :
    radial D W (1,p) = D.move (f.f (loc p)) (D.coord (f.f (loc p))) (weight W.c p) := by
  have e : input f (1,p) = f.f (loc p) := by simp [input,scale]
  have he := coordNum D W h hp 1
  rw [e,show (1 : I).val = (1 : ℝ) from rfl,one_smul] at he
  unfold radial
  rw [e,he]


theorem inverse : StructuredZeroSpec.inverse := by
  intro G r q hg X instC instT n d f A hf h
  obtain ⟨hd,hr,hq,_⟩ := id h
  subst d r q
  obtain ⟨D⟩ := fiber_target hg X
  obtain ⟨W⟩ := window hf h
  obtain ⟨β,hβ,he,hb⟩ := W.cutoff
  have hc (x : A.M) : 0 < β ↑(A.emb x) := by
    rw [← center_loc,hβ _ (center_pos x)]
    exact Real.sqrt_pos.mpr (center_pos x)
  obtain ⟨H,hH,h0,h1⟩ := first D hg h β hb hc
  obtain ⟨K,ki,ko⟩ := radialFamily D W h
  have kp (t : I) : K (t,∞) = (Target G A.r A.q X).point :=
    ko _ _ (by rintro ⟨p,hp⟩; exact OnePoint.coe_ne_infty _ hp)
  have joint (y : S A.d) : H (1,y) = K (1,y) := by
    rw [h1]
    by_cases hy : y ∈ range (diskMap A W.b)
    · obtain ⟨p,rfl⟩ := hy
      unfold diskMap
      rw [ki _ _ (inside W.hb p),hβ _ (inside W.hb p),matchOne D W h (inside W.hb p)]
    rw [ko _ _ hy,he _ (mt (@W.sub y) hy)]
    apply D.move_zero
    by_cases ey : f.f y = (Target G A.r A.q X).point
    · rw [ey,poleCoord]
      exact (OnePoint.coe_ne_infty _).symm
    obtain ⟨P,v,a,hr⟩ := reads_exists hg _ ey
    rw [D.coord_read hr]
    apply OnePoint.coe_injective.ne
    intro ev
    subst v
    have hit : Hit (f.f y) := ⟨_,_,hr⟩
    induction y using OnePoint.rec with
    | infty => exact ey f.based
    | coe y =>
      obtain ⟨x,rfl⟩ := hitCenter h hit
      exact hy (center_loc x ▸ disk_mem (center_pos x))
  let g : Map G A.r A.q A.d X :=
    ⟨⟨fun y => K (0,y),K.continuous.comp (continuous_const.prodMk continuous_id)⟩,kp 0⟩
  let m : C(S A.d, Target G A.r A.q X) :=
    ⟨fun y => K (1,y),K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g,⟨rfl,rfl,rfl,W.c,W.hc,W.small,?_,?_⟩,?_⟩
  · intro p
    refine ⟨_,HEq.rfl,?_⟩
    change Reads (K (0,loc (shrink W.c p))) _ _ _
    rw [ki _ _ (W.nested (inside W.hc p))]
    exact finalRead D W h p
  · intro x hx
    change K (0,↑x) = _
    by_cases hy : (↑x : S A.d) ∈ range (diskMap A W.b)
    · obtain ⟨p,ep⟩ := hy
      rw [← ep,diskMap,ki _ _ (inside W.hb p)]
      apply radialPole D W h (inside W.hb p)
      apply Real.sqrt_eq_zero_of_nonpos
      apply le_of_not_gt
      intro hpos
      apply hx
      obtain ⟨u,hu⟩ := disk_mem hpos
      exact ⟨u,OnePoint.coe_injective (hu.trans ep)⟩
    exact ko _ _ hy
  · have hm : f.f.HomotopicRel m {∞} := by
      refine ⟨{ toFun := H
                continuous_toFun := H.continuous
                map_zero_left := h0
                map_one_left := joint
                prop' := ?_ }⟩
      intro t x hx
      obtain rfl : x = ∞ := hx
      exact (hH t).trans f.based.symm
    apply hm.trans
    apply ContinuousMap.HomotopicRel.symm
    refine ⟨{ toFun := K
              continuous_toFun := K.continuous
              map_zero_left := fun _ => rfl
              map_one_left := fun _ => rfl
              prop' := ?_ }⟩
    intro t x hx
    obtain rfl : x = ∞ := hx
    exact (kp t).trans g.based.symm

end IndexGeometry.TOP05.StructuredRecollapse

