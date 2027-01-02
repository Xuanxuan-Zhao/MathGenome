import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StructuredZeroCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredPerturbation

noncomputable section
open Set Filter Topology
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.StructuredPerturbation
open BordismSpec StructuredZeroSpec StructuredZeroCore
open FramedCollapseSpec (S SmoothNear)
open FramedCollapse (coord coord_cont clamp pull_head stop stop_left stop_right)
open Collars (joinTime joinTime_smooth)
open DeformationTrace (headVec tailVal headSmooth tailSmooth headJoin tailJoin)

variable {G : StructureGroup} {r q d m : ℕ} {X : TopCat.{0}}

lemma keeps_trans {a b c : Target G r q X} (h : Keeps a b) (k : Keeps b c) :
    Keeps a c := by
  rcases h with ⟨_,rfl⟩|⟨P,Q,u,v,x,ha,hb⟩
  · exact k
  rcases k with ⟨_,rfl⟩|⟨R,T,w,z,y,hb',hc⟩
  · exact .inr ⟨P,Q,u,v,x,ha,hb⟩
  obtain rfl := (reads_unique hb hb').2.2
  exact .inr ⟨P,T,u,z,x,ha,hc⟩

/-- Glue over the spatial pole uniformly in all parameters. -/
lemma glue {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {p : Y → S d} (cp : Continuous p) {f : Y → Z} (cf : Continuous f)
    {g : Y × V d → Z} (cg : Continuous g) {C : Set (V d)} (hc : IsCompact C)
    (eq : ∀ y (x : V d), p y = ↑x → x ∉ C → g (y,x) = f y) :
    Continuous (fun y => (p y).elim (f y) (fun x => g (y,x))) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases h : p y = ∞
  · apply cf.continuousAt.congr
    have cl := OnePoint.isClosed_image_coe.mpr ⟨hc.isClosed,hc⟩
    filter_upwards [cp.continuousAt.eventually (cl.isOpen_compl.mem_nhds
      (show p y ∉ OnePoint.some '' C by rw [h]; exact OnePoint.infty_notMem_image_coe))] with z hz
    cases he : p z with
    | none => rfl
    | some x => exact (eq z x he (fun hx => hz ⟨x,hx,he.symm⟩)).symm
  obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp h
  have cc := (coord_cont x).comp_of_eq (cp.continuousAt (x := y)) hx.symm
  apply (cg.continuousAt.comp (continuousAt_id.prodMk cc)).congr
  filter_upwards [cp.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds h)] with z hz
  obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp hz
  change g (z,coord (p z)) = (p z).elim (f z) (fun x => g (z,x))
  rw [← hw]
  rfl

def Good (F : V d → Target G r q X) (x : V d) :=
  Hit (F x) → RegularAt F x

def LocalProblem (G : StructureGroup) (r q : ℕ) (X : TopCat.{0}) : Prop :=
  ∀ (d : ℕ) (F : V d → Target G r q X), Continuous F →
    ∀ (C U : Set (V d)), IsCompact C → IsOpen U → C ⊆ U →
    (∀ x ∉ C, Good F x) →
    ∃ (D : C(I × V d, Target G r q X)) (L : Set (V d)), IsCompact L ∧ L ⊆ U ∧
      (∀ x, D (0,x) = F x) ∧ (∀ t x, x ∉ L → D (t,x) = F x) ∧
      (∀ t x, Keeps (F x) (D (t,x))) ∧ ∀ x, Good (fun y => D (1,y)) x

lemma approximation_of_local (localThm : ∀ G r q, Admissible G r q →
    ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X], LocalProblem G r q X) :
    StructuredPerturbationSpec.approximation := by
  intro G r q ha X _ _ d f
  obtain ⟨D,L,hL,_,start,fix,keep,reg⟩ := localThm G r q ha X d
    (fun x => f.f ↑x) (f.f.continuous.comp OnePoint.continuous_coe)
    (zeros f) univ (zero_compact ha f) isOpen_univ (subset_univ _)
    (fun _ hx h => (hx h).elim)
  let H : C(I × S d, Target G r q X) :=
    ⟨fun p => p.2.elim (f.f p.2) (fun x => D (p.1,x)),
      glue continuous_snd (f.f.continuous.comp continuous_snd)
        (g := fun p : (I × S d) × V d => D (p.1.1,p.2))
        (D.continuous.comp (continuous_fst.fst.prodMk continuous_snd)) hL
        (fun p x e hx => (fix p.1 x hx).trans (congrArg f.f e.symm))⟩
  let g : Map G r q d X :=
    ⟨⟨fun x => H (1,x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,f.based⟩
  refine ⟨g,fun x => reg x,H,⟨fun _ => f.based,?_,fun _ => rfl⟩,?_⟩
  · intro x
    cases x with
    | none => rfl
    | some x => exact start x
  · intro t x
    cases x with
    | none => exact keeps_refl ha _
    | some x => exact keep t x

section Cover
variable {U : Set (V d)}
local notation "Maps" => C(V d, Target G r q X)

/-- A deformation whose support stays in U and which preserves each label. -/
def Allowed (U : Set (V d)) (f g : Maps) : Prop :=
  ∃ (D : f.Homotopy g) (L : Set (V d)), IsCompact L ∧ L ⊆ U ∧
    (∀ t x, x ∉ L → D (t,x) = f x) ∧ ∀ t x, Keeps (f x) (D (t,x))

lemma Allowed.trans {f g h : Maps} (a : Allowed U f g) (b : Allowed U g h) :
    Allowed U f h := by
  obtain ⟨D,L,cL,sL,eL,kL⟩ := a
  obtain ⟨E,M,cM,sM,eM,kM⟩ := b
  have eq (x) (hx : x ∉ L) : g x = f x := by simpa using eL 1 x hx
  have kp (x) : Keeps (f x) (g x) := by simpa using kL 1 x
  refine ⟨D.trans E,L ∪ M,cL.union cM,union_subset sL sM,?_,?_⟩
  · intro t x hx
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact eL _ _ (fun h => hx (.inl h))
    · exact (eM _ _ (fun h => hx (.inr h))).trans (eq x fun h => hx (.inl h))
  · intro t x
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact kL _ _
    · exact keeps_trans (kp x) (kM _ _)

/-- Work uniformly for nearby inputs, so a later patch is still available
after the previous deformation. K records compact regions already regular. -/
def Patch (U : Set (V d)) (f : Maps) (s : Set (V d)) : Prop :=
  ∀ᶠ g : Maps in 𝓝 f, ∀ (K : Set (V d)), IsCompact K → (∀ x ∈ K, Good g x) →
    ∀ W ∈ 𝓝 g, ∃ h ∈ W, Allowed U g h ∧
      ∃ B : Set (V d), IsCompact B ∧ K ∪ s ⊆ B ∧ ∀ x ∈ B, Good h x

lemma patch_union {f : Maps} {s t : Set (V d)} (a : Patch U f s) (b : Patch U f t) :
    Patch U f (s ∪ t) := by
  unfold Patch at *
  filter_upwards [a,b.eventually_nhds] with g hg ht
  intro K cK hK W hW
  obtain ⟨h,⟨hw,hh⟩,gh,B,cB,sB,hB⟩ := hg K cK hK _ (inter_mem (eventually_eventually_nhds.mpr hW) ht)
  obtain ⟨k,kw,hk,C,cC,sC,hC⟩ := hh B cB hB W hw
  exact ⟨k,kw,gh.trans hk,C,cC,by rw [← union_assoc]; exact (union_subset_union sB (Subset.refl _)).trans sC,hC⟩

lemma patch_empty (ha : Admissible G r q) (f : Maps) : Patch U f ∅ := by
  refine Eventually.of_forall fun g K cK hK W hW =>
    ⟨g,mem_of_mem_nhds hW,?_,K,cK,by simp,hK⟩
  exact ⟨ContinuousMap.Homotopy.refl g,∅,isCompact_empty,empty_subset _,
    fun _ _ _ => rfl,fun _ x => keeps_refl ha (g x)⟩

lemma patch_mono {f : Maps} {s t : Set (V d)} (h : s ⊆ t) (a : Patch U f t) :
    Patch U f s := by
  filter_upwards [a] with g hg
  intro K cK hK W hW
  obtain ⟨k,kw,gk,B,cB,sB,hB⟩ := hg K cK hK W hW
  exact ⟨k,kw,gk,B,cB,(union_subset_union (Subset.refl _) h).trans sB,hB⟩

lemma local_of_patches (ha : Admissible G r q)
    (patches : ∀ (m : ℕ) (f : C(V m,Target G r q X)) (O : Set (V m)), IsOpen O →
      ∀ x ∈ O, ∃ s ∈ 𝓝 x, Patch O f s) : LocalProblem G r q X := by
  intro m F cF C U cC oU sub good
  let f : C(V m, Target G r q X) := ⟨F,cF⟩
  obtain ⟨A,cA,ca,au⟩ := exists_compact_between cC oU sub
  obtain ⟨L,cL,al,lu⟩ := exists_compact_between cA oU au
  have p : Patch (interior L) f A := by
    refine cA.induction_on (p := Patch (interior L) f) (patch_empty ha f)
      (fun _ _ h a => patch_mono h a) (fun _ _ a b => patch_union a b) ?_
    intro x hx
    obtain ⟨s,hs,h⟩ := patches m f _ isOpen_interior x (al hx)
    exact ⟨s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  have hK : ∀ x ∈ L \ interior A, Good f x := fun x hx => good x (fun h => hx.2 (ca h))
  obtain ⟨g,_,⟨D,M,cM,ml,fix,keep⟩,B,_,sb,hB⟩ :=
    p.self_of_nhds _ (cL.diff isOpen_interior) hK univ univ_mem
  refine ⟨D.toContinuousMap,M,cM,ml.trans (interior_subset.trans lu),
    fun x => D.apply_zero x,fix,keep,?_⟩
  intro x
  change Good (fun y => D (1,y)) x
  simp only [ContinuousMap.Homotopy.apply_one]
  by_cases hx : x ∈ L
  · apply hB x (sb _)
    by_cases h : x ∈ interior A
    · exact Or.inr (interior_subset h)
    · exact Or.inl ⟨hx,h⟩
  have eq : g =ᶠ[𝓝 x] f := by
    filter_upwards [cL.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simpa using fix 1 y (fun h => hy (interior_subset (ml h)))
  intro hit
  have h : Good f x := good x (fun h => hx (interior_subset (al (interior_subset (ca h)))))
  obtain ⟨u,b,a,s,hu,hs,hb,ha',he⟩ := h (eq.eq_of_nhds ▸ hit)
  refine ⟨u,b,a,s,hu,hs,hb,ha',?_⟩
  filter_upwards [eq,he] with y hy he'
  rw [hy]
  exact he'

lemma patch_off (ha : Admissible G r q) (f : Maps) {x : V d} (hx : ¬Hit (f x)) :
    ∃ s ∈ 𝓝 x, Patch U f s := by
  have cl : IsClosed {z : Target G r q X | Hit z} := by
    apply closed_hit
    cases G with
    | O => exact real_closed
    | SO => exact oriented_closed
    | U => exact complex_closed (ha.2.2 rfl).1 (ha.2.2 rfl).2
    | framed => exact (ha.1 rfl).elim
  obtain ⟨L,cL,hL,sub⟩ := exists_compact_between (isCompact_singleton (x := x))
    (cl.isOpen_compl.preimage f.continuous) (singleton_subset_iff.mpr hx)
  refine ⟨L,mem_interior_iff_mem_nhds.mp (hL (mem_singleton x)),?_⟩
  filter_upwards [ContinuousMap.eventually_mapsTo cL cl.isOpen_compl
    (show MapsTo f L _ from sub)] with g hg
  intro K cK hK W hW
  refine ⟨g,mem_of_mem_nhds hW,⟨ContinuousMap.Homotopy.refl g,∅,isCompact_empty,
    empty_subset _,fun _ _ _ => rfl,fun _ y => keeps_refl ha (g y)⟩,
    K ∪ L,cK.union cL,Subset.rfl,?_⟩
  rintro y (hy|hy)
  · exact hK y hy
  · exact fun h => (hg hy h).elim

lemma local_of_hit_patches (ha : Admissible G r q)
    (hp : ∀ (m : ℕ) (f : C(V m,Target G r q X)) (O : Set (V m)), IsOpen O →
      ∀ x ∈ O, Hit (f x) → ∃ s ∈ 𝓝 x, Patch O f s) : LocalProblem G r q X := by
  apply local_of_patches ha
  intro m f O o x hx
  by_cases h : Hit (f x)
  · exact hp m f O o x hx h
  · exact patch_off ha f h
end Cover

/-- The compact region K includes earlier patches, with no smoothness
requirement away from their zeros. The cutoff is one on the new patch. -/
lemma perturb_coordinates {u : V d → V r} {b : V d → V m}
    (cu : Continuous u) (cb : Continuous b) {K : Set (V d)} (cK : IsCompact K)
    (old : ∀ x ∈ K, u x = 0 → SmoothNear u x ∧ SmoothNear b x ∧
      Function.Surjective (fderiv ℝ u x))
    {w : V d → ℝ} (cw : ContDiff ℝ (WithTop.some ⊤) w)
    (hw : ∀ x, w x ∈ Icc (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∃ (v : V d → V r) (a : V d → V m), Continuous v ∧ Continuous a ∧
      (∀ x, ‖v x - u x‖ < ε ∧ ‖a x - b x‖ < ε) ∧
      (∀ x, w x = 0 → v x = u x ∧ a x = b x) ∧
      ∀ x, (x ∈ K ∨ ∀ᶠ y in 𝓝 x, w y = 1) → v x = 0 →
        SmoothNear v x ∧ SmoothNear a x ∧ Function.Surjective (fderiv ℝ v x) := by
  let S := {x | SmoothNear u x} ∩ {x | SmoothNear b x}
  have o : IsOpen S := (FramedCollapse.smoothNear_open u).inter (FramedCollapse.smoothNear_open b)
  have hn : (0 : V r) ∉ u '' (K \ S) := by
    rintro ⟨x,⟨hx,h⟩,e⟩
    exact h ⟨(old x hx e).1,(old x hx e).2.1⟩
  obtain ⟨δ,hδ,sub⟩ := Metric.isOpen_iff.mp
    (((cK.diff o).image cu).isClosed.isOpen_compl) _ hn
  obtain ⟨v,cv,close,fix,reg⟩ :=
    FramedCollapse.perturb cu cw hw (lt_min he hδ)
  obtain ⟨p,cp,ap,_⟩ := cb.exists_contDiff_approx ⊤ (ε := fun _ => ε)
    continuous_const (fun _ => he)
  let a := fun x => b x + w x • (p x - b x)
  refine ⟨v,a,cv,cb.add (cw.continuous.smul (cp.continuous.sub cb)),?_,?_,?_⟩
  · intro x
    refine ⟨(lt_min_iff.mp (close x)).1,?_⟩
    unfold a
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw x).2).trans_lt
      (by simpa [dist_eq_norm] using ap x)
  · exact fun x h => ⟨fix x h,by simp [a,h]⟩
  intro x hx hz
  have sm : x ∈ S ∨ ∀ᶠ y in 𝓝 x, w y = 1 := by
    rcases hx with hx|hx
    · left
      by_contra hn'
      have bd := (lt_min_iff.mp (close x)).2
      rw [hz,zero_sub,norm_neg] at bd
      exact sub (show u x ∈ Metric.ball 0 δ by simpa using bd) ⟨x,⟨hx,hn'⟩,rfl⟩
    · exact .inr hx
  obtain ⟨sv,sur⟩ := reg x hz (sm.imp_left fun h => h.1) (by
    intro h
    have k := hx.resolve_right (fun e => zero_ne_one (h.symm.trans e.self_of_nhds))
    exact (old x k ((fix x h).symm.trans hz)).2.2)
  refine ⟨sv,?_,sur⟩
  rcases sm with h|h
  · obtain ⟨U,oU,hx',sb⟩ := h.2
    exact ⟨U,oU,hx',sb.add (cw.contDiffOn.smul (cp.contDiffOn.sub sb))⟩
  obtain ⟨U,subU,oU,hU⟩ := mem_nhds_iff.mp h
  exact ⟨U,oU,hU,cp.contDiffOn.congr (fun y hy => by
    simp [a,show w y = 1 from subU hy])⟩

lemma good_head {f : Map G r q d X} (hf : Regular f)
    {F : V (d+1) → Target G r q X} {x : V (d+1)}
    (e : ∀ᶠ z in 𝓝 x, F z = f.f ↑(headVec z)) : Good F x := by
  intro h
  rw [e.self_of_nhds] at h
  obtain ⟨u,b,a,s,hu,hs,hb,ha,he⟩ := hf (headVec x) h
  have c := (headSmooth d).continuous.continuousAt (x := x)
  refine ⟨u ∘ headVec,fun i => b i ∘ headVec,a ∘ headVec,s,(pull_head hu).1,?_,
    fun i => (pull_head (hb i)).1,ha.comp c,?_⟩
  · intro y
    obtain ⟨v,hv⟩ := hs y
    exact ⟨joinTime (v,0),by rw [(pull_head hu).2,headJoin,hv]⟩
  · filter_upwards [e,c.eventually he] with z hz h'
    rw [hz]
    exact h'

def slab (H : C(I × S d, Target G r q X)) (x : V (d+1)) :=
  H (clamp (tailVal x), ↑(headVec x))

lemma slab_join (H : C(I × S d,Target G r q X)) (t : I) (x : V d) :
    slab H (joinTime (x,t.val)) = H (t,↑x) := by simp [slab,clamp]

def band (d : ℕ) := {x : V (d+1) | tailVal x ∈ Ioo (1/8 : ℝ) (1-1/8)}

lemma slab_problem (ha : Admissible G r q) (loc : LocalProblem G r q X)
    {f g : Map G r q d X} (hf : Regular f) (hg : Regular g)
    {H : C(I × S d,Target G r q X)} (hh : Hom f g H)
    (ends : ∀ t : I, ∀ x, (t.val < 1/4 → H (t,x) = f.f x) ∧
      (1-1/4 < t.val → H (t,x) = g.f x)) :
    ∃ (D : C(I × V (d+1), Target G r q X)) (L : Set (V (d+1))),
      IsCompact L ∧ L ⊆ band d ∧ (∀ x, D (0,x) = slab H x) ∧
      (∀ t x, x ∉ L → D (t,x) = slab H x) ∧
      (∀ t x, Keeps (slab H x) (D (t,x))) ∧ ∀ x, Good (fun y => D (1,y)) x := by
  let j := fun p : I × V d => joinTime (p.2,p.1.val)
  have cj : Continuous j := (joinTime_smooth d).continuous.comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  have ct := (tailSmooth d).continuous
  apply loc _ (slab H) (H.continuous.comp ((continuous_projIcc.comp ct).prodMk
    (OnePoint.continuous_coe.comp (headSmooth d).continuous)))
    (j '' slabZeros H ∩ tailVal ⁻¹' Icc (1/4 : ℝ) (1-1/4)) (band d)
    (((slab_compact ha hh).image cj).inter_right (isClosed_Icc.preimage ct))
    (isOpen_Ioo.preimage ct)
  · rintro x ⟨_,h⟩
    change tailVal x ∈ Icc _ _ at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  intro x hx
  by_cases hl : tailVal x < 1/4
  · apply good_head hf
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds hl)] with z hz
    exact (ends _ _).1 (max_lt (by norm_num) ((min_le_right _ _).trans_lt hz))
  by_cases hr : 1-1/4 < tailVal x
  · apply good_head hg
    filter_upwards [ct.continuousAt.eventually (lt_mem_nhds hr)] with z hz
    exact (ends _ _).2 ((lt_min (by norm_num) hz).trans_le (le_max_right _ _))
  intro hit
  exfalso
  apply hx
  refine ⟨⟨(clamp (tailVal x),headVec x),hit,?_⟩,le_of_not_gt hl,le_of_not_gt hr⟩
  have m : tailVal x ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  change joinTime (headVec x,(clamp (tailVal x)).val) = x
  rw [show (clamp (tailVal x)).val = tailVal x from congrArg Subtype.val
    (projIcc_of_mem zero_le_one m)]
  exact Fin.snoc_init_self _

lemma perturbSlab_of_local (localThm : ∀ G r q, Admissible G r q →
    ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X], LocalProblem G r q X) :
    StructuredPerturbationSpec.perturbSlab := by
  intro G r q ha X _ _ n d f g A B hf hg _ _ H hh
  obtain ⟨hom,defm,ends⟩ := reparam_hom hh
  let J := reparam H
  obtain ⟨D,L,hL,sub,start,fix,keep,reg⟩ :=
    slab_problem ha (localThm G r q ha X) hf hg hom ends
  let E := fun p : I × I × S d => p.2.2.elim (J p.2)
    (fun x => D (p.1,joinTime (x,p.2.1.val)))
  have ce : Continuous E := by
    apply glue (continuous_snd.snd) (J.continuous.comp continuous_snd)
      (g := fun p : (I × I × S d) × V d =>
        D (p.1.1,joinTime (p.2,p.1.2.1.val))) _
      (hL.image (headSmooth d).continuous)
    · intro p x e hx
      have out : joinTime (x,p.2.1.val) ∉ L :=
        fun h => hx ⟨_,h,headJoin _ _⟩
      rw [fix _ _ out,slab_join,e.symm]
      rfl
    · exact D.continuous.comp (continuous_fst.fst.prodMk
        ((joinTime_smooth d).continuous.comp (continuous_snd.prodMk
          (continuous_subtype_val.comp continuous_fst.snd.fst))))
  let K : C(I × S d,Target G r q X) :=
    ⟨fun p => E (1,p),ce.comp (continuous_const.prodMk continuous_id)⟩
  have ef (s t : I) (x : S d) (h : t.val < 1/8 ∨ 1-1/8 < t.val) :
      E (s,t,x) = J (t,x) := by
    cases x with
    | none => rfl
    | some x =>
      have out : joinTime (x,t.val) ∉ L := by
        intro hx
        have hy := sub hx
        change tailVal (joinTime (x,t.val)) ∈ Ioo _ _ at hy
        rw [tailJoin] at hy
        rcases h with h|h <;> linarith [hy.1,hy.2]
      exact (fix s _ out).trans (slab_join J t x)
  have left (s : I) (x : S d) := ef s 0 x (Or.inl (by norm_num))
  have right (s : I) (x : S d) := ef s 1 x (Or.inr (by norm_num))
  refine ⟨K,⟨hom.1,fun x => (left 1 x).trans (hom.2.1 x),
    fun x => (right 1 x).trans (hom.2.2 x)⟩,defm.trans ?_,⟨1/8,by norm_num,?_⟩,
    ⟨⟨stop,by unfold stop; fun_prop⟩,stop_left _ (by norm_num),
      stop_right _ (by norm_num),?_⟩,?_⟩
  · refine ⟨{ toFun := E
              continuous_toFun := ce
              map_zero_left := ?_
              map_one_left := fun _ => rfl
              prop' := ?_ }⟩
    · rintro ⟨t,z⟩
      cases z with
      | none => rfl
      | some x => exact (start _).trans (slab_join J t x)
    · rintro s ⟨t,z⟩ hz
      change t = 0 ∨ t = 1 ∨ z = ∞ at hz
      rcases hz with rfl|rfl|rfl
      · exact left s z
      · exact right s z
      · rfl
  · exact fun t x => ⟨fun h => (ef 1 t x (.inl h)).trans ((ends t x).1 (by linarith)),
      fun h => (ef 1 t x (.inr h)).trans ((ends t x).2 (by linarith))⟩
  · intro t z
    cases z with
    | none => exact keeps_refl ha _
    | some x =>
      have h := keep 1 (joinTime (x,t.val))
      rw [slab_join] at h
      exact h
  · rintro ⟨t,x⟩ hit
    exact ⟨fun y => D (1,y),reg (joinTime (x,t.val)) hit,Eventually.of_forall fun _ => rfl⟩


lemma small_shifts {E : Type} [NormedAddCommGroup E] {W : Set C(V d,E)}
    (hw : W ∈ 𝓝 (0 : C(V d,E))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : C(V d,E), (∀ x, ‖h x‖ < ε) → h ∈ W := by
  obtain ⟨S,fin,cond,sub⟩ := ContinuousMap.mem_nhds_iff.mp hw
  have h : ∀ᶠ y : E in 𝓝 0, ∀ p ∈ S, p.1.Nonempty → y ∈ p.2 := by
    apply (eventually_all_finite fin).mpr
    rintro ⟨K,U⟩ hp
    obtain ⟨_,o,m⟩ := cond K U hp
    by_cases hn : K.Nonempty
    · exact (o.eventually_mem (show (0 : E) ∈ U from m hn.choose_spec)).mono (fun _ hy _ => hy)
    · exact Eventually.of_forall fun _ h => (hn h).elim
  obtain ⟨ε,he,b⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε,he,fun f hf => sub ?_⟩
  intro K U hk x hx
  exact b (show f x ∈ Metric.ball 0 ε by simpa using hf x) (K,U) hk ⟨x,hx⟩

structure Coordinates (G : StructureGroup) (r q m : ℕ) (X : TopCat.{0}) where
  source : Set (Target G r q X)
  isOpen : IsOpen source
  get : Target G r q X → V r × V m
  put : Target G r q X → V r × V m → Target G r q X
  readCont : ∀ z ∈ source, ContinuousAt get z
  writeCont : ∀ z ∈ source, ∀ a, ContinuousAt (Function.uncurry put) (z,a)
  restore : ∀ z ∈ source, put z (get z) = z
  keeps : ∀ z ∈ source, ∀ a, Keeps z (put z a)
  old : ∀ {d : ℕ} (f : C(V d,Target G r q X)) (x : V d), f x ∈ source →
    Good f x → ∀ (u : V d → V r) (b : V d → V m),
      (∀ᶠ y in 𝓝 x, get (f y) = (u y,b y)) → u x = 0 →
      SmoothNear u x ∧ SmoothNear b x ∧ Function.Surjective (fderiv ℝ u x)
  new : ∀ {d : ℕ} (f h : C(V d,Target G r q X)) (x : V d), f x ∈ source →
    ∀ (u : V d → V r) (b : V d → V m),
      (∀ᶠ y in 𝓝 x, h y = put (f y) (u y,b y)) →
      (u x = 0 → SmoothNear u x ∧ SmoothNear b x ∧ Function.Surjective (fderiv ℝ u x)) →
      Good h x

lemma cutoff {A B : Set (V d)} (ca : IsCompact A) (ob : IsOpen B) (ab : A ⊆ B) :
    ∃ w : V d → ℝ, ContDiff ℝ (WithTop.some ⊤) w ∧ (∀ x, w x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∉ B, w x = 0) ∧ ∀ x ∈ A, ∀ᶠ y in 𝓝 x, w y = 1 := by
  obtain ⟨L,cL,al,lb⟩ := exists_compact_between ca ob ab
  obtain ⟨w,cw,hw,s,e⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ob cL.isClosed lb
  refine ⟨w,cw,fun x => hw (mem_range_self x),?_,?_⟩
  · intro x hx
    exact Function.notMem_support.mp (by rw [s]; exact hx)
  · intro x hx
    exact (isOpen_interior.eventually_mem (al hx)).mono fun y hy => (e y).mp (interior_subset hy)

namespace Coordinates
variable (D : Coordinates G r q m X) (g : C(V d,Target G r q X))
  (w : V d → ℝ)

def applyShift (p : C(V d,V r × V m) × V d) :=
  D.put (g p.2) (D.get (g p.2) + w p.2 • p.1 p.2)

/-- Outside the chart the write operation must leave its input fixed. -/
def shift (p : C(V d,V r × V m) × V d) : Target G r q X := by
  classical
  exact if g p.2 ∈ D.source then D.applyShift g w p else g p.2

lemma shift_zero (h : C(V d,V r × V m)) (x : V d) (e : w x = 0 ∨ h x = 0) :
    D.shift g w (h,x) = g x := by
  unfold shift applyShift
  split
  · rename_i hx
    have eq : w x • h x = 0 := by rcases e with e|e <;> simp [e]
    simpa [eq] using D.restore (g x) hx
  · rfl

lemma shift_cont {L : Set (V d)} (cl : IsClosed L) (sub : MapsTo g L D.source)
    (cw : Continuous w) (hw : ∀ x ∉ L, w x = 0) : Continuous (D.shift g w) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨h,x⟩
  let p := (h,x)
  have cg := (g.continuous.comp (continuous_snd (X := C(V d,V r × V m)))).continuousAt (x := p)
  by_cases hx : x ∈ L
  · have hg := sub hx
    have cr := (D.readCont _ hg).comp_of_eq cg rfl
    have cs := (cw.comp continuous_snd).continuousAt (x := p)
    have ce : ContinuousAt (fun p : C(V d,V r × V m) × V d => p.1 p.2) p :=
      continuous_eval.continuousAt
    have ca : ContinuousAt (D.applyShift g w) p :=
      (D.writeCont _ hg _).comp_of_eq (cg.prodMk (cr.add (cs.smul ce))) rfl
    apply ca.congr
    filter_upwards [cg.eventually (D.isOpen.mem_nhds hg)] with y hy
    exact (ite_eq_left (show g y.2 ∈ D.source from hy)).symm
  apply cg.congr
  filter_upwards [continuous_snd.continuousAt.eventually
    (cl.isOpen_compl.mem_nhds hx)] with y hy
  exact (D.shift_zero g w y.1 y.2 (.inl (hw _ hy))).symm

lemma read_cont {L : Set (V d)} (cl : IsClosed L) (sub : MapsTo g L D.source)
    (cw : Continuous w) (hw : ∀ x ∉ L, w x = 0) :
    Continuous (fun x => w x • D.get (g x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ L
  · exact cw.continuousAt.smul ((D.readCont _ (sub hx)).comp g.continuous.continuousAt)
  apply (continuousAt_const (y := (0 : V r × V m))).congr
  filter_upwards [cl.isOpen_compl.mem_nhds hx] with y hy
  simp [hw y hy]
end Coordinates

lemma good_congr {f g : V d → Target G r q X} {x : V d}
    (e : g =ᶠ[𝓝 x] f) (h : Good f x) : Good g x := by
  intro hit
  obtain ⟨u,b,a,s,hu,hs,hb,ha,he⟩ := h (e.eq_of_nhds ▸ hit)
  refine ⟨u,b,a,s,hu,hs,hb,ha,?_⟩
  filter_upwards [e,he] with y hy he'
  rw [hy]
  exact he'

lemma patch_of_coordinates (ha : Admissible G r q)
    (D : Coordinates G r q m X) (f : C(V d,Target G r q X))
    {O : Set (V d)} (o : IsOpen O) {x : V d} (hx : x ∈ O) (hz : f x ∈ D.source) :
    ∃ s ∈ 𝓝 x, Patch O f s := by
  obtain ⟨L,cL,xL,sub⟩ := exists_compact_between (isCompact_singleton (x := x))
    (o.inter (D.isOpen.preimage f.continuous)) (singleton_subset_iff.mpr ⟨hx,hz⟩)
  obtain ⟨J,cJ,xJ,jl⟩ := exists_compact_between isCompact_singleton isOpen_interior xL
  obtain ⟨A,cA,xA,aj⟩ := exists_compact_between isCompact_singleton isOpen_interior xJ
  obtain ⟨w,cw,_,zw,ow⟩ := cutoff cJ isOpen_interior jl
  obtain ⟨ramp,cr,hr,zr,orr⟩ := cutoff cA isOpen_interior aj
  have zw' : ∀ y ∉ L, w y = 0 := fun y h => zw y (fun hy => h (interior_subset hy))
  refine ⟨A,mem_interior_iff_mem_nhds.mp (xA (mem_singleton x)),?_⟩
  filter_upwards [ContinuousMap.eventually_mapsTo cL D.isOpen
    (show MapsTo f L D.source from fun _ h => (sub h).2)] with g hg
  intro K cK good W hW
  let T := C(V d,V r × V m)
  have cs := D.shift_cont g w cL.isClosed hg cw.continuous zw'
  let P : C(T,C(V d,Target G r q X)) := ContinuousMap.curry ⟨_,cs⟩
  have P0 : P 0 = g := ContinuousMap.ext fun y => D.shift_zero g w 0 y (.inr rfl)
  obtain ⟨ε,he,small⟩ := small_shifts (P.continuous.continuousAt.preimage_mem_nhds
    (show W ∈ 𝓝 (P 0) by rw [P0]; exact hW))
  let u := fun y => (w y • D.get (g y)).1
  let b := fun y => (w y • D.get (g y)).2
  have read (y) (hy : y ∈ J) : ∀ᶠ z in 𝓝 y, D.get (g z) = (u z,b z) := by
    filter_upwards [ow y hy] with z hz
    simp [u,b,hz]
  have gj (y) (hy : y ∈ J) := hg (interior_subset (jl hy))
  have cu := D.read_cont g w cL.isClosed hg cw.continuous zw'
  obtain ⟨v,a,cv,ca,close,fix,reg⟩ := perturb_coordinates cu.fst cu.snd (cK.inter cJ)
    (fun y hy => D.old g y (gj y hy.2) (good y hy.1) u b (read y hy.2)) cr hr he
  let h : T := ⟨fun y => (v y - u y,a y - b y),
    (cv.sub cu.fst).prodMk (ca.sub cu.snd)⟩
  have hw : P h ∈ W := small h (fun y => max_lt (close y).1 (close y).2)
  have hout (y) (hy : y ∉ J) : h y = 0 := by
    obtain ⟨hv,ha'⟩ := fix y (zr y (fun e => hy (interior_subset e)))
    exact Prod.ext (sub_eq_zero.mpr hv) (sub_eq_zero.mpr ha')
  let path := fun p : I × V d => D.shift g w (p.1.val • h,p.2)
  have cp : Continuous path := cs.comp
    (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk continuous_snd)
  refine ⟨P h,hw,?_,K ∪ A,cK.union cA,Subset.rfl,?_⟩
  · let H : g.Homotopy (P h) :=
      { toFun := path
        continuous_toFun := cp
        map_zero_left := fun y => by
          unfold path
          simp only [show (0 : I).val = 0 from rfl,zero_smul]
          exact D.shift_zero g w 0 y (.inr rfl)
        map_one_left := fun y => by
          unfold path
          simp only [show (1 : I).val = 1 from rfl,one_smul]
          rfl }
    refine ⟨H,L,cL,fun _ h => (sub h).1,
      fun t y hy => D.shift_zero g w _ y (.inl (zw' _ hy)),?_⟩
    intro t y
    change Keeps (g y) (D.shift g w (t.val • h,y))
    unfold Coordinates.shift
    split
    · exact D.keeps _ (by assumption) _
    · exact keeps_refl ha _
  intro y hy
  by_cases hj : y ∈ J
  · apply D.new g (P h) y (gj y hj) v a
    · filter_upwards [ow y hj,read y hj,g.continuous.continuousAt.eventually
        (D.isOpen.mem_nhds (gj y hj))] with z ez rz gz
      change D.shift g w (h,z) = _
      unfold Coordinates.shift
      rw [ite_eq_left (show g z ∈ D.source from gz)]
      unfold Coordinates.applyShift
      change D.put (g z) (D.get (g z) + w z • (v z - u z,a z - b z)) = _
      rw [rz,ez,one_smul]
      congr 1
      exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
    · apply reg
      exact hy.imp (fun k => ⟨k,hj⟩) (orr y)
  · apply good_congr _ (good y (hy.resolve_right (fun e => hj (interior_subset (aj e)))))
    filter_upwards [cJ.isClosed.isOpen_compl.mem_nhds hj] with z hz
    exact D.shift_zero g w h z (.inr (hout z hz))

/-- The only charts needed are at points of the zero section. -/
lemma local_of_coordinates (ha : Admissible G r q)
    (charts : ∀ z : Target G r q X, Hit z →
      ∃ (m : ℕ) (D : Coordinates G r q m X), z ∈ D.source) : LocalProblem G r q X := by
  apply local_of_hit_patches ha
  intro d f O o x hx hit
  obtain ⟨m,D,hz⟩ := charts _ hit
  exact patch_of_coordinates ha D f o hx hz

/-- Synthesis from columns, without an orthonormality requirement. -/
def synth (b : Fin r → V q) : V r →L[ℝ] V q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ∑ i, u i • b i
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }

lemma synth_eq {P : Grass G r q} (e : Module.Basis (Fin r) ℝ P.space)
    {b : Fin r → V q} (h : ∀ i, (e i).val = b i) (v : V r) :
    synth b v = (e.equivFun.symm v).val := by
  change ∑ i, v i • b i = _
  simp only [Module.Basis.equivFun_symm_apply,Submodule.coe_sum,Submodule.coe_smul,h]

/-- Read the fiber by a fixed projection and the plane by its unique
right inverse with image in that plane. At a regular hit these coordinates
are smooth and the projected fiber derivative is onto. -/
lemma projected_regular {f : V d → Target G r q X} {x : V d} (good : Good f x)
    (L : V q →L[ℝ] V r) (enc : (V r →L[ℝ] V q) →L[ℝ] V m)
    (u : V d → V r) (a : V d → V m)
    (read : ∀ᶠ y in 𝓝 x, (Hit (f y) ↔ u y = 0) ∧
      ∀ P v z, Reads (f y) P v z →
        u y = L v ∧ Function.Bijective (fun w : P.space => L w.val) ∧
        ∀ T : V r →L[ℝ] V q, (∀ w, T w ∈ P.space) → L.comp T = 1 → a y = enc T)
    (zero : u x = 0) :
    SmoothNear u x ∧ SmoothNear a x ∧ Function.Surjective (fderiv ℝ u x) := by
  obtain ⟨v,b,lab,s,sv,sur,sb,_,germ⟩ := good (read.self_of_nhds.1.mpr zero)
  let B := fun y => synth (fun i => b i y)
  let M := fun y => L.comp (B y)
  have both : ∀ᶠ y in 𝓝 x, u y = M y (v y) ∧ IsUnit (M y) ∧
      a y = enc ((B y).comp (Ring.inverse (M y))) := by
    filter_upwards [germ,read] with y gy ry
    obtain ⟨P,e,be,_,hr⟩ := gy.2
    obtain ⟨eq,bij,coords⟩ := ry.2 _ _ _ hr
    have em : M y = (fun w : P.space => L w.val) ∘ e.equivFun.symm := by
      funext w
      exact congrArg L (synth_eq (P := P) e be w)
    have unit : IsUnit (M y) := ContinuousLinearMap.isUnit_iff_bijective.mpr
      (by rw [em]; exact bij.comp e.equivFun.symm.bijective)
    refine ⟨eq,unit,coords _ (fun w => ?_) (Ring.mul_inverse_cancel _ unit)⟩
    rw [ContinuousLinearMap.comp_apply]
    change synth (fun i => b i y) _ ∈ P.space
    rw [synth_eq (P := P) e be]
    exact Subtype.property _
  obtain ⟨U,hU,oU,xU⟩ := mem_nhds_iff.mp both
  obtain ⟨W,oW,xW,cW⟩ := sv
  unfold SmoothNear at sb
  choose A oA xA cA using sb
  let Z := U ∩ W ∩ ⋂ i, A i
  have oZ : IsOpen Z := (oU.inter oW).inter (isOpen_iInter_of_finite oA)
  have xZ : x ∈ Z := ⟨⟨xU,xW⟩,mem_iInter.mpr xA⟩
  have cB : ContDiffOn ℝ (WithTop.some ⊤) B Z := by
    apply contDiffOn_clm_apply.mpr
    intro w
    change ContDiffOn ℝ (WithTop.some ⊤) (fun y => ∑ i, w i • b i y) Z
    apply ContDiffOn.sum (f := fun i y => w i • b i y)
    intro i _
    exact
      (contDiffOn_const (c := w i)).smul ((cA i).mono (inter_subset_right.trans (iInter_subset A i)))
  have cM : ContDiffOn ℝ (WithTop.some ⊤) M Z := contDiffOn_const.clm_comp cB
  have ci : ContDiffOn ℝ (WithTop.some ⊤) (fun y => Ring.inverse (M y)) Z := by
    intro y hy
    have h : IsUnit (M y) := (hU hy.1.1).2.1
    have cc : ContDiffAt ℝ (WithTop.some ⊤) Ring.inverse (M y) :=
      contDiffAt_ringInverse ℝ h.unit
    exact cc.comp_contDiffWithinAt y (cM y hy)
  have cv := cW.mono (show Z ⊆ W from fun _ h => h.1.2)
  refine ⟨⟨Z,oZ,xZ,(cM.clm_apply cv).congr fun y hy => (hU hy.1.1).1⟩,
    ⟨Z,oZ,xZ,(enc.contDiff.comp_contDiffOn (cB.clm_comp ci)).congr
      fun y hy => (hU hy.1.1).2.2⟩,?_⟩
  have e : u =ᶠ[𝓝 x] fun y => M y (v y) := both.mono fun _ h => h.1
  have dm := ((cM.contDiffAt (oZ.mem_nhds xZ)).differentiableAt (by simp)).hasFDerivAt
  have dv := ((cv.contDiffAt (oZ.mem_nhds xZ)).differentiableAt (by simp)).hasFDerivAt
  have vz := germ.self_of_nhds.1.mp (read.self_of_nhds.1.mpr zero)
  have sm := (ContinuousLinearMap.isUnit_iff_bijective.mp both.self_of_nhds.2.1).2
  intro z
  obtain ⟨t,ht⟩ := sm z
  obtain ⟨w,hw⟩ := sur t
  exact ⟨w,by rw [e.fderiv_eq,(dm.clm_apply dv).fderiv]; simp [vz,hw,ht]⟩

lemma written_regular {h : V d → Target G r q X} {x : V d}
    (u : V d → V r) (b : V d → V m) (lab : V d → X)
    (cl : ContinuousAt lab x) (s : ℝ) (B : Fin r → V m → V q)
    (cb : ∀ i, ContDiff ℝ (WithTop.some ⊤) (B i))
    (write : ∀ᶠ y in 𝓝 x, ∃ (P : Grass G r q) (e : Module.Basis (Fin r) ℝ P.space),
      (∀ i, (e i).val = B i (b y)) ∧ P.sign e = s ∧
      Reads (h y) P (∑ i, u y i • B i (b y)) (lab y))
    (reg : u x = 0 → SmoothNear u x ∧ SmoothNear b x ∧ Function.Surjective (fderiv ℝ u x)) :
    Good h x := by
  have germ : ∀ᶠ y in 𝓝 x, Hit (h y) ↔ u y = 0 := by
    filter_upwards [write] with y hy
    obtain ⟨P,e,be,_,hr⟩ := hy
    constructor
    · rintro ⟨Q,a,ha⟩
      have eq := (reads_unique hr ha).2.1
      have val : (e.equivFun.symm (u y)).val = 0 :=
        (synth_eq (P := P) e be (u y)).symm.trans eq
      exact e.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext val)
    · intro hu
      exact ⟨P,lab y,by simpa [hu] using hr⟩
  intro hit
  obtain ⟨su,⟨U,oU,xU,cU⟩,sur⟩ := reg (germ.self_of_nhds.mp hit)
  exact ⟨u,fun i => B i ∘ b,lab,s,su,sur,
    fun i => ⟨U,oU,xU,(cb i).comp_contDiffOn cU⟩,cl,germ.and write⟩

/-- A graph chart parametrized by redundant Euclidean coordinates.
The synthesis of a normalized frame is a right inverse of L. -/
structure GraphChart (G : StructureGroup) (r q m : ℕ) (X : TopCat.{0}) where
  source : Set (Target G r q X)
  isOpen : IsOpen source
  L : V q →L[ℝ] V r
  enc : (V r →L[ℝ] V q) →L[ℝ] V m
  B : Fin r → V m → V q
  smooth : ∀ i, ContDiff ℝ (WithTop.some ⊤) (B i)
  sign : ℝ
  lab : Target G r q X → X
  get : Target G r q X → V r × V m
  put : Target G r q X → V r × V m → Target G r q X
  labCont : ∀ z ∈ source, ContinuousAt lab z
  readCont : ∀ z ∈ source, ContinuousAt get z
  writeCont : ∀ z ∈ source, ∀ a, ContinuousAt (Function.uncurry put) (z,a)
  restore : ∀ z ∈ source, put z (get z) = z
  read : ∀ z ∈ source, ∀ P v a, Reads z P v a →
    (get z).1 = L v ∧ Function.Bijective (fun w : P.space => L w.val) ∧
    ∀ T : V r →L[ℝ] V q, (∀ w, T w ∈ P.space) → L.comp T = 1 → (get z).2 = enc T
  write : ∀ z ∈ source, ∀ p, ∃ (P : Grass G r q) (e : Module.Basis (Fin r) ℝ P.space),
    (∀ i, (e i).val = B i p.2) ∧ P.sign e = sign ∧
    Reads (put z p) P (∑ i, p.1 i • B i p.2) (lab z)

lemma GraphChart.finite (D : GraphChart G r q m X) {z} (hz : z ∈ D.source) :
    ∃ P v, Reads z P v (D.lab z) := by
  obtain ⟨P,e,_,_,h⟩ := D.write z hz (D.get z)
  rw [D.restore z hz] at h
  exact ⟨P,_,h⟩

def GraphChart.coordinates (D : GraphChart G r q m X) : Coordinates G r q m X where
  source := D.source
  isOpen := D.isOpen
  get := D.get
  put := D.put
  readCont := D.readCont
  writeCont := D.writeCont
  restore := D.restore
  keeps := by
    intro z hz p
    obtain ⟨P,v,h⟩ := D.finite hz
    obtain ⟨Q,_,_,_,k⟩ := D.write z hz p
    exact .inr ⟨P,Q,v,_,D.lab z,h,k⟩
  old := by
    intro d f x hx h u b he
    apply projected_regular h D.L D.enc u b
    filter_upwards [he,f.continuous.continuousAt.eventually (D.isOpen.mem_nhds hx)] with y hy sy
    have read := D.read (f y) sy
    rw [hy] at read
    refine ⟨⟨?_,?_⟩,read⟩
    · rintro ⟨P,a,hr⟩
      exact (read P 0 a hr).1.trans (map_zero _)
    · intro z
      obtain ⟨P,v,hv⟩ := D.finite sy
      obtain ⟨eq,bij,_⟩ := read _ _ _ hv
      have ev : (⟨v,hv.1⟩ : P.space) = 0 :=
        bij.1 ((eq.symm.trans z).trans (map_zero D.L).symm)
      exact ⟨P,D.lab (f y),by rwa [← show v = 0 from congrArg Subtype.val ev]⟩
  new := by
    intro d f h x hx u b e
    apply written_regular u b (D.lab ∘ f) ((D.labCont _ hx).comp f.continuous.continuousAt)
      D.sign D.B D.smooth
    filter_upwards [e,f.continuous.continuousAt.eventually (D.isOpen.mem_nhds hx)] with y hy sy
    rw [hy]
    exact D.write _ sy (u y,b y)

lemma local_of_graphs (ha : Admissible G r q)
    (charts : ∀ z : Target G r q X, Hit z →
      ∃ (m : ℕ) (D : GraphChart G r q m X), z ∈ D.source) : LocalProblem G r q X := by
  apply local_of_coordinates ha
  intro z hz
  obtain ⟨m,D,h⟩ := charts z hz
  exact ⟨m,D.coordinates,h⟩
end IndexGeometry.TOP05.StructuredPerturbation

namespace IndexGeometry.TOP05.StructuredPerturbation
open BordismSpec
variable {G : StructureGroup} {r q d m : ℕ}

/-- Euclidean parameters for an affine family of right inverses.
The subspace may enforce complex linearity. -/
abbrev Operator (r q : ℕ) := V r →L[ℝ] V q

structure Slices (r q m : ℕ) where
  L : Operator q r
  enc : Operator r q →L[ℝ] V m
  N : V m → Operator r q
  smooth : ContDiff ℝ (WithTop.some ⊤) N
  right : ∀ y, L.comp (N y) = 1

lemma slices_exist (L : Operator q r) (A : Operator r q) (ha : L.comp A = 1)
    (S : Submodule ℝ (Operator r q)) (hs : A ∈ S) :
    ∃ (m : ℕ) (C : Slices r q m), C.L = L ∧ (∀ y, C.N y ∈ S) ∧
      ∀ T ∈ S, L.comp T = 1 → C.N (C.enc T) = T := by
  let B := Module.finBasis ℝ (Operator r q)
  let e := B.equivFun.toContinuousLinearEquiv
  let D := S ⊓ LinearMap.ker (ContinuousLinearMap.compL ℝ (V r) (V q) (V r) L).toLinearMap
  obtain ⟨E,hE⟩ := Submodule.exists_isCompl D
  let P := (D.projection E hE).toContinuousLinearMap
  let n := fun y => A + P (e.symm y - A)
  have mem (v) : P v ∈ D := by
    change D.projection E hE v ∈ D
    exact Submodule.projection_apply_mem hE v
  have rt (y) : L.comp (n y) = 1 := by
    have z : L.comp (P (e.symm y - A)) = 0 := (mem _).2
    rw [show L.comp (n y) = L.comp A + L.comp (P (e.symm y - A)) by
      ext v i; simp [n],ha,z,add_zero]
  refine ⟨_,⟨L,e.toContinuousLinearMap,n,contDiff_const.add
    (P.contDiff.comp (e.symm.contDiff.sub contDiff_const)),rt⟩,rfl,
    fun y => S.add_mem hs (mem _).1,?_⟩
  intro T ht hT
  change A + P (e.symm (e T) - A) = T
  rw [e.symm_apply_apply]
  have h : T - A ∈ D := by
    refine ⟨S.sub_mem ht hs,?_⟩
    change L.comp (T - A) = 0
    rw [show L.comp (T - A) = L.comp T - L.comp A by ext v i; simp,hT,ha,sub_self]
  rw [show P (T - A) = T - A from Submodule.projection_apply_left hE ⟨_,h⟩,add_sub_cancel]

/-- A closed surjection detects continuity at a point by testing every lift. -/
lemma continuousAt_down {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {p : A → B} (closed : IsClosedMap p) (surj : Function.Surjective p)
    {f : B → C} {x : B} (h : ∀ a, p a = x → ContinuousAt (f ∘ p) a) :
    ContinuousAt f x := by
  intro U hU
  let K := interior ((f ∘ p) ⁻¹' U)
  have hn : x ∉ p '' Kᶜ := by
    rintro ⟨a,ha,eq⟩
    exact ha (mem_interior_iff_mem_nhds.mpr ((h a eq).preimage_mem_nhds (by simpa only [Function.comp_apply,eq] using hU)))
  apply mem_of_superset ((closed _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds hn)
  intro b hb
  obtain ⟨a,rfl⟩ := surj b
  exact @interior_subset _ _ ((f ∘ p) ⁻¹' U) a (show a ∈ K from Classical.byContradiction (fun ha => hb ⟨a,ha,rfl⟩))

def normalFrame (L : Operator q r) (A : Operator r q) :=
  A.comp (Ring.inverse (L.comp A))

lemma normalFrame_left {L : Operator q r} {A : Operator r q} (h : IsUnit (L.comp A)) :
    L.comp (normalFrame L A) = 1 := Ring.mul_inverse_cancel _ h

lemma normalFrame_right {L : Operator q r} {A : Operator r q} (h : IsUnit (L.comp A)) :
    (normalFrame L A).comp (L.comp A) = A := by
  have he := Ring.inverse_mul_cancel _ h
  exact (congrArg (fun B : Operator r r => A.comp B) he).trans (by rfl)

lemma inv_cont {F : Type} [TopologicalSpace F] {B : F → Operator r r}
    {x : F} (c : ContinuousAt B x) (h : IsUnit (B x)) :
    ContinuousAt (fun a => Ring.inverse (B a)) x := by
  have ci : ContDiffAt ℝ (WithTop.some ⊤) Ring.inverse (B x) :=
    contDiffAt_ringInverse ℝ h.unit
  exact ci.continuousAt.comp c

/-- Parameters of orthonormal frames, with a closed evaluation map.
The positive locus records orientation when needed. -/
structure FrameAtlas (r q m : ℕ) (F T : Type) [TopologicalSpace F] [TopologicalSpace T]
    extends Slices r q m where
  A : F → Operator r q
  cont : Continuous A
  inj : ∀ a, Function.Injective (A a)
  ev : F × V r → T
  cev : Continuous ev
  closed : IsClosedMap ev
  surj : Function.Surjective ev
  pos : Set F
  op : IsOpen pos
  unit : ∀ a ∈ pos, IsUnit (L.comp (A a))
  limit : ∀ a ∈ closure pos, IsUnit (L.comp (A a)) → a ∈ pos
  sat : ∀ a b v w, ev (a,v) = ev (b,w) → a ∈ pos →
    b ∈ pos ∧ normalFrame L (A a) = normalFrame L (A b) ∧ A a v = A b w
  unique : ∀ a b v w, a ∈ pos → b ∈ pos →
    normalFrame L (A a) = normalFrame L (A b) → A a v = A b w → ev (a,v) = ev (b,w)
  recover : ∀ a ∈ pos, N (enc (normalFrame L (A a))) = normalFrame L (A a)
  cover : ∀ y, ∃ a ∈ pos, normalFrame L (A a) = N y

namespace FrameAtlas
variable {F T : Type} [TopologicalSpace F] [TopologicalSpace T]
  (D : FrameAtlas r q m F T)

def domain : Set T := D.ev '' (Prod.fst ⁻¹' D.pos)
lemma domain_ev (p : F × V r) : D.ev p ∈ D.domain ↔ p.1 ∈ D.pos := by
  constructor
  · rintro ⟨⟨b,w⟩,hb,e⟩
    exact (D.sat _ _ _ _ e hb).1
  · exact fun h => ⟨p,h,rfl⟩
lemma open_domain : IsOpen D.domain := by
  have eq : D.domainᶜ = D.ev '' (Prod.fst ⁻¹' D.posᶜ) := by
    ext z
    obtain ⟨p,rfl⟩ := D.surj z
    constructor
    · exact fun h => ⟨p,fun hp => h ((D.domain_ev _).mpr hp),rfl⟩
    · rintro ⟨a,ha,e⟩ h
      exact ha ((D.domain_ev _).mp (e.symm ▸ h))
  rw [← isClosed_compl_iff,eq]
  exact D.closed _ (D.op.isClosed_compl.preimage continuous_fst)

def raw (p : F × V r) : V r × V m :=
  (D.L (D.A p.1 p.2),D.enc (normalFrame D.L (D.A p.1)))

def get (t : T) := D.raw (Function.surjInv D.surj t)
lemma get_ev (p : F × V r) (h : p.1 ∈ D.pos) : D.get (D.ev p) = D.raw p := by
  let u := Function.surjInv D.surj (D.ev p)
  have eq : D.ev p = D.ev u := (Function.surjInv_eq D.surj _).symm
  obtain ⟨_,e,v⟩ := D.sat p.1 u.1 p.2 u.2 eq h
  exact Prod.ext (congrArg D.L v.symm) (congrArg D.enc e.symm)

lemma get_cont {t : T} (h : t ∈ D.domain) : ContinuousAt D.get t := by
  apply continuousAt_down D.closed D.surj
  rintro p rfl
  have hp := (D.domain_ev p).mp h
  have c := (D.cont.comp continuous_fst).continuousAt (x := p)
  have ci := inv_cont (continuousAt_const.clm_comp c) (D.unit _ hp)
  have cr : ContinuousAt D.raw p :=
    (D.L.continuous.continuousAt.comp (c.clm_apply continuous_snd.continuousAt)).prodMk
      (D.enc.continuous.continuousAt.comp (c.clm_comp ci))
  apply cr.congr
  filter_upwards [continuous_fst.continuousAt.eventually (D.op.mem_nhds hp)] with y hy
  exact (D.get_ev y hy).symm

def lifted (p : (V r × V m) × F) :=
  D.ev (p.2,Ring.inverse (D.L.comp (D.A p.2)) p.1.1)

def put (p : V r × V m) := D.lifted (p,(D.cover p.2).choose)

lemma put_eq (p : V r × V m) {a : F} (ha : a ∈ D.pos)
    (h : normalFrame D.L (D.A a) = D.N p.2) : D.put p = D.lifted (p,a) := by
  obtain ⟨hb,he⟩ := (D.cover p.2).choose_spec
  exact D.unique _ _ _ _ hb ha (he.trans h.symm)
    (congrArg (fun f : Operator r q => f p.1) (he.trans h.symm))

lemma restore {t : T} (h : t ∈ D.domain) : D.put (D.get t) = t := by
  obtain ⟨⟨a,v⟩,ha,rfl⟩ := h
  rw [D.get_ev _ ha,D.put_eq _ ha (D.recover a ha).symm]
  exact congrArg (fun w => D.ev (a,w))
    (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (D.unit _ ha)) v)

def incidence : Set ((V r × V m) × F) :=
  {p | p.2 ∈ D.pos ∧ normalFrame D.L (D.A p.2) = D.N p.1.2}

lemma incidence_closed : IsClosed D.incidence := by
  have eq : D.incidence = Prod.snd ⁻¹' closure D.pos ∩
      {p | (D.N p.1.2).comp (D.L.comp (D.A p.2)) = D.A p.2} := by
    ext p
    constructor
    · rintro ⟨ha,h⟩
      refine ⟨subset_closure ha,?_⟩
      change (D.N p.1.2).comp _ = _
      rw [← h,normalFrame_right (D.unit _ ha)]
    rintro ⟨ha,h⟩
    change (D.N p.1.2).comp (D.L.comp (D.A p.2)) = D.A p.2 at h
    let B := D.L.comp (D.A p.2)
    have inj : Function.Injective B := by
      intro u v huv
      apply D.inj p.2
      rw [← h]
      exact congrArg (D.N p.1.2) huv
    have hu : IsUnit B := ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := B.toLinearMap) rfl).mp inj⟩
    refine ⟨D.limit _ ha hu,?_⟩
    exact (congrArg (fun A : Operator r q => A.comp (Ring.inverse B)) h.symm).trans
      (congrArg (fun M : Operator r r => (D.N p.1.2).comp M) (Ring.mul_inverse_cancel _ hu))
  rw [eq]
  exact (isClosed_closure.preimage continuous_snd).inter
    (isClosed_eq ((D.smooth.continuous.comp continuous_fst.snd).clm_comp
      (continuous_const.clm_comp (D.cont.comp continuous_snd))) (D.cont.comp continuous_snd))

lemma put_cont [CompactSpace F] : Continuous D.put := by
  let π : D.incidence → V r × V m := fun p => p.val.1
  have cl : IsClosedMap π := isClosedMap_fst_of_compactSpace.comp
    D.incidence_closed.isClosedEmbedding_subtypeVal.isClosedMap
  have sur : Function.Surjective π := fun p =>
    ⟨⟨(p,(D.cover p.2).choose),(D.cover p.2).choose_spec⟩,rfl⟩
  apply (cl.isQuotientMap (continuous_fst.comp continuous_subtype_val) sur).continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro p
  have ca := (D.cont.comp continuous_subtype_val.snd).continuousAt (x := p)
  have ci := inv_cont (continuousAt_const.clm_comp ca) (D.unit _ p.property.1)
  have c : ContinuousAt (D.lifted ∘ Subtype.val) p :=
    D.cev.continuousAt.comp (continuous_subtype_val.snd.continuousAt.prodMk
      (ci.clm_apply continuous_subtype_val.fst.fst.continuousAt))
  exact c.congr (Eventually.of_forall fun y => (D.put_eq _ y.property.1 y.property.2).symm)
end FrameAtlas

lemma det_comp (A B : Operator r r) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

lemma det_unit (B : Operator r r) : IsUnit B ↔ B.det ≠ 0 := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  change Function.Bijective B.toLinearMap ↔ _
  rw [← Module.End.isUnit_iff,LinearMap.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

def Positive (G : StructureGroup) (M : Operator r r) : Prop :=
  IsUnit M ∧ (G = .SO → 0 < M.det)

lemma positive_mul {M N : Operator r r} (h : Positive G M) (k : Positive G N) :
    Positive G (M.comp N) :=
  ⟨h.1.mul k.1,fun e => (det_comp M N).symm ▸ mul_pos (h.2 e) (k.2 e)⟩

lemma positive_inv {M : Operator r r} (h : Positive G M) :
    Positive G (Ring.inverse M) := by
  have e := Ring.mul_inverse_cancel M h.1
  have p : M.det * (Ring.inverse M).det = 1 := by
    rw [← det_comp,show M.comp (Ring.inverse M) = 1 from e]
    exact LinearMap.det_id
  exact ⟨(det_unit _).mpr fun h => by simp [h] at p, fun e =>
    pos_of_mul_pos_right (by rw [p]; exact zero_lt_one) (h.2 e).le⟩

lemma normal_change {A : Operator r q} {L : Operator q r} {M : Operator r r}
    (h : IsUnit (L.comp A)) (k : IsUnit M) :
    normalFrame L A = normalFrame L (A.comp M) := by
  have e : (normalFrame L A).comp (L.comp (A.comp M)) = A.comp M :=
    congrArg (fun T : Operator r q => T.comp M) (normalFrame_right h)
  have j : IsUnit (L.comp (A.comp M)) := h.mul k
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp j).2 x
  exact DFunLike.congr_fun (e.trans (normalFrame_right j).symm) w

lemma positive_open {F : Type} [TopologicalSpace F] (G : StructureGroup)
    {B : F → Operator r r} (hb : Continuous B) :
    IsOpen {a | Positive G (B a)} := by
  have c := ContinuousLinearMap.continuous_det.comp hb
  by_cases h : G = .SO
  · have eq : {a | Positive G (B a)} = {a | 0 < (B a).det} :=
      Set.ext fun _ => ⟨fun hp => hp.2 h,fun hp => ⟨(det_unit _).mpr (ne_of_gt hp),fun _ => hp⟩⟩
    rw [eq]
    exact isOpen_lt continuous_const c
  · simp only [Positive,h,false_implies,and_true,det_unit]
    exact isOpen_ne_fun c continuous_const

lemma positive_limit {F : Type} [TopologicalSpace F] (G : StructureGroup)
    {B : F → Operator r r} (hb : Continuous B) {a : F}
    (ha : a ∈ closure {b | Positive G (B b)}) (h : IsUnit (B a)) :
    Positive G (B a) := by
  refine ⟨h,fun e => lt_of_le_of_ne ?_ ((det_unit _).mp h).symm⟩
  exact closure_minimal (t := {b | 0 ≤ (B b).det})
    (fun b hb => (hb.2 e).le)
    (isClosed_le continuous_const (ContinuousLinearMap.continuous_det.comp hb)) ha

structure Presentation (G : StructureGroup) (r q : ℕ) (F T : Type)
    [TopologicalSpace F] [TopologicalSpace T] where
  A : F → Operator r q
  cont : Continuous A
  inj : ∀ a, Function.Injective (A a)
  ev : F × V r → T
  cev : Continuous ev
  closed : IsClosedMap ev
  surj : Function.Surjective ev
  change : ∀ a b v w, ev (a,v) = ev (b,w) →
    A a v = A b w ∧ ∃ M : Operator r r, Positive G M ∧ A b = (A a).comp M
  identify : ∀ a b v w, A a v = A b w → ∀ M : Operator r r, Positive G M →
    A b = (A a).comp M → ev (a,v) = ev (b,w)

namespace Presentation
variable {F T : Type} [TopologicalSpace F] [TopologicalSpace T]
  (D : Presentation G r q F T)

/-- All allowed normalized matrices must occur, and normalization
of an allowed frame stays in the prescribed linear subspace. -/
structure PatchData (a : F) where
  L : Operator q r
  S : Submodule ℝ (Operator r q)
  center : L.comp (D.A a) = 1
  inside : ∀ b, IsUnit (L.comp (D.A b)) → normalFrame L (D.A b) ∈ S
  enough : ∀ B ∈ S, L.comp B = 1 →
    ∃ b M, Positive G M ∧ D.A b = B.comp M

lemma atlas (a : F) (data : D.PatchData a) :
    ∃ (m : ℕ) (C : FrameAtlas r q m F T),
      C.ev = D.ev ∧ C.A = D.A ∧ a ∈ C.pos ∧
      ∀ b ∈ C.pos, Positive G (C.L.comp (C.A b)) := by
  let L := data.L
  have one : L.comp (D.A a) = 1 := data.center
  have ha : D.A a ∈ data.S := by
    have h := data.inside a (by rw [data.center]; exact isUnit_one)
    rw [normalFrame,data.center,Ring.inverse_one] at h
    exact h
  obtain ⟨m,C,ce,mem,recover⟩ := slices_exist L (D.A a) one data.S ha
  have cb : Continuous (fun b => L.comp (D.A b)) := continuous_const.clm_comp D.cont
  have hp : Positive G (L.comp (D.A a)) := by
    rw [one]
    exact ⟨isUnit_one,fun _ => by rw [show (1 : Operator r r).det = 1 from LinearMap.det_id]; norm_num⟩
  refine ⟨m,⟨C,D.A,D.cont,D.inj,D.ev,D.cev,D.closed,D.surj,
    {b | Positive G (L.comp (D.A b))},positive_open G cb,?_,?_,?_,?_,?_,?_⟩,
    rfl,rfl,hp,?_⟩
  · intro b hb
    rw [ce]
    exact hb.1
  · intro b hb hu
    rw [ce] at hu
    exact positive_limit G cb hb hu
  · intro b c v w eq hb
    obtain ⟨e,M,hM,hm⟩ := D.change b c v w eq
    change Positive G (L.comp (D.A b)) at hb
    rw [ce,hm]
    exact ⟨show Positive G (L.comp (D.A c)) by rw [hm]; exact positive_mul hb hM,
      normal_change hb.1 hM.1,hm ▸ e⟩
  · intro b c v w hb hc hn he
    change Positive G (L.comp (D.A b)) at hb
    change Positive G (L.comp (D.A c)) at hc
    rw [ce] at hn
    apply D.identify b c v w he _ (positive_mul (positive_inv hb) hc)
    exact (normalFrame_right hc.1).symm.trans
      (congrArg (fun N : Operator r q => N.comp (L.comp (D.A c))) hn.symm)
  · intro b hb
    rw [ce]
    exact recover _ (data.inside _ hb.1) (normalFrame_left hb.1)
  · intro y
    have h : L.comp (C.N y) = 1 := ce ▸ C.right y
    obtain ⟨b,M,hM,hm⟩ := data.enough _ (mem y) h
    have e : L.comp (D.A b) = M := by
      rw [hm,← ContinuousLinearMap.comp_assoc,h]
      rfl
    refine ⟨b,show Positive G (L.comp (D.A b)) by rw [e]; exact hM,?_⟩
    rw [ce,hm,← normal_change (by rw [h]; exact isUnit_one) hM.1]
    rw [normalFrame,h,Ring.inverse_one]
    rfl
  · intro b hb
    change Positive G (C.L.comp (D.A b))
    rw [ce]
    exact hb
end Presentation

lemma normalize_basis {P : Grass G r q} (e : Module.Basis (Fin r) ℝ P.space)
    {A : Operator r q} (ea : ∀ w, (e.equivFun.symm w).val = A w)
    (es : P.sign e = 1) {L : Operator q r} (h : Positive G (L.comp A)) :
    ∃ b : Module.Basis (Fin r) ℝ P.space,
      (∀ w, (b.equivFun.symm w).val = normalFrame L A w) ∧ P.sign b = 1 := by
  let M := Ring.inverse (L.comp A)
  have pos : Positive G M := positive_inv h
  let j := LinearEquiv.ofBijective M.toLinearMap (ContinuousLinearMap.isUnit_iff_bijective.mp pos.1)
  let b := (Pi.basisFun ℝ (Fin r)).map (j.trans e.equivFun.symm)
  have eb (i : Fin r) : b i = e.equivFun.symm (M (Pi.single i 1)) := by
    rw [show b i = _ from Module.Basis.map_apply _ _ _, Pi.basisFun_apply]
    rfl
  have mat : e.toMatrix b = LinearMap.toMatrix' M.toLinearMap := by
    ext i k
    rw [Module.Basis.toMatrix_apply,eb,LinearMap.toMatrix'_apply]
    exact congrFun (e.equivFun.apply_symm_apply _) i
  refine ⟨b,?_,?_⟩
  · intro w
    have eq : b.equivFun.symm = j.trans e.equivFun.symm := by
      apply LinearEquiv.toLinearMap_injective
      apply (Pi.basisFun ℝ (Fin r)).ext
      intro i
      change b.equivFun.symm _ = _
      simp [Module.Basis.equivFun_symm_apply,Pi.basisFun_apply,b]
    rw [eq]
    exact ea _
  · by_cases so : G = .SO
    · have hp : 0 < (e.toMatrix b).det := by
        rw [mat,LinearMap.det_toMatrix']
        exact pos.2 so
      rw [(P.oriented so e b).2,ite_eq_left hp,es,mul_one]
    · exact P.unsigned so b

section Frames
open ThomLevels JointTopology.Bundles JointTopology.Bundles.Grass
open JointTopology.Bundles.Frames
variable {K : Type} [RCLike K]
open Charts Models

def truncOp (a : ThomLevels.Frame K r q) : Std K r →L[K] Std K q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => a.eval x i.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }

lemma trunc_pad (a : ThomLevels.Frame K r q) (x : Std K r) :
    zeroPad (truncOp a x) = a.eval x := by
  ext i
  by_cases h : i < q
  · simp [zeroPad,h,truncOp]
  · rw [show a.eval x i = 0 from (Stages.padded a).1 _ i (le_of_not_gt h)]
    simp [zeroPad,h]

lemma trunc_inj (a : ThomLevels.Frame K r q) : Function.Injective (truncOp a) :=
  fun x y h => a.inj (by rw [← trunc_pad,← trunc_pad,h])

lemma trunc_cont : Continuous (truncOp (K := K) (r := r) (q := q)) := by
  apply continuous_clm_apply.mpr
  intro v
  have c : Continuous (fun a : ThomLevels.Frame K r q => a.eval v) :=
    (Models.standard K r q).cv.comp
      ((Models.standard K r q).ce.comp (continuous_id.prodMk continuous_const))
  exact continuous_pi fun i => (continuous_apply i.val).comp c

lemma trunc_span (a b : ThomLevels.Frame K r q)
    (h : LinearMap.range (truncOp a).toLinearMap = LinearMap.range (truncOp b).toLinearMap) :
    spanMap a = spanMap b := by
  apply (Plane.mk.injEq ..).mpr
  change LinearMap.range a.eval = LinearMap.range b.eval
  have e (c : ThomLevels.Frame K r q) :
      LinearMap.range c.eval = Submodule.map zeroPad (LinearMap.range (truncOp c).toLinearMap) := by
    rw [← LinearMap.range_comp,show zeroPad.comp (truncOp c).toLinearMap = c.eval
      from LinearMap.ext (trunc_pad c)]
  rw [e,e b,h]

abbrev eu (K : Type) [RCLike K] (n : ℕ) :=
  (EuclideanSpace.equiv (Fin n) K).symm

lemma frame_factor (B : Std K r →ₗ[K] Std K q) (hb : Function.Injective B) :
    ∃ (a : ThomLevels.Frame K r q) (M : Std K r ≃ₗ[K] Std K r),
      ∀ x, truncOp a x = B (M x) := by
  let f := (eu K q).toLinearMap.comp B
  have inj : Function.Injective f := (eu K q).injective.comp hb
  let E := LinearEquiv.ofInjective f inj
  have dim : Module.finrank K (LinearMap.range f) = r := by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]
  let b := (stdOrthonormalBasis K (LinearMap.range f)).reindex (finCongr dim)
  let M := (eu K r).toLinearEquiv.trans (b.repr.symm.toLinearEquiv.trans E.symm)
  have val (v) : eu K q (B (M v)) = (b.repr.symm (eu K r v)).val :=
    congrArg Subtype.val (E.apply_symm_apply _)
  have pair {n} (v w : Std K n) :
      pairing v w = inner K (eu K n v) (eu K n w) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change star (v i) * w i = inner K (v i) (w i)
    rw [RCLike.inner_apply,mul_comm]
    rfl
  have ortho (v w) : pairing (B (M v)) (B (M w)) = pairing v w := by
    rw [pair,pair v w,val,val]
    exact b.repr.symm.inner_map_map _ _
  exact ⟨frameOfLinear (B.comp M.toLinearMap) ortho,M,fun x => by
    ext i
    change zeroPad (B (M x)) i.val = _
    simp⟩

lemma rot_det (g : isometryGroup ℝ r) :
    (g.val.toLinearMap.toContinuousLinearMap).det = Charts.D g :=
  (LinearMap.det_toMatrix' g.val.toLinearMap).symm

lemma oriented_same {a b : ThomLevels.Frame ℝ r q} {M : Operator r r}
    (p : Positive .SO M) (h : truncOp b = (truncOp a).comp M) :
    orientedSpan a = orientedSpan b := by
  have sp : LinearMap.range (truncOp a).toLinearMap = LinearMap.range (truncOp b).toLinearMap := by
    rw [h]
    exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (show Function.Surjective M.toLinearMap from (ContinuousLinearMap.isUnit_iff_bijective.mp p.1).2))).symm
  obtain ⟨g,e⟩ := Charts.same_span a b (trunc_span a b sp)
  have eg : g.val.toLinearMap.toContinuousLinearMap = M := by
    apply ContinuousLinearMap.ext
    intro x
    apply trunc_inj a
    exact (congrArg (fun z => truncOp z x) e).trans (DFunLike.congr_fun h x)
  have pos := p.2 rfl
  rw [← eg,rot_det] at pos
  have one : Charts.D g = 1 := by nlinarith [Charts.D_sq g]
  refine Quotient.sound ⟨⟨g,?_⟩,e⟩
  change LinearEquiv.det g.val = 1
  apply Units.ext
  rw [LinearEquiv.coe_det]
  exact (rot_det g).trans one

lemma real_factor (B : Operator r q) (hb : Function.Injective B) :
    ∃ (a : ThomLevels.Frame ℝ r q) (M : Operator r r),
      Positive G M ∧ truncOp a = B.comp M := by
  obtain ⟨a,j,hj⟩ := frame_factor B.toLinearMap hb
  let M := j.toLinearMap.toContinuousLinearMap
  have e : truncOp a = B.comp M := ContinuousLinearMap.ext hj
  have unit : IsUnit M := ContinuousLinearMap.isUnit_iff_bijective.mpr j.bijective
  by_cases hp : 0 < M.det
  · exact ⟨a,M,⟨unit,fun _ => hp⟩,e⟩
  have hr : 1 ≤ r := by
    by_contra! h
    have hz : r = 0 := by omega
    subst r
    have eq : M = 1 := Subsingleton.elim _ _
    rw [eq,show (1 : Operator 0 0).det = 1 from LinearMap.det_id] at hp
    exact hp zero_lt_one
  let g := Charts.reflectLast hr true
  let N := g.val.toLinearMap.toContinuousLinearMap
  have n : IsUnit N := ContinuousLinearMap.isUnit_iff_bijective.mpr g.val.bijective
  refine ⟨Grass.right a g,M.comp N,⟨unit.mul n,fun _ => ?_⟩,
    congrArg (fun z : Operator r q => z.comp N) e⟩
  have hn : N.det = -1 := (rot_det g).trans (Charts.D_reflect hr true)
  rw [det_comp,hn]
  have hne := (det_unit _).mp unit
  exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt hp) hne) (by norm_num)

lemma real_patch {T : Type} [TopologicalSpace T]
    (D : Presentation G r q (ThomLevels.Frame ℝ r q) T)
    (e : D.A = truncOp) (a : ThomLevels.Frame ℝ r q) :
    Nonempty (D.PatchData a) := by
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective (D.A a).toLinearMap
    (LinearMap.ker_eq_bot.mpr (D.inj a))
  let L := l.toContinuousLinearMap
  refine ⟨⟨L,⊤,ContinuousLinearMap.ext (fun x => DFunLike.congr_fun hl x),
    fun _ _ => Submodule.mem_top,?_⟩⟩
  intro B _ h
  rw [e]
  exact real_factor B (Function.LeftInverse.injective
    (show Function.LeftInverse L B from fun x => DFunLike.congr_fun h x))

def soPresentation (r q : ℕ) :
    Presentation .SO r q (ThomLevels.Frame ℝ r q) (SOtotal r q) where
  A := truncOp
  cont := trunc_cont
  inj := trunc_inj
  ev := (Models.oriented r q).ev
  cev := (Models.oriented r q).ce
  closed := (properEvaluation (Models.oriented r q) (orientedTotalHaus r q)).isClosedMap
  surj := evaluationSurj (Models.oriented r q) oriented_surjective
  change := by
    intro a b v w h
    have eq : orientedSpan a = orientedSpan b := congrArg OrientedTautological.base h
    refine ⟨funext fun i => congrArg (fun t : SOtotal r q => t.vector.val i.val) h,?_⟩
    obtain ⟨g,rfl⟩ := Quotient.exact eq
    refine ⟨g.val.val.toLinearMap.toContinuousLinearMap,⟨?_,?_⟩,rfl⟩
    · exact ContinuousLinearMap.isUnit_iff_bijective.mpr g.val.val.bijective
    · intro _
      change 0 < LinearMap.det g.val.val.toLinearMap
      rw [← LinearEquiv.coe_det,show LinearEquiv.det g.val.val = 1 from g.property]
      exact zero_lt_one
  identify := by
    intro a b v w e M p h
    apply (Models.oriented r q).ext
    · exact oriented_same p h
    · change a.eval v = b.eval w
      rw [← trunc_pad,← trunc_pad,e]

open JointGeometry.UniversalBundle
open scoped Matrix
open private compactProjectors from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

lemma proj_exists (a : ThomLevels.Frame ℝ r q) :
    ∃ P : Projectors r (Fin q), plane P = LinearMap.range (truncOp a).toLinearMap := by
  apply plane_exists
  rw [LinearMap.finrank_range_of_inj (show Function.Injective (truncOp a).toLinearMap from
    trunc_inj a),Module.finrank_pi,Fintype.card_fin]

def matrixBase (a : ThomLevels.Frame ℝ r q) := (proj_exists a).choose

lemma matrix_plane (a : ThomLevels.Frame ℝ r q) :
    plane (matrixBase a) = LinearMap.range (truncOp a).toLinearMap :=
  (proj_exists a).choose_spec

lemma matrix_cont : Continuous (matrixBase (r := r) (q := q)) := by
  let := compactProjectors (ι := Fin q) r
  apply continuous_of_isClosed_graph
  have e : Function.graph (matrixBase (r := r) (q := q)) =
      ⋂ v : V r, {p : ThomLevels.Frame ℝ r q × Projectors r (Fin q) |
        p.2.val *ᵥ (truncOp p.1 v) = truncOp p.1 v} := by
    ext ⟨a,P⟩
    change matrixBase a = P ↔ _
    rw [mem_iInter]
    constructor
    · rintro rfl v
      apply (memPlane _ _).mp
      rw [matrix_plane]
      exact ⟨v,rfl⟩
    · intro h
      apply projector_ext_of_plane
      apply Submodule.eq_of_le_of_finrank_eq _ ((planeRank _).trans (planeRank _).symm)
      rw [matrix_plane]
      rintro _ ⟨v,rfl⟩
      exact (memPlane _ _).mpr (h v)
  rw [e]
  apply isClosed_iInter
  intro v
  have c : Continuous (fun p : ThomLevels.Frame ℝ r q × Projectors r (Fin q) => truncOp p.1 v) :=
    (trunc_cont.comp continuous_fst).clm_apply continuous_const
  exact isClosed_eq ((continuous_subtype_val.comp continuous_snd).matrix_mulVec c) c

def matrixEval (p : ThomLevels.Frame ℝ r q × V r) : Tautological r (Fin q) :=
  ⟨(matrixBase p.1,truncOp p.1 p.2),(memPlane _ _).mp (by
    rw [matrix_plane]
    exact ⟨_,rfl⟩)⟩

lemma matrixEval_cont : Continuous (matrixEval (r := r) (q := q)) :=
  ((matrix_cont.comp continuous_fst).prodMk
    ((trunc_cont.comp continuous_fst).clm_apply continuous_snd)).subtype_mk _

lemma matrixBase_surj (P : Projectors r (Fin q)) : ∃ a, matrixBase (r := r) a = P := by
  let e := (Module.finBasis ℝ (plane P)).reindex (finCongr (planeRank P))
  let B := (plane P).subtype.comp e.equivFun.symm.toLinearMap
  obtain ⟨a,M,h⟩ := frame_factor B (Subtype.val_injective.comp e.equivFun.symm.injective)
  refine ⟨a,projector_ext_of_plane ?_⟩
  rw [matrix_plane]
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    rw [ContinuousLinearMap.coe_coe,h]
    exact (e.equivFun.symm _).property
  · intro hx
    obtain ⟨v,hv⟩ := (e.equivFun.symm.surjective.comp M.surjective) ⟨x,hx⟩
    exact ⟨v,(h v).trans (congrArg Subtype.val hv)⟩

lemma matrixEval_surj : Function.Surjective (matrixEval (r := r) (q := q)) := by
  rintro ⟨⟨P,v⟩,hv⟩
  obtain ⟨a,rfl⟩ := matrixBase_surj P
  have h := (memPlane (matrixBase a) v).mpr hv
  rw [matrix_plane] at h
  obtain ⟨w,rfl⟩ := h
  exact ⟨(a,w),rfl⟩

def oPresentation (r q : ℕ) [LocallyCompactSpace (Tautological r (Fin q))] :
    Presentation .O r q (ThomLevels.Frame ℝ r q) (Tautological r (Fin q)) where
  A := truncOp
  cont := trunc_cont
  inj := trunc_inj
  ev := matrixEval
  cev := matrixEval_cont
  closed := (evalProper matrixEval matrixEval_cont (fun t => zeroPad t.val.2)
    ((LinearMap.continuous_of_finiteDimensional _).comp continuous_subtype_val.snd)
    trunc_pad).isClosedMap
  surj := matrixEval_surj
  change := by
    intro a b v w e
    have eq : matrixBase a = matrixBase b := congrArg (fun z => z.val.1) e
    have sp := trunc_span a b (by rw [← matrix_plane,← matrix_plane,eq])
    obtain ⟨g,rfl⟩ := Charts.same_span _ _ sp
    exact ⟨congrArg (fun z => z.val.2) e,g.val.toLinearMap.toContinuousLinearMap,
      ⟨ContinuousLinearMap.isUnit_iff_bijective.mpr g.val.bijective,by simp⟩,rfl⟩
  identify := by
    intro a b v w e M p h
    refine Subtype.ext (Prod.ext (projector_ext_of_plane ?_) e)
    change plane (matrixBase a) = plane (matrixBase b)
    rw [matrix_plane,matrix_plane,h]
    exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (show Function.Surjective M.toLinearMap from (ContinuousLinearMap.isUnit_iff_bijective.mp p.1).2))).symm

section Unitary
variable {s n : ℕ}
  (i : V r ≃L[ℝ] Std ℂ s) (j : V q ≃L[ℝ] Std ℂ n)

def underlying (B : Std ℂ s →ₗ[ℂ] Std ℂ n) : Operator r q :=
  j.symm.toContinuousLinearMap.comp
    ((B.restrictScalars ℝ).toContinuousLinearMap.comp i.toContinuousLinearMap)

lemma packed (B : Std ℂ s →ₗ[ℂ] Std ℂ n) (v : V r) :
    j (underlying i j B v) = B (i v) := j.apply_symm_apply _

lemma underlying_comp {p k : ℕ} (l : V p ≃L[ℝ] Std ℂ k)
    (B : Std ℂ n →ₗ[ℂ] Std ℂ k) (C : Std ℂ s →ₗ[ℂ] Std ℂ n) :
    (underlying j l B).comp (underlying i j C) = underlying i l (B.comp C) := by
  apply ContinuousLinearMap.ext
  intro x
  apply l.injective
  rw [ContinuousLinearMap.comp_apply,packed,packed,packed]
  rfl

lemma underlying_inj (B : Std ℂ s →ₗ[ℂ] Std ℂ n) :
    Function.Injective (underlying i j B) ↔ Function.Injective B := by
  constructor
  · intro h x y he
    obtain ⟨a,rfl⟩ := i.surjective x
    obtain ⟨b,rfl⟩ := i.surjective y
    exact congrArg i (h (j.injective (by rw [packed,packed,he])))
  · exact fun h => j.symm.injective.comp (h.comp i.injective)

lemma underlying_unit (B : Std ℂ s →ₗ[ℂ] Std ℂ s) :
    IsUnit (underlying i i B) ↔ IsUnit B := by
  rw [ContinuousLinearMap.isUnit_iff_bijective,Module.End.isUnit_iff]
  have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (underlying i i B).toLinearMap) rfl
  have k := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B) rfl
  exact ⟨fun p => let a := (underlying_inj i i B).mp p.1; ⟨a,k.mp a⟩,
    fun p => let a := (underlying_inj i i B).mpr p.1; ⟨a,h.mp a⟩⟩

lemma underlying_id : underlying i i (LinearMap.id : Std ℂ s →ₗ[ℂ] Std ℂ s) = 1 := by
  exact ContinuousLinearMap.ext (fun v => i.symm_apply_apply v)

lemma underlying_inv (B : Std ℂ s →ₗ[ℂ] Std ℂ s) (h : IsUnit (underlying i i B)) :
    Ring.inverse (underlying i i B) = underlying i i (Ring.inverse B) := by
  have e : (underlying i i B).comp (underlying i i (Ring.inverse B)) = 1 := by
    rw [underlying_comp,show B.comp (Ring.inverse B) = LinearMap.id from
      Ring.mul_inverse_cancel B ((underlying_unit i B).mp h),underlying_id]
  apply ContinuousLinearMap.ext
  intro v
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp h).1
    (DFunLike.congr_fun ((Ring.mul_inverse_cancel _ h).trans e.symm) v)

def complexOps : Submodule ℝ (Operator r q) where
  carrier := range (underlying i j)
  zero_mem' := ⟨0,ContinuousLinearMap.ext (by intro v; change j.symm 0 = 0; simp)⟩
  add_mem' := by
    rintro _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
    exact ⟨A+B,ContinuousLinearMap.ext fun v => by
      change j.symm (A (i v) + B (i v)) = j.symm (A (i v)) + j.symm (B (i v))
      rw [map_add]⟩
  smul_mem' := by
    rintro c _ ⟨A,rfl⟩
    exact ⟨c • A,ContinuousLinearMap.ext fun v => by
      change j.symm (c • A (i v)) = c • j.symm (A (i v))
      rw [map_smul]⟩

def complexFrame (a : ThomLevels.Frame ℂ s n) := underlying i j (truncOp a).toLinearMap

lemma complex_patch {T : Type} [TopologicalSpace T]
    (D : Presentation .U r q (ThomLevels.Frame ℂ s n) T)
    (e : D.A = complexFrame i j) (a : ThomLevels.Frame ℂ s n) :
    Nonempty (D.PatchData a) := by
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective (truncOp a).toLinearMap
    (LinearMap.ker_eq_bot.mpr (trunc_inj a))
  refine ⟨⟨underlying j i l,complexOps i j,?_,?_,?_⟩⟩
  · rw [e,complexFrame,underlying_comp,hl,underlying_id]
  · intro b hb
    rw [e,complexFrame,underlying_comp] at hb
    rw [e,complexFrame,normalFrame,underlying_comp,underlying_inv i _ hb,underlying_comp]
    exact ⟨_,rfl⟩
  · rintro _ ⟨B,rfl⟩ h
    have inj := (underlying_inj i j B).mp (Function.LeftInverse.injective
      (show Function.LeftInverse (underlying j i l) (underlying i j B)
        from fun v => DFunLike.congr_fun h v))
    obtain ⟨b,M,hM⟩ := frame_factor B inj
    refine ⟨b,underlying i i M.toLinearMap,⟨(underlying_unit i _).mpr
      (by rw [Module.End.isUnit_iff]; exact M.bijective),by simp⟩,?_⟩
    rw [e,complexFrame,underlying_comp]
    exact congrArg (underlying i j) (LinearMap.ext hM)

lemma complex_packed (a : ThomLevels.Frame ℂ s n) (v : V r) :
    j (complexFrame i j a v) = truncOp a (i v) := packed i j _ _

lemma complex_span (a b : ThomLevels.Frame ℂ s n)
    (M : Operator r r) (hu : IsUnit M) (h : complexFrame i j b = (complexFrame i j a).comp M) :
    spanMap a = spanMap b := by
  have eq (v) : truncOp b (i v) = truncOp a (i (M v)) := by
    rw [← complex_packed i j,← complex_packed i j,h,ContinuousLinearMap.comp_apply]
  apply trunc_span
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨v,rfl⟩ := i.surjective x
    obtain ⟨w,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2 v
    exact ⟨_,eq w⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨v,rfl⟩ := i.surjective x
    exact ⟨_,(eq v).symm⟩

def uPresentation :
    Presentation .U r q (ThomLevels.Frame ℂ s n) (Utotal s n) where
  A := complexFrame i j
  cont := continuous_clm_apply.mpr fun x => by
    change Continuous (fun a : ThomLevels.Frame ℂ s n => j.symm (truncOp a (i x)))
    exact
      j.symm.continuous.comp (trunc_cont.clm_apply (continuous_const (y := i x)))
  inj := fun a => (underlying_inj i j _).mpr (trunc_inj a)
  ev := (Models.standard ℂ s n).ev ∘ Prod.map id i
  cev := (Models.standard ℂ s n).ce.comp (continuous_id.prodMap i.continuous)
  closed := (properEvaluation (Models.standard ℂ s n) (complexTotalHaus s n)).isClosedMap.comp
    ((Homeomorph.refl _).prodCongr i.toHomeomorph).isClosedMap
  surj := (evaluationSurj (Models.standard ℂ s n) Charts.span_surjective).comp
    (Function.Surjective.prodMap Function.surjective_id i.surjective)
  change := by
    intro a b v w e
    have sp : spanMap a = spanMap b := congrArg Grass.Tautological.base e
    refine ⟨j.injective ?_,?_⟩
    · rw [complex_packed,complex_packed]
      exact funext fun k => congrArg (fun t : Utotal s n => t.vector.val k.val) e
    · obtain ⟨g,rfl⟩ := Charts.same_span _ _ sp
      refine ⟨underlying i i g.val.toLinearMap,⟨(underlying_unit i _).mpr
        (by rw [Module.End.isUnit_iff]; exact g.val.bijective),by simp⟩,?_⟩
      rw [complexFrame,complexFrame,underlying_comp]
      rfl
  identify := by
    intro a b v w h M p eq
    apply (Models.standard ℂ s n).ext
    · exact complex_span i j _ _ M p.1 eq
    · change a.eval (i v) = b.eval (i w)
      rw [← trunc_pad,← trunc_pad,← complex_packed i j,← complex_packed i j,h]
end Unitary
end Frames

open StructuredZeroSpec StructuredZeroCore
variable {X : TopCat.{0}}

namespace FrameAtlas
variable {F T : Type} [TopologicalSpace F] [TopologicalSpace T]
  (D : FrameAtlas r q m F T) (j : T × X → Target G r q X)

def Represents : Prop :=
  ∀ a ∈ D.pos, ∃ (P : Grass G r q) (e : Module.Basis (Fin r) ℝ P.space),
    (∀ w, (e.equivFun.symm w).val = normalFrame D.L (D.A a) w) ∧ P.sign e = 1 ∧
    ∀ v x, Reads (j (D.ev (a,v),x)) P (D.A a v) x

lemma chart [CompactSpace F] (hj : IsOpenEmbedding j) (rep : D.Represents j)
    (t : T) (x : X) (ht : t ∈ D.domain) :
    ∃ (m : ℕ) (C : GraphChart G r q m X), j (t,x) ∈ C.source := by
  classical
  let : Nonempty (T × X) := ⟨(t,x)⟩
  let i := Function.invFun j
  have inv : Function.LeftInverse i j := Function.leftInverse_invFun hj.injective
  have ci (p : T × X) : ContinuousAt i (j p) := hj.continuousAt_iff.mp
    (by rw [show i ∘ j = id from funext inv]; exact continuousAt_id)
  let B := fun k : Fin r => fun y => D.N y (Pi.single k 1)
  let U := j '' (Prod.fst ⁻¹' D.domain)
  refine ⟨m,⟨U,hj.isOpenMap _ (D.open_domain.preimage continuous_fst),D.L,D.enc,B,
    fun k => D.smooth.clm_apply contDiff_const,1,Prod.snd ∘ i,D.get ∘ Prod.fst ∘ i,
    fun z p => j (D.put p,(i z).2),?_,?_,?_,?_,?_,?_⟩,⟨(t,x),ht,rfl⟩⟩
  · rintro _ ⟨p,_,rfl⟩
    exact (ci p).snd
  · rintro _ ⟨p,hp,rfl⟩
    exact (D.get_cont hp).comp_of_eq (ci p).fst (congrArg Prod.fst (inv p))
  · rintro _ ⟨p,_,rfl⟩ v
    exact hj.continuous.continuousAt.comp
      ((D.put_cont.comp continuous_snd).continuousAt.prodMk
        (((ci p).comp_of_eq (continuous_fst.continuousAt (x := (j p,v))) rfl).snd))
  · rintro _ ⟨p,hp,rfl⟩
    simp only [Function.comp_apply,inv p,D.restore hp]
  · rintro _ ⟨⟨t,x⟩,ht,rfl⟩ Q v z hr
    obtain ⟨⟨a,w⟩,ha,rfl⟩ := (show t ∈ D.domain from ht)
    obtain ⟨P,e,ee,_,he⟩ := rep a ha
    obtain ⟨rfl,rfl,rfl⟩ := reads_unique (he w x) hr
    have left (u : V r) : D.L (e.equivFun.symm u).val = u := by
      rw [ee]
      exact DFunLike.congr_fun (normalFrame_left (D.unit _ ha)) u
    have eq : (fun v : P.space => D.L v.val) = e.equivFun := by
      funext v
      obtain ⟨u,rfl⟩ := e.equivFun.symm.surjective v
      exact (left u).trans (e.equivFun.apply_symm_apply u).symm
    simp only [Function.comp_apply,inv _,D.get_ev (a,w) ha]
    have bij : Function.Bijective (fun v : P.space => D.L v.val) := eq.symm ▸ e.equivFun.bijective
    refine ⟨rfl,bij,?_⟩
    intro M hm hm'
    change D.enc (normalFrame D.L (D.A a)) = D.enc M
    apply congrArg
    apply ContinuousLinearMap.ext
    intro u
    rw [← ee]
    exact congrArg Subtype.val (bij.1 (a₁ := e.equivFun.symm u) (a₂ := ⟨_,hm u⟩)
      ((left u).trans (DFunLike.congr_fun hm' u).symm))
  · rintro _ ⟨p,hp,rfl⟩ v
    obtain ⟨a,ha,eq⟩ := D.cover v.2
    obtain ⟨P,e,ee,sg,he⟩ := rep a ha
    have eb (k : Fin r) : (e k).val = B k v.2 := by
      unfold B
      rw [← eq,← ee]
      simp [Module.Basis.equivFun_symm_apply,Pi.single_apply,ite_smul]
    refine ⟨P,e,eb,sg,?_⟩
    have ev : (∑ k, v.1 k • B k v.2) = normalFrame D.L (D.A a) v.1 :=
      (synth_eq (P := P) e eb v.1).trans (ee v.1)
    rw [ev,D.put_eq v ha eq]
    exact he _ _
end FrameAtlas

section Link
open JointGeometry.Spectra.Specs SpaceBridge
variable {F T : Type} [TopologicalSpace F] [TopologicalSpace T]
  [CompactSpace X] [T2Space X]

def labelMap (X : TopCat.{0}) (k : T → stage G r q) (p : T × X) : Target G r q X :=
  smashPoint (stage G r q) (Spaces.plus X) (k p.1) (Sum.inl p.2)

/-- Changing the presentation of the open part of the Thom stage
commutes with taking the product with the label. -/
lemma label_open (D : FiberStage G r q) (k : T → stage G r q)
    (hk : IsOpenEmbedding k) (hn : ∀ t, k t ≠ (stage G r q).point) :
    IsOpenEmbedding (labelMap X k) := by
  have ex (t : T) : ∃ b : D.T, (↑b : OnePoint D.T) = D.e (k t) :=
    OnePoint.ne_infty_iff_exists.mp (fun h => hn t (D.e.injective (h.trans D.point.symm)))
  choose f hf using ex
  have hf' : IsOpenEmbedding f := by
    apply (IsOpenEmbedding.of_comp_iff f OnePoint.isOpenEmbedding_coe).mp
    rw [show OnePoint.some ∘ f = D.e ∘ k from funext hf]
    exact D.e.isOpenEmbedding.comp hk
  obtain ⟨E,_,he⟩ := label_homeo D X
  apply (IsOpenEmbedding.of_comp_iff _ E.isOpenEmbedding).mp
  have eq : E ∘ labelMap X k = OnePoint.some ∘ Prod.map f id := by
    funext p
    have e := he (f p.1) p.2
    rw [hf,D.e.symm_apply_apply] at e
    exact e
  rw [eq]
  exact OnePoint.isOpenEmbedding_coe.comp (hf'.prodMap IsOpenEmbedding.id)

def HasGraphs (G : StructureGroup) (r q : ℕ) (X : TopCat.{0}) :=
  ∀ z : Target G r q X, Hit z → ∃ (m : ℕ) (C : GraphChart G r q m X), z ∈ C.source

lemma graphs_from_frames [CompactSpace F]
    (D : Presentation G r q F T) (S : FiberStage G r q)
    (E : stage G r q ≃ₜ OnePoint T) (hp : E (stage G r q).point = ∞)
    (patch : ∀ a, Nonempty (D.PatchData a))
    (realize : ∀ a, ∃ (P : Grass G r q) (e : Module.Basis (Fin r) ℝ P.space),
      (∀ w, (e.equivFun.symm w).val = D.A a w) ∧ P.sign e = 1 ∧
      ∀ w, Chart P (D.A a w) (E.symm ↑(D.ev (a,w)))) :
    HasGraphs G r q X := by
  rintro _ ⟨P,x,_,z,hz,rfl⟩
  have hn : E z ≠ ∞ := fun h => chart_ne hz (E.injective (h.trans hp.symm))
  obtain ⟨t,et⟩ := OnePoint.ne_infty_iff_exists.mp hn
  have ez : E.symm ↑t = z := E.symm_apply_eq.mpr et
  obtain ⟨⟨a,v⟩,rfl⟩ := D.surj t
  obtain ⟨h⟩ := patch a
  obtain ⟨m,C,ev,act,ha,good⟩ := D.atlas a h
  let k := fun t : T => E.symm ↑t
  have oj : IsOpenEmbedding (labelMap X k) := label_open S k
    (E.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)
    (fun b h => OnePoint.coe_ne_infty _ ((E.symm_apply_eq.mp h).trans hp))
  have rep : C.Represents (labelMap X k) := by
    intro b hb
    obtain ⟨Q,e,eq,sg,he⟩ := realize b
    rw [← act] at eq he
    obtain ⟨c,ec,sc⟩ := normalize_basis (P := Q) e eq sg (good b hb)
    refine ⟨Q,c,ec,sc,fun u y => ⟨?_,_,he u,?_⟩⟩
    · rw [← eq]
      exact Subtype.property _
    · rw [ev]
      rfl
  rw [← ez]
  exact C.chart _ oj rep (D.ev (a,v)) x (by
    rw [← ev]
    exact (C.domain_ev _).mpr ha)
end Link

section Instances
open ThomLevels JointTopology.Bundles JointTopology.Bundles.Grass
open JointGeometry.UniversalBundle
variable [CompactSpace X] [T2Space X]

lemma range_basis (A : Operator r q) (h : Function.Injective A)
    (P : Submodule ℝ (V q)) (e : LinearMap.range A.toLinearMap = P) :
    ∃ b : Module.Basis (Fin r) ℝ P, ∀ w, (b.equivFun.symm w).val = A w := by
  subst P
  let j := LinearEquiv.ofInjective A.toLinearMap h
  let b := (Pi.basisFun ℝ (Fin r)).map j
  have eq : b.equivFun.symm = j := by
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro i
    change b.equivFun.symm _ = _
    simp [Pi.basisFun_apply,b]
  exact ⟨b,fun w => by rw [eq]; rfl⟩

lemma o_graphs : HasGraphs .O r q X := by
  let := frameCompact (K := ℝ) (r := r) (N := q)
  let := real_lc (r := r) (q := q)
  obtain ⟨E,hp,he⟩ := real_homeo r q
  obtain ⟨S⟩ := fiberReal r q
  apply graphs_from_frames (oPresentation r q) S E hp (real_patch _ rfl)
  intro a
  let P : Grass .O r q := ⟨plane (matrixBase a),planeRank _,by simp,by simp,
    fun _ => 1,by simp,by simp⟩
  obtain ⟨b,eb⟩ := range_basis (truncOp a) (trunc_inj a) P.space (matrix_plane a).symm
  refine ⟨P,b,eb,rfl,?_⟩
  intro w
  let u := matrixEval (a,w)
  refine ⟨shrinkReal u,?_,E.symm_apply_eq.mpr (he u).symm,rfl,rfl⟩
  intro h
  have k := round_len u
  change squaredLength (shrinkReal u).val.val.2 = 1 at h
  rw [h,sub_self] at k
  exact (inv_pos.mpr (show 0 < 1 + squaredLength u.val.2 by
    linarith [squaredLength_nonneg u.val.2])).ne k

lemma so_graphs : HasGraphs .SO r q X := by
  let := frameCompact (K := ℝ) (r := r) (N := q)
  obtain ⟨S⟩ := fiberSO r q
  apply graphs_from_frames (soPresentation r q) S (Homeomorph.refl _) rfl (real_patch _ rfl)
  intro a
  obtain ⟨P,b,eb,sg⟩ := oriented_base a
  exact ⟨P,b,fun w => funext (basis_eval b a eb w),sg,
    fun w => ⟨a,w,b,rfl,eb,sg,fun _ => rfl⟩⟩

def packLinear (hr : Even r) : V r ≃L[ℝ] Frames.Std ℂ (r/2) where
  toEquiv := (packComplex hr).toEquiv
  map_add' := by
    intro u v
    funext i; apply Complex.ext <;> rfl
  map_smul' := by
    intro c u
    funext i; apply Complex.ext <;> simp [packComplex]
  continuous_toFun := (packComplex hr).continuous
  continuous_invFun := (packComplex hr).symm.continuous

lemma pack_real (hq : Even q) (z : ℕ → ℂ) :
    packLinear hq (realify q z) = fun i => z i.val := by
  funext i
  change packComplex hq (realify q z) i = _
  apply Complex.ext <;> simp [packComplex,realify,show (2*i.val+1)/2 = i.val by omega]

lemma u_graphs (hr : Even r) (hq : Even q) : HasGraphs .U r q X := by
  let := frameCompact (K := ℂ) (r := r/2) (N := q/2)
  let i := packLinear hr
  let j := packLinear hq
  let D := uPresentation i j
  obtain ⟨S⟩ := fiberU hr hq
  apply graphs_from_frames D S (Homeomorph.refl _) rfl (complex_patch i j D rfl)
  intro a
  obtain ⟨P,hP⟩ := complex_base hr hq a
  have vec (v) : D.A a v = realify q (a.eval (i v)) := by
    apply j.injective
    exact (complex_packed i j a v).trans (pack_real hq _).symm
  have rng : LinearMap.range (D.A a).toLinearMap = P.space := by
    apply SetLike.coe_injective
    rw [hP]
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨_,⟨i w,rfl⟩,(vec w).symm⟩
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      obtain ⟨v,rfl⟩ := i.surjective w
      exact ⟨v,vec v⟩
  obtain ⟨b,hb⟩ := range_basis (D.A a) (D.inj a) P.space rng
  exact ⟨P,b,hb,P.unsigned (by simp) b,fun v => ⟨D.ev (a,v),rfl,hP,vec v⟩⟩

lemma local_problem (G : StructureGroup) (r q : ℕ) (ha : Admissible G r q)
    (X : TopCat.{0}) [CompactSpace X] [T2Space X] : LocalProblem G r q X := by
  apply local_of_graphs ha
  cases G with
  | O => exact o_graphs
  | SO => exact so_graphs
  | U => exact u_graphs (ha.2.2 rfl).1 (ha.2.2 rfl).2
  | framed => exact (ha.1 rfl).elim

theorem approximation : StructuredPerturbationSpec.approximation :=
  approximation_of_local local_problem

theorem perturbSlab : StructuredPerturbationSpec.perturbSlab :=
  perturbSlab_of_local local_problem
end Instances

end IndexGeometry.TOP05.StructuredPerturbation
