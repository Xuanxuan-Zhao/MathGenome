import Mathlib.Geometry.Manifold.Instances.Sphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
import Mathlib.Analysis.InnerProductSpace.Calculus
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

noncomputable section
namespace JointTopology.Surgery.TraceCharts.Prepared
open HandleData SurgeryData Topology Set SmoothManifolds ModelData Corners
open Filter hiding join
open scoped ContDiff
universe u v

section Assembly
variable {X : Type u} [TopologicalSpace X] {n : ℕ} {b : ModelKind}

/-- The inverse of the first chart is itself a plot on the model subset.
This gives an ambient extension even for a transition based at the boundary. -/
theorem testedTransition {Q : Plots X} {c e : ModelData.ModelChart n b X}
    (hc : DGlue.Tests Q c) (he : DGlue.Tests Q e)
    {x : X} (hx : x ∈ c.source) (hy : x ∈ e.source) :
    MapData.ChartContDiffAt (⊤ : ℕ∞) c e id x := by
  have ht := c.map_source hx
  have hm : c.symm (c x) ∈ c.source := c.map_target ht
  have hn : c.symm (c x) ∈ e.source := by rwa [c.left_inv hx]
  have hp : Q (ModelData.modelSet n b) c.symm (c x) := by
    apply (hc _ _ _ hm).mpr
    refine ⟨c.symm.continuousAt ht,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
    filter_upwards [c.open_target.eventually_mem ht] with w hw
    exact congrArg Subtype.val (c.right_inv hw).symm
  obtain ⟨U,hU,hu,g,hg,eq⟩ := ((he _ _ _ hn).mp hp).2
  refine ⟨U,hU,hu,g,hg,?_⟩
  filter_upwards [(c.continuousAt hx).eventually eq,c.open_source.eventually_mem hx] with y hy' h
  change g (c y).val = (e (c.symm (c y))).val at hy'
  rwa [c.left_inv h] at hy'

def TestedCover (n : ℕ) (Q : Plots X) (B : Set X) : Prop :=
  ∀ x : X, ∃ c : ModelData.ModelChart n .halfSpace X, x ∈ c.source ∧ DGlue.Tests Q c ∧
    ∀ y ∈ c.source, y ∈ B ↔ (c y).val ∈ BoundaryData.modelFace n .halfSpace

theorem TestedCover.build [T2Space X] [SecondCountableTopology X]
    {Q : Plots X} {B : Set X} (h : TestedCover n Q B) :
    ∃ S : Manifold n .halfSpace X, boundary S = B ∧
    ∀ {m : ℕ} (s : Set (ModelData.Euclidean m)) (f : s → X) (x : s), charts S s f x ↔ Q s f x := by
  let A : Set (ModelData.ModelChart n .halfSpace X) := {c | DGlue.Tests Q c ∧
    ∀ y ∈ c.source, y ∈ B ↔ (c y).val ∈ BoundaryData.modelFace n .halfSpace}
  have cov : AtlasData.IsAtlas A := by
    intro x
    obtain ⟨c,hx,hc⟩ := h x
    exact ⟨c,hc,hx⟩
  obtain ⟨S,_,hb,hs⟩ := DGlue.assemble Q B cov (fun _ hc => hc.1) (fun _ hc => hc.2)
    (fun _ hc _ he _ _ => testedTransition hc.1 he.1)
  exact ⟨S,hb,hs⟩
end Assembly

variable {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q}
  {P : Joined (topFoot a)} (D : Prepared P)

def flatten (g : ℝ → ℝ) (p : Plane) : Plane :=
  (p.1-p.2,p.1+p.2-g (p.1-p.2))

def unflatten (g : ℝ → ℝ) (p : Plane) : Plane :=
  ((p.2+g p.1+p.1)/2,(p.2+g p.1-p.1)/2)

theorem flatten_inverse (g : ℝ → ℝ) (p : Plane) :
    unflatten g (flatten g p) = p := by
  ext <;> simp only [unflatten,flatten] <;> ring

theorem unflatten_inverse (g : ℝ → ℝ) (p : Plane) :
    flatten g (unflatten g p) = p := by
  have e : (unflatten g p).1 - (unflatten g p).2 = p.1 := by unfold unflatten; dsimp; ring
  unfold flatten
  rw [e]
  exact Prod.ext rfl (by dsimp [unflatten]; ring)

def flattenHomeo : Plane ≃ₜ Plane where
  toFun := flatten D.g
  invFun := unflatten D.g
  left_inv := flatten_inverse _
  right_inv := unflatten_inverse _
  continuous_toFun := by have := D.smooth.continuous; unfold flatten; fun_prop
  continuous_invFun := by have := D.smooth.continuous; unfold unflatten; fun_prop

theorem flat_domain (p : Plane) :
    p ∈ rounded D.g D.r ↔ p ∈ square D.r ∧ 0 ≤ (D.flattenHomeo p).2 :=
  and_congr_right fun _ => sub_nonneg.symm

section Transform
variable {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma smoothSubstitution {Y : Type v} {i : Y → E} {f : s → Y}
    (h : ambient i s f x) {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ambient (g ∘ i) s f x := by
  obtain ⟨U,ho,hx,b,hb,he⟩ := h
  exact ⟨U,ho,hx,g ∘ b,hg.comp_contDiffOn hb,he.mono fun _ e => congrArg g e⟩

theorem flat_test (f : s → Rim k q × rounded D.g D.r) :
    seamPlots k q (rounded D.g D.r) s f x ↔
    ambient (fun p => (p.1.1.val,p.1.2.val,flatten D.g p.2.val)) s f x := by
  have hg := D.smooth
  constructor
  · intro h
    exact smoothSubstitution (i := fun p : Rim k q × rounded D.g D.r =>
      (p.1.1.val,p.1.2.val,p.2.val)) h
      (g := fun p => (p.1,p.2.1,flatten D.g p.2.2)) (by unfold flatten; fun_prop)
  · intro h
    have hi := smoothSubstitution h (g := fun p => (p.1,p.2.1,unflatten D.g p.2.2))
      (by unfold unflatten; fun_prop)
    unfold seamPlots
    simpa only [Function.comp_def,flatten_inverse] using hi
end Transform

section Overlap
open RimData
abbrev Strip := Band (inside k q (D.s/2)) D.r
abbrev Patch := Rim k q × rounded D.g D.r

/-- A set-theoretic coordinate detector. The radius of the first vector
is one plus signed height on either side. No regularity is used off the patches. -/
def readBase : L.X → V k × V q :=
  Function.extend D.b (fun p => (p.1.val,p.2.val)) (fun _ => 0)

lemma readBase_eq (p : Wide k q D.R) : D.readBase (D.b p) = (p.1.val,p.2.val) :=
  D.full.1.injective.extend_apply _ _ _

def readOld (p : L.X × unitInterval) : V k × V q :=
  ((2-p.2.val) • (D.readBase p.1).1,(D.readBase p.1).2)

def detector (z : P.Z) : V k × V q := by
  classical
  exact if h : z ∈ range P.old then D.readOld h.choose
    else Function.extend P.block (fun p => (p.1.val,p.2.val)) (fun _ => 0) z

lemma detectOld (p : L.X × unitInterval) : D.detector (P.old p) = D.readOld p := by
  have h : P.old p ∈ range P.old := mem_range_self p
  unfold detector
  rw [dite_eq_left h,P.left.injective h.choose_spec]

lemma readFoot (z : Wall k q) : D.readBase (a.a z) = (z.1.val,z.2.val) := by
  rw [← D.agrees z,D.readBase_eq]
  rfl

lemma detectBlock (p : Handle k q) : D.detector (P.block p) = (p.1.val,p.2.val) := by
  by_cases h : P.block p ∈ range P.old
  · obtain ⟨x,hx⟩ := h
    obtain ⟨z,rfl,rfl⟩ := (P.meet _ _).mp hx
    rw [← hx,D.detectOld]
    norm_num [readOld,topFoot,D.readFoot,wall]
  · unfold detector
    rw [dite_eq_right h,P.right.injective.extend_apply]

lemma detectBand (p : D.Strip) :
    D.detector (D.band p) = ((1+p.2.val) • p.1.val.1.val,p.1.val.2.val) := by
  obtain ⟨z,t⟩ := p
  rcases le_total 0 t.val with h|h
  · let w : Half D.r := ⟨t.val,h,t.property.2⟩
    rw [show (z,t) = (z,plus w) from rfl,D.plusEq (z,w),D.detectOld]
    simp only [readOld,cylinderBand,D.readFoot,height,plus]
    rw [show 2-(1-w.val) = 1+w.val by ring]
  · let w : Half D.r := ⟨-t.val,neg_nonneg.mpr h,by simpa using neg_lt_neg t.property.1⟩
    have ht : t = minus w := Subtype.ext (neg_neg _).symm
    rw [ht,D.minusEq (z,w),D.detectBlock]
    simp [diskBand,polar,minus,sub_eq_add_neg]

lemma detectAngle (z : Rim k q) (t : angle D.r) :
    D.detector (D.j (z,t)) =
      ((1+t.val.1) • z.1.val,(1-t.val.2) • z.2.val) := by
  by_cases h : 0 ≤ t.val.1
  · let w : leftHalf D.r := ⟨t.val,t.property.1,h⟩
    rw [show t = il w from rfl,D.old (z,w),D.detectOld]
    unfold readOld left
    rw [D.readBase_eq]
    change ((2-(1-t.val.1)) • z.1.val,(1-t.val.2) • z.2.val) = _
    rw [show 2-(1-t.val.1) = 1+t.val.1 by ring]
    rfl
  · let w : quadrant D.r := ⟨t.val,t.property.1,(lt_of_not_ge h).le,t.property.2.resolve_left h⟩
    rw [show t = ir w from rfl,D.block (z,w),D.detectBlock]
    change ((1- -t.val.1) • z.1.val,(1-t.val.2) • z.2.val) = _
    rw [sub_neg_eq_add]
    rfl

abbrev CornerCoords (k q : ℕ) := V k × V q × Plane
abbrev StripCoords (k q : ℕ) := V k × V q × ℝ

def toStrip (p : CornerCoords k q) : StripCoords k q :=
  (p.1,(1-p.2.2.2) • p.2.1,p.2.2.1)

def toCornerCoords (p : StripCoords k q) : CornerCoords k q :=
  (p.1,‖p.2.1‖⁻¹ • p.2.1,p.2.2,1-‖p.2.1‖)

def patchCoords (p : D.Patch) : CornerCoords k q := (p.1.1.val,p.1.2.val,p.2.val)
def bandCoords (w : D.Strip) : StripCoords k q := (w.1.val.1.val,w.1.val.2.val,w.2.val)

set_option maxHeartbeats 600000 in
lemma overlap (p : D.Patch) (w : D.Strip) (e : D.chart p = D.band w) :
    D.s/2 < p.2.val.2 ∧ D.bandCoords w = toStrip (D.patchCoords p) := by
  let t := D.change.symm p.2
  have eq := congrArg D.detector e
  change D.detector (D.j (p.1,t)) = _ at eq
  rw [D.detectAngle,D.detectBand] at eq
  have h₁ := Prod.mk.inj eq
  have h₂ := congrArg norm h₁.2
  have hv : 0 < 1-t.val.2 := sub_pos.mpr ((abs_lt.mp t.property.1.2).2.trans D.small)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hv,p.1.2.property,mul_one] at h₂
  have hw : ‖w.1.val.2.val‖ < 1-D.s/2 := w.1.property
  have hb : D.s/2 < t.val.2 := by linarith
  have hf : p.2.val = t.val := by
    have hh := D.fixed t (fun h => (not_lt.mpr hb.le) ((le_abs_self _).trans_lt h.2))
    rwa [show D.change t = p.2 from D.change.apply_symm_apply _] at hh
  have hr : 0 < 1+t.val.1 := by linarith [(abs_lt.mp t.property.1.1).1,D.small]
  have hs : 0 < 1+w.2.val := by linarith [w.2.property.1,D.small]
  have h₃ := congrArg norm h₁.1
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hs,
    p.1.1.property,w.1.val.1.property,mul_one,mul_one] at h₃
  have h₄ := h₁.1
  rw [← h₃] at h₄
  unfold bandCoords toStrip patchCoords
  rw [hf]
  exact ⟨hb,Prod.ext (smul_right_injective _ hr.ne' h₄).symm
    (Prod.ext h₁.2.symm (add_left_cancel h₃).symm)⟩

lemma overlapInverse (p : D.Patch) (w : D.Strip) (e : D.chart p = D.band w) :
    (D.bandCoords w).2.1 ≠ 0 ∧ D.patchCoords p = toCornerCoords (D.bandCoords w) := by
  rw [(D.overlap p w e).2]
  have h : 0 < 1-p.2.val.2 := sub_pos.mpr ((abs_lt.mp p.2.property.1.2).2.trans D.small)
  have hn : ‖(1-p.2.val.2) • p.1.2.val‖ = 1-p.2.val.2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h,p.1.2.property,mul_one]
  simp only [toStrip,patchCoords,toCornerCoords,hn,inv_smul_smul₀ h.ne',sub_sub_cancel]
  exact ⟨norm_pos_iff.mp (hn.symm ▸ h),trivial⟩

/-- Both directions hold for arbitrary test subsets, also for plots crossing
the glued face. The radial inverse is used only at nonzero second vectors. -/
theorem overlapPlots {m : ℕ} {s : Set (ModelData.Euclidean m)} (x : s)
    (f : s → D.Patch) (h : s → D.Strip) (e : D.chart ∘ f =ᶠ[𝓝 x] D.band ∘ h) :
    seamPlots k q (rounded D.g D.r) s f x ↔ bandPlots (inside k q (D.s/2)) D.r s h x := by
  change ambient D.patchCoords s f x ↔ ambient D.bandCoords s h x
  constructor
  · intro hf
    obtain ⟨U,ho,hx,b,hb,he⟩ := smoothSubstitution hf (g := toStrip) (by unfold toStrip; fun_prop)
    refine ⟨U,ho,hx,b,hb,?_⟩
    filter_upwards [he,e] with y hy ey
    exact hy.trans (D.overlap (f y) (h y) ey).2.symm
  · rintro ⟨U,ho,hx,b,hb,he⟩
    let W : Set (StripCoords k q) := {z | z.2.1 ≠ 0}
    have hw : IsOpen W := isOpen_ne_fun (continuous_snd.fst) continuous_const
    have hz : b x.val ∈ W := by
      rw [show b x.val = D.bandCoords (h x) from he.eq_of_nhds]
      exact (D.overlapInverse _ _ e.eq_of_nhds).1
    let S := U ∩ b ⁻¹' W
    have hc := hb.mono (show S ⊆ U from inter_subset_left)
    have hn : ∀ y ∈ S, (b y).2.1 ≠ 0 := fun _ hy => hy.2
    have hd := hc.snd.fst.norm ℝ hn
    refine ⟨S,hb.continuousOn.isOpen_inter_preimage ho hw,⟨hx,hz⟩,toCornerCoords ∘ b,
      hc.fst.prodMk (((hd.inv fun y hy => norm_ne_zero_iff.mpr (hn y hy)).smul hc.snd.fst).prodMk
        (hc.snd.snd.prodMk (contDiffOn_const.sub hd))),?_⟩
    filter_upwards [he,e] with y hy ey
    exact (congrArg toCornerCoords hy).trans (D.overlapInverse (f y) (h y) ey).2.symm

end Overlap

section Coverage

def protectedAngle : Set (angle D.r) :=
  {p | |p.val.1| ≤ D.s/2 ∧ |p.val.2| ≤ D.s/2}

def protectedRegion : Set P.Z :=
  D.j '' (univ ×ˢ D.protectedAngle)

lemma protected_subset : D.protectedRegion ⊆ D.zone := by
  rintro _ ⟨⟨z,t⟩,⟨_,ht⟩,rfl⟩
  have h : D.s/2 < D.s := by linarith [D.spos]
  refine ⟨(z,D.change t),?_,?_⟩
  · change (D.change.symm (D.change t)).val ∈ square D.s
    rw [D.change.symm_apply_apply]
    exact ⟨ht.1.trans_lt h,ht.2.trans_lt h⟩
  · simp [chart]

lemma protected_closed : IsClosed D.protectedRegion := by
  let _ := P.sep
  have sphereCompact (n : ℕ) : CompactSpace (HandleData.Sphere n) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.sphere] using! isCompact_sphere (0 : V n) 1)
  let _ := sphereCompact k
  let _ := sphereCompact q
  suffices h : IsCompact D.protectedAngle from
    ((isCompact_univ.prod h).image D.patch.continuous).isClosed
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  let I := Icc (-(D.s/2)) (D.s/2)
  have eq : Subtype.val '' D.protectedAngle =
      (I ×ˢ I) ∩ ({p : Plane | 0 ≤ p.1} ∪ {p : Plane | 0 ≤ p.2}) := by
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨abs_le.mp ht.1,abs_le.mp ht.2⟩,t.property.2⟩
    · rintro ⟨⟨hu,hv⟩,hh⟩
      have h : D.s/2 < D.r := by linarith [D.spos,D.smaller]
      have hu' := abs_le.mpr hu
      have hv' := abs_le.mpr hv
      exact ⟨⟨p,⟨hu'.trans_lt h,hv'.trans_lt h⟩,hh⟩,⟨hu',hv'⟩,rfl⟩
  rw [eq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))

lemma foot_cover (z : Wall k q) :
    P.old (topFoot a z) ∈ range D.band ∪ D.protectedRegion := by
  by_cases h : z ∈ inside k q (D.s/2)
  · let t : Half D.r := ⟨0,le_rfl,D.pos⟩
    let w : inside k q (D.s/2) := ⟨z,h⟩
    left
    refine ⟨(w,plus t),?_⟩
    rw [D.plusEq (w,t)]
    exact congrArg P.old (Prod.ext rfl (Subtype.ext (sub_zero _)))
  right
  have hl : 1-D.s/2 ≤ ‖z.2.val‖ := le_of_not_gt h
  have hn : 0 < ‖z.2.val‖ := by linarith [D.smaller,D.small]
  let v := 1-‖z.2.val‖
  have hv : |v| ≤ D.s/2 := by
    rw [abs_of_nonneg (show 0 ≤ v from sub_nonneg.mpr z.2.property)]
    unfold v
    linarith
  have hu : |(0 : ℝ)| ≤ D.s/2 := by rw [abs_zero]; linarith [D.spos]
  have hs : D.s/2 < D.r := by linarith [D.spos,D.smaller]
  let t : leftHalf D.r := ⟨(0,v),⟨hu.trans_lt hs,hv.trans_lt hs⟩,le_rfl⟩
  let y : Rim k q := (z.1,⟨‖z.2.val‖⁻¹ • z.2.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']⟩)
  refine ⟨(y,il t),⟨mem_univ _,hu,hv⟩,?_⟩
  rw [D.old (y,t)]
  apply congrArg P.old
  refine Prod.ext ?_ (Subtype.ext (sub_zero _))
  change D.b (stripPoint D.small D.bound (y,t)) = a.a z
  rw [← D.agrees z]
  apply congrArg D.b
  refine Prod.ext rfl (Subtype.ext ?_)
  change (1-(1-‖z.2.val‖)) • (‖z.2.val‖⁻¹ • z.2.val) = z.2.val
  rw [sub_sub_cancel,smul_inv_smul₀ hn.ne']

lemma cover (y : P.Z) :
    y ∈ range D.chart ∨ y ∈ range D.band ∨
    (y ∈ range P.old ∧ y ∉ range P.block ∧ y ∉ D.protectedRegion) ∨
    (y ∈ range P.block ∧ y ∉ range P.old ∧ y ∉ D.protectedRegion) := by
  by_cases hy : y ∈ D.protectedRegion
  · obtain ⟨p,_,e⟩ := D.protected_subset hy
    exact Or.inl ⟨p,e⟩
  by_cases ho : y ∈ range P.old
  · by_cases hb : y ∈ range P.block
    · obtain ⟨x,rfl⟩ := ho
      obtain ⟨p,hp⟩ := hb
      obtain ⟨z,rfl,_⟩ := (P.meet x p).mp hp.symm
      exact Or.inr (Or.inl ((D.foot_cover z).resolve_right hy))
    exact Or.inr (Or.inr (Or.inl ⟨ho,hb,hy⟩))
  right; right; right
  refine ⟨?_,ho,hy⟩
  obtain ⟨x|p,h⟩ := P.quotient.surjective y
  · exact (ho ⟨x,h⟩).elim
  · exact ⟨p,h⟩

end Coverage

section Descent

def oldArea : Set (L.X × unitInterval) :=
  {z | P.old z ∉ range P.block ∧ P.old z ∉ D.protectedRegion}
def blockArea : Set (Handle k q) :=
  {z | P.block z ∉ range P.old ∧ P.block z ∉ D.protectedRegion}

lemma old_mem {z : L.X × unitInterval} (hz : P.old z ∉ D.zone)
    (hw : z ∉ range (topFoot a)) : z ∈ D.oldArea := by
  refine ⟨?_,fun h => hz (D.protected_subset h)⟩
  rintro ⟨p,hp⟩
  obtain ⟨w,h,_⟩ := (P.meet z p).mp hp.symm
  exact hw ⟨w,h⟩

lemma block_mem {z : Handle k q} (hz : P.block z ∉ D.zone)
    (hw : z ∉ range wall) : z ∈ D.blockArea := by
  refine ⟨?_,fun h => hz (D.protected_subset h)⟩
  rintro ⟨p,hp⟩
  obtain ⟨w,_,h⟩ := (P.meet p z).mp hp
  exact hw ⟨w,h⟩

abbrev cornerPlots : Plots D.Patch := seamPlots k q (rounded D.g D.r)
abbrev stripPlots : Plots D.Strip := bandPlots (inside k q (D.s/2)) D.r

def tracePlots : Plots P.Z := fun s f x =>
  (∃ g, D.cornerPlots s g x ∧ f =ᶠ[𝓝 x] D.chart ∘ g) ∨
  (∃ g, D.stripPlots s g x ∧ f =ᶠ[𝓝 x] D.band ∘ g) ∨
  (∃ g, g x ∈ D.oldArea ∧ cyl L s g x ∧ f =ᶠ[𝓝 x] P.old ∘ g) ∨
  (∃ g, g x ∈ D.blockArea ∧ handlePlots k q s g x ∧ f =ᶠ[𝓝 x] P.block ∘ g)

def CompatibleOn {X : Type v} {Y : Type*} {Z : Type*} (U : Set X)
    (R : Plots X) (T : Plots Y) (i : X → Z) (j : Y → Z) : Prop :=
  ∀ {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s} (f : s → X) (g : s → Y),
    f x ∈ U → i ∘ f =ᶠ[𝓝 x] j ∘ g → (R s f x ↔ T s g x)

structure SideTests (D : Prepared P) : Prop where
  oldCorner : CompatibleOn D.oldArea (cyl L) D.cornerPlots P.old D.chart
  oldStrip : CompatibleOn D.oldArea (cyl L) D.stripPlots P.old D.band
  blockCorner : CompatibleOn D.blockArea (handlePlots k q) D.cornerPlots P.block D.chart
  blockStrip : CompatibleOn D.blockArea (handlePlots k q) D.stripPlots P.block D.band

variable {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}

lemma ambientReflect {X : Type*} {Y : Type*} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {i : X → E} {j : X → Y}
    (hj : Function.Injective j) {f g : s → X} (e : j ∘ f =ᶠ[𝓝 x] j ∘ g)
    (h : ambient i s g x) : ambient i s f x := by
  obtain ⟨U,ho,hx,b,hb,he⟩ := h
  exact ⟨U,ho,hx,b,hb,he.trans (e.mono fun _ he' => congrArg i (hj he').symm)⟩

lemma chartEmbedding : IsOpenEmbedding D.chart :=
  D.patch.comp (IsOpenEmbedding.id.prodMap D.change.symm.isOpenEmbedding)

variable {D}

lemma SideTests.patch (H : SideTests D) (f : s → D.Patch) :
    D.cornerPlots s f x ↔ D.tracePlots s (D.chart ∘ f) x := by
  refine ⟨fun h => Or.inl ⟨f,h,EventuallyEq.rfl⟩,?_⟩
  rintro (⟨g,h,e⟩|⟨g,h,e⟩|⟨g,hg,h,e⟩|⟨g,hg,h,e⟩)
  · exact ambientReflect D.chartEmbedding.injective e h
  · exact (D.overlapPlots x f g e).mpr h
  · exact (H.oldCorner g f hg e.symm).mp h
  · exact (H.blockCorner g f hg e.symm).mp h

lemma SideTests.band (H : SideTests D) (f : s → D.Strip) :
    D.stripPlots s f x ↔ D.tracePlots s (D.band ∘ f) x := by
  refine ⟨fun h => Or.inr (Or.inl ⟨f,h,EventuallyEq.rfl⟩),?_⟩
  rintro (⟨g,h,e⟩|⟨g,h,e⟩|⟨g,hg,h,e⟩|⟨g,hg,h,e⟩)
  · exact (D.overlapPlots x g f e.symm).mp h
  · exact ambientReflect D.bandOpen.injective e h
  · exact (H.oldStrip g f hg e.symm).mp h
  · exact (H.blockStrip g f hg e.symm).mp h

lemma SideTests.old (H : SideTests D) (f : s → L.X × unitInterval) (hf : f x ∈ D.oldArea) :
    cyl L s f x ↔ D.tracePlots s (P.old ∘ f) x := by
  refine ⟨fun h => Or.inr (Or.inr (Or.inl ⟨f,hf,h,EventuallyEq.rfl⟩)),?_⟩
  rintro (⟨g,h,e⟩|⟨g,h,e⟩|⟨g,hg,h,e⟩|⟨g,hg,h,e⟩)
  · exact (H.oldCorner f g hf e).mpr h
  · exact (H.oldStrip f g hf e).mpr h
  · have eq : f =ᶠ[𝓝 x] g := e.mono fun _ he => P.left.injective he
    exact ⟨(DGlue.chartsCongr L.smooth (eq.fun_comp Prod.fst)).mpr h.1,
      ambientReflect Function.injective_id (eq.fun_comp Prod.snd) h.2⟩
  · exact (hf.1 ⟨g x,e.eq_of_nhds.symm⟩).elim

lemma SideTests.block (H : SideTests D) (f : s → Handle k q) (hf : f x ∈ D.blockArea) :
    handlePlots k q s f x ↔ D.tracePlots s (P.block ∘ f) x := by
  refine ⟨fun h => Or.inr (Or.inr (Or.inr ⟨f,hf,h,EventuallyEq.rfl⟩)),?_⟩
  rintro (⟨g,h,e⟩|⟨g,h,e⟩|⟨g,hg,h,e⟩|⟨g,hg,h,e⟩)
  · exact (H.blockCorner f g hf e).mpr h
  · exact (H.blockStrip f g hf e).mpr h
  · exact (hf.1 ⟨g x,e.eq_of_nhds.symm⟩).elim
  · exact ambientReflect P.right.injective e h

theorem atlasOfTests (H : SideTests D)
    (cov : TestedCover (d+1) D.tracePlots (range P.bottom ∪ P.outgoing)) :
    Nonempty (Atlas D) := by
  let _ := P.sep
  let _ := P.count
  obtain ⟨S,hb,hs⟩ := cov.build
  refine ⟨S,hb,?_,?_,?_,?_⟩
  · intro z n s f x _
    exact (H.patch f).trans (hs _ _ _).symm
  · intro z n s f x _
    exact (H.band f).trans (hs _ _ _).symm
  · intro z hz hw n s f x e
    exact (H.old f (e.symm ▸ D.old_mem hz hw)).trans (hs _ _ _).symm
  · intro z hz hw n s f x e
    exact (H.block f (e.symm ▸ D.block_mem hz hw)).trans (hs _ _ _).symm

end Descent

section Radius
variable {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma germChange {f g : s → E} (e : f =ᶠ[𝓝 x] g) (h : Good x f) : Good x g := by
  obtain ⟨U,ho,hx,b,hb,he⟩ := h
  exact ⟨U,ho,hx,b,hb,he.trans e⟩

lemma germPair {f : s → E} {g : s → F} (hf : Good x f) (hg : Good x g) :
    Good x (fun y => (f y,g y)) := by
  obtain ⟨U,ho,hx,b,hb,he⟩ := hf
  obtain ⟨V,hv,hy,c,hc,hh⟩ := hg
  exact ⟨U ∩ V,ho.inter hv,⟨hx,hy⟩,fun t => (b t,c t),
    (hb.mono inter_subset_left).prodMk (hc.mono inter_subset_right),
    (he.and hh).mono fun _ h => Prod.ext h.1 h.2⟩

lemma germMap {f : s → E} (h : Good x f) (g : E → F) (hg : ContDiff ℝ ∞ g) :
    Good x (fun y => g (f y)) := smoothSubstitution (i := id) h hg

lemma germPolar (u : s → HandleData.Sphere k) (r : s → ℝ) (hr : ∀ y, 0 < r y) :
    Good x (fun y => r y • (u y).val) ↔
      Good x (fun y => (u y).val) ∧ Good x r := by
  constructor
  · rintro ⟨U,ho,hx,b,hb,he⟩
    have hn : b x.val ≠ 0 := by
      rw [show b x.val = r x • (u x).val from he.eq_of_nhds]
      exact norm_pos_iff.mp (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr x),(u x).property,mul_one]; exact hr x)
    let W := {v : V k | v ≠ 0}
    have hw : IsOpen W := isOpen_ne_fun continuous_id continuous_const
    let S := U ∩ b ⁻¹' W
    have hs : IsOpen S := hb.continuousOn.isOpen_inter_preimage ho hw
    have hz : x.val ∈ S := ⟨hx,hn⟩
    have hc := hb.mono (show S ⊆ U from inter_subset_left)
    have hd := hc.norm ℝ fun _ h => h.2
    have pos : ∀ᶠ y in 𝓝 x, 0 < r y := by
      exact Eventually.of_forall (fun y => hr y)
    have eq : ∀ᶠ y in 𝓝 x, ‖b y.val‖ = r y := by
      filter_upwards [he,pos] with y hy h
      rw [show b y.val = r y • (u y).val from hy,norm_smul,Real.norm_eq_abs,abs_of_pos h,
        (u y).property,mul_one]
    refine ⟨⟨S,hs,hz,fun t => ‖b t‖⁻¹ • b t,
      (hd.inv fun _ h => norm_ne_zero_iff.mpr h.2).smul hc,?_⟩,⟨S,hs,hz,_,hd,eq⟩⟩
    filter_upwards [he,eq,pos] with y hy ey h
    exact (congrArg₂ (fun a : ℝ => fun v : V k => a⁻¹ • v) ey hy).trans
      (inv_smul_smul₀ h.ne' _)
  · rintro ⟨hu,hv⟩
    exact germMap (germPair hv hu) (fun p => p.1 • p.2) (by fun_prop)

lemma germFst {f : s → E × F} (h : Good x f) : Good x (fun y => (f y).1) :=
  germMap h Prod.fst contDiff_fst
lemma germSnd {f : s → E × F} (h : Good x f) : Good x (fun y => (f y).2) :=
  germMap h Prod.snd contDiff_snd

theorem stripDetector (g : s → D.Strip) :
    D.stripPlots s g x ↔ Good x (D.detector ∘ D.band ∘ g) := by
  have hp := germPolar (x := x) (fun y => (g y).1.val.1) (fun y => 1+(g y).2.val)
    (fun y => by linarith [(g y).2.property.1,D.small])
  simp only [Function.comp_def,detectBand]
  change Good x (D.bandCoords ∘ g) ↔ _
  constructor
  · intro h
    exact germPair (hp.mpr ⟨germFst h,germMap (germSnd (germSnd h)) (1+·) (by fun_prop)⟩)
      (germFst (germSnd h))
  · intro h
    have ha := hp.mp (germFst h)
    have ht := germMap ha.2 (fun z => z - 1) (by fun_prop)
    simp only [add_sub_cancel_left] at ht
    exact germPair ha.1 (germPair (germSnd h) ht)


lemma germContinuous {f : s → E} (h : Good x f) : ContinuousAt f x := by
  obtain ⟨U,ho,hx,b,hb,he⟩ := h
  exact (((hb.contDiffAt (ho.mem_nhds hx)).continuousAt.comp continuousAt_subtype_val).congr he)

lemma patchContinuous (g : s → D.Patch) (h : D.cornerPlots s g x) : ContinuousAt g x := by
  change Good x (D.patchCoords ∘ g) at h
  exact ((IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst h))).prodMk_nhds
    (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst (germSnd h))))).prodMk_nhds
    (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germSnd (germSnd h))))

lemma patchDetector (g : s → D.Patch)
    (hw : ∀ᶠ y in 𝓝 x, D.chart (g y) ∉ D.protectedRegion) :
    D.cornerPlots s g x ↔ Good x (D.detector ∘ D.chart ∘ g) := by
  let b := fun y => ((1+(g y).2.val.1) • (g y).1.1.val,(1-(g y).2.val.2) • (g y).1.2.val)
  have eq : D.detector ∘ D.chart ∘ g =ᶠ[𝓝 x] b := by
    filter_upwards [hw] with y hy
    let t := D.change.symm (g y).2
    have ht : t.val ∉ square (D.s/2) := fun h =>
      hy ⟨((g y).1,t),⟨mem_univ _,h.1.le,h.2.le⟩,rfl⟩
    have e := (D.fixed t ht).symm
    rw [show D.change t = (g y).2 from D.change.apply_symm_apply _] at e
    change D.detector (D.j ((g y).1,t)) = _
    rw [D.detectAngle,e]
  have hp := germPolar (x := x) (fun y => (g y).1.1) (fun y => 1+(g y).2.val.1)
    (fun y => by linarith [(abs_lt.mp (g y).2.property.1.1).1,D.small])
  have hq := germPolar (x := x) (fun y => (g y).1.2) (fun y => 1-(g y).2.val.2)
    (fun y => sub_pos.mpr ((abs_lt.mp (g y).2.property.1.2).2.trans D.small))
  change Good x (D.patchCoords ∘ g) ↔ _
  constructor
  · intro h
    have hc := germSnd (germSnd h)
    apply germChange eq.symm
    exact germPair (hp.mpr ⟨germFst h,germMap (germFst hc) (1+·) (by fun_prop)⟩)
      (hq.mpr ⟨germFst (germSnd h),germMap (germSnd hc) (1-·) (by fun_prop)⟩)
  · intro h
    have hb := germChange eq h
    have hu := hp.mp (germFst hb)
    have hv := hq.mp (germSnd hb)
    have hr := germMap hu.2 (fun z => z-1) (by fun_prop)
    have ht := germMap hv.2 (1-·) (by fun_prop)
    simp only [add_sub_cancel_left] at hr
    simp only [sub_sub_cancel] at ht
    exact germPair hu.1 (germPair hv.1 (germPair hr ht))

lemma blockDetector (f : s → Handle k q) :
    handlePlots k q s f x ↔ Good x (D.detector ∘ P.block ∘ f) := by
  simp only [Function.comp_def,detectBlock]
  rfl

open RimData

lemma oldDetector (f : s → L.X × unitInterval)
    (hf : ∀ᶠ y in 𝓝 x, (f y).1 ∈ range D.b) :
    cyl L s f x ↔ Good x (D.detector ∘ P.old ∘ f) := by
  classical
  obtain ⟨w,_⟩ := hf.self_of_nhds
  let z : s → Wide k q D.R := fun y =>
    if h : (f y).1 ∈ range D.b then h.choose else w
  have eq : D.b ∘ z =ᶠ[𝓝 x] Prod.fst ∘ f := by
    filter_upwards [hf] with y hy
    simp only [Function.comp_apply,z,dite_eq_left hy,hy.choose_spec]
  have he : D.detector ∘ P.old ∘ f =ᶠ[𝓝 x]
      fun y => ((2-(f y).2.val) • (z y).1.val,(z y).2.val) := by
    filter_upwards [eq] with y hy
    change D.b (z y) = (f y).1 at hy
    simp only [Function.comp_apply,D.detectOld,readOld,← hy,D.readBase_eq]
  have hp := germPolar (x := x) (fun y => (z y).1) (fun y => 2-(f y).2.val)
    (fun y => by linarith [(f y).2.property.2])
  have hl : Good x (fun y => ((z y).1.val,(z y).2.val)) ↔
      charts L.smooth s (Prod.fst ∘ f) x :=
    (D.full.2 (z x) m s z x rfl).trans (DGlue.chartsCongr L.smooth eq)
  constructor
  · rintro ⟨h,h'⟩
    have hv := hl.mpr h
    apply germChange he.symm
    exact germPair (hp.mpr ⟨germFst hv,germMap (f := fun y => (f y).2.val) h' (2-·)
      (by fun_prop)⟩) (germSnd hv)
  · intro h
    have hb := germChange he h
    have hu := hp.mp (germFst hb)
    have hr := germMap hu.2 (2-·) (by fun_prop)
    simp only [sub_sub_cancel] at hr
    exact ⟨hl.mp (germPair hu.1 (germSnd hb)),hr⟩
end Radius

section SideOverlap

lemma baseFromMeet {p : L.X × unitInterval} {w : Handle k q}
    (e : P.old p = P.block w) : p.1 ∈ range D.b := by
  obtain ⟨z,rfl,_⟩ := (P.meet p w).mp e
  exact ⟨_,D.agrees z⟩

lemma baseFromChart {p : L.X × unitInterval} (w : D.Patch)
    (e : P.old p = D.chart w) : p.1 ∈ range D.b := by
  let t := D.change.symm w.2
  change P.old p = D.j (w.1,t) at e
  by_cases h : 0 ≤ t.val.1
  · let u : leftHalf D.r := ⟨t.val,t.property.1,h⟩
    rw [show t = il u from rfl,D.old (w.1,u)] at e
    rw [P.left.injective e]
    exact ⟨stripPoint D.small D.bound (w.1,u),rfl⟩
  · let u : quadrant D.r := ⟨t.val,t.property.1,(lt_of_not_ge h).le,t.property.2.resolve_left h⟩
    rw [show t = ir u from rfl,D.block (w.1,u)] at e
    exact D.baseFromMeet e

lemma baseFromBand {p : L.X × unitInterval} (w : D.Strip)
    (e : P.old p = D.band w) : p.1 ∈ range D.b := by
  obtain ⟨z,t⟩ := w
  rcases le_total 0 t.val with h|h
  · let u : Half D.r := ⟨t.val,h,t.property.2⟩
    rw [show t = plus u from rfl,D.plusEq (z,u)] at e
    rw [P.left.injective e]
    exact ⟨_,D.agrees z.val⟩
  · let u : Half D.r := ⟨-t.val,neg_nonneg.mpr h,by simpa using neg_lt_neg t.property.1⟩
    rw [show t = minus u from Subtype.ext (neg_neg _).symm,D.minusEq (z,u)] at e
    exact D.baseFromMeet e

variable {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}

lemma detectorCongr {f g : s → P.Z} (e : f =ᶠ[𝓝 x] g) :
    Good x (D.detector ∘ f) ↔ Good x (D.detector ∘ g) :=
  ⟨germChange (e.fun_comp D.detector),germChange (e.symm.fun_comp D.detector)⟩

lemma compareCorner {Q : Prop} {f : s → P.Z} {g : s → D.Patch}
    (e : f =ᶠ[𝓝 x] D.chart ∘ g) (hx : f x ∉ D.protectedRegion)
    (hc : Q → ContinuousAt f x) (ht : Q ↔ Good x (D.detector ∘ f)) :
    Q ↔ D.cornerPlots s g x := by
  by_cases h : Q ∨ D.cornerPlots s g x
  · have hcont : ContinuousAt (D.chart ∘ g) x := by
      rcases h with h|h
      · exact (hc h).congr e
      · exact D.chartEmbedding.continuous.continuousAt.comp (D.patchContinuous g h)
    have hz : (D.chart ∘ g) x ∉ D.protectedRegion := e.eq_of_nhds ▸ hx
    exact ht.trans ((D.detectorCongr e).trans (D.patchDetector g
      (hcont.eventually (D.protected_closed.isOpen_compl.eventually_mem hz))).symm)
  exact iff_of_false (fun hq => h (.inl hq)) (fun hg => h (.inr hg))

theorem sideTests : SideTests D where
  oldCorner := by
    intro m s x f g hf e
    apply D.compareCorner e hf.2 _ (D.oldDetector f (e.mono fun y h => D.baseFromChart (g y) h))
    intro h
    have ht : ContinuousAt (Prod.snd ∘ f) x :=
      IsInducing.subtypeVal.continuousAt_iff.mpr
        (germContinuous (f := fun y => (f y).2.val) h.2)
    exact P.left.continuous.continuousAt.comp (h.1.1.prodMk_nhds ht)
  oldStrip := by
    intro m s x f g _ e
    exact (D.oldDetector f (e.mono fun y h => D.baseFromBand (g y) h)).trans
      ((D.detectorCongr e).trans (D.stripDetector g).symm)
  blockCorner := by
    intro m s x f g hf e
    apply D.compareCorner e hf.2 _ (D.blockDetector f)
    intro h
    change Good x (fun y => ((f y).1.val,(f y).2.val)) at h
    exact P.right.continuous.continuousAt.comp
      ((IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst h))).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germSnd h))))
  blockStrip := by
    intro m s x f g _ e
    exact (D.blockDetector f).trans ((D.detectorCongr e).trans (D.stripDetector g).symm)
end SideOverlap

section LocalCharts
variable {X : Type v} [TopologicalSpace X] {n : ℕ}
  {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}

def MarkedAt (n : ℕ) (Q : Plots X) (B : Set X) (z : X) : Prop :=
  ∃ c : ModelData.ModelChart n .halfSpace X, z ∈ c.source ∧ DGlue.Tests Q c ∧
    ∀ y ∈ c.source, y ∈ B ↔ (c y).val ∈ BoundaryData.modelFace n .halfSpace

lemma traceCongr {f g : s → P.Z} (e : f =ᶠ[𝓝 x] g) (h : D.tracePlots s f x) :
    D.tracePlots s g x := by
  rcases h with ⟨p,hp,ep⟩|⟨p,hp,ep⟩|⟨p,hu,hp,ep⟩|⟨p,hu,hp,ep⟩
  · exact .inl ⟨p,hp,e.symm.trans ep⟩
  · exact .inr (.inl ⟨p,hp,e.symm.trans ep⟩)
  · exact .inr (.inr (.inl ⟨p,hu,hp,e.symm.trans ep⟩))
  · exact .inr (.inr (.inr ⟨p,hu,hp,e.symm.trans ep⟩))

lemma traceContinuous {f : s → P.Z} (h : D.tracePlots s f x) : ContinuousAt f x := by
  rcases h with ⟨p,hp,ep⟩|⟨p,hp,ep⟩|⟨p,_,hp,ep⟩|⟨p,_,hp,ep⟩
  · exact (D.chartEmbedding.continuous.continuousAt.comp (D.patchContinuous p hp)).congr ep.symm
  · change Good x (D.bandCoords ∘ p) at hp
    have hc : ContinuousAt p x :=
      (IsInducing.subtypeVal.continuousAt_iff.mpr
        ((IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst hp))).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst (germSnd hp)))))).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germSnd (germSnd hp))))
    exact (D.bandOpen.continuous.continuousAt.comp hc).congr ep.symm
  · have ht : ContinuousAt (Prod.snd ∘ p) x :=
      IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (f := fun y => (p y).2.val) hp.2)
    exact (P.left.continuous.continuousAt.comp (hp.1.1.prodMk_nhds ht)).congr ep.symm
  · change Good x (fun y => ((p y).1.val,(p y).2.val)) at hp
    have hc : ContinuousAt p x :=
      (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst hp))).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germSnd hp)))
    exact (P.right.continuous.continuousAt.comp hc).congr ep.symm

lemma transportMarked {Q : Plots X} {B : Set P.Z} {i : X → P.Z} (hi : IsEmbedding i)
    {U : Set X} (hu : IsOpen (i '' U))
    (he : ∀ {m} {s : Set (ModelData.Euclidean m)} (g : s → X) {x : s}, g x ∈ U →
      (Q s g x ↔ D.tracePlots s (i ∘ g) x))
    {z : X} (hz : z ∈ U) (hm : MarkedAt n Q (i ⁻¹' B) z) :
    MarkedAt n D.tracePlots B (i z) := by
  let _ : Nonempty X := ⟨z⟩
  have ho : IsOpen U := by simpa [Set.preimage_image_eq _ hi.injective] using hu.preimage hi.continuous
  have hop : IsOpenEmbedding (U.domRestrict i) :=
    ⟨hi.comp IsEmbedding.subtypeVal,by rwa [Set.range_domRestrict]⟩
  let e : OpenPartialHomeomorph X P.Z := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.injective.injOn.toPartialEquiv i U) hi.continuous.continuousOn hop.isOpenMap ho
  obtain ⟨c,hc,ht,hb⟩ := hm
  have hz' : z ∈ e.source := hz
  refine ⟨e.symm.trans c,⟨e.map_source hz',?_⟩,?_,?_⟩
  · change e.symm (e z) ∈ c.source
    rwa [e.left_inv hz']
  · intro l s f x h
    have hs : f x ∈ e.target := h.1
    have hg : e.symm (f x) ∈ c.source := h.2
    have eq (hf : ContinuousAt f x) : f =ᶠ[𝓝 x] i ∘ e.symm ∘ f :=
      (hf.eventually (e.open_target.eventually_mem hs)).mono fun _ hy => (e.right_inv hy).symm
    have hiff := he (e.symm ∘ f) (x := x) (e.map_target hs)
    constructor
    · intro hq
      have hf := D.traceContinuous hq
      exact ⟨hf,((ht s _ x hg).mp (hiff.mpr (D.traceCongr (eq hf) hq))).2⟩
    · rintro ⟨hf,ha⟩
      exact D.traceCongr (eq hf).symm (hiff.mp ((ht s _ x hg).mpr
        ⟨(e.symm.continuousAt hs).comp hf,ha⟩))
  · intro y hy
    have heq : i (e.symm y) = y := e.right_inv hy.1
    have h := hb (e.symm y) hy.2
    rwa [mem_preimage,heq] at h

lemma sidesOpen :
    IsOpen (P.old '' D.oldArea) ∧ IsOpen (P.block '' D.blockArea) := by
  let _ := P.sep
  let _ := L.closed.1
  have diskCompact (n : ℕ) : CompactSpace (Disk n) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.closedBall] using! isCompact_closedBall (0 : V n) 1)
  let _ := diskCompact k
  let _ := diskCompact q
  have all (y : P.Z) : y ∈ range P.old ∨ y ∈ range P.block := by
    obtain ⟨x|p,h⟩ := P.quotient.surjective y
    · exact .inl ⟨x,h⟩
    · exact .inr ⟨p,h⟩
  have ho : P.old '' D.oldArea = (range P.block ∪ D.protectedRegion)ᶜ := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact fun h => h.elim hz.1 hz.2
    · intro h
      obtain ⟨z,rfl⟩ := (all y).resolve_right (fun hy => h (.inl hy))
      exact ⟨z,⟨fun hy => h (.inl hy),fun hy => h (.inr hy)⟩,rfl⟩
  have hb : P.block '' D.blockArea = (range P.old ∪ D.protectedRegion)ᶜ := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact fun h => h.elim hz.1 hz.2
    · intro h
      obtain ⟨z,rfl⟩ := (all y).resolve_left (fun hy => h (.inl hy))
      exact ⟨z,⟨fun hy => h (.inl hy),fun hy => h (.inr hy)⟩,rfl⟩
  rw [ho,hb]
  exact ⟨((isCompact_range P.right.continuous).isClosed.union D.protected_closed).isOpen_compl,
    ((isCompact_range P.left.continuous).isClosed.union D.protected_closed).isOpen_compl⟩

def markedEnds (P : Joined (topFoot a)) : Set P.Z := range P.bottom ∪ P.outgoing

theorem atlasFromPieces
    (patch : TestedCover (d+1) D.cornerPlots (D.chart ⁻¹' markedEnds P))
    (band : TestedCover (d+1) D.stripPlots (D.band ⁻¹' markedEnds P))
    (old : ∀ z ∈ D.oldArea, MarkedAt (d+1) (cyl L) (P.old ⁻¹' markedEnds P) z)
    (block : ∀ z ∈ D.blockArea, MarkedAt (d+1) (handlePlots k q) (P.block ⁻¹' markedEnds P) z) :
    Nonempty (Atlas D) := by
  apply atlasOfTests D.sideTests
  intro y
  change MarkedAt (d+1) D.tracePlots (markedEnds P) y
  rcases D.cover y with ⟨z,rfl⟩|⟨z,rfl⟩|⟨⟨z,rfl⟩,hz⟩|⟨⟨z,rfl⟩,hz⟩
  · exact D.transportMarked (Q := D.cornerPlots) D.chartEmbedding.toIsEmbedding
      (D.chartEmbedding.isOpenMap _ isOpen_univ) (fun {_ _} g {_} _ => D.sideTests.patch g)
      (mem_univ z) (patch z)
  · exact D.transportMarked (Q := D.stripPlots) D.bandOpen.toIsEmbedding
      (D.bandOpen.isOpenMap _ isOpen_univ) (fun {_ _} g {_} _ => D.sideTests.band g)
      (mem_univ z) (band z)
  · exact D.transportMarked (Q := cyl L) P.left D.sidesOpen.1 (fun {_ _} g {_} h => D.sideTests.old g h) hz (old z hz)
  · exact D.transportMarked (Q := handlePlots k q) P.right D.sidesOpen.2 (fun {_ _} g {_} h => D.sideTests.block g h) hz (block z hz)

open C3_1
open C3_1.Time

theorem atlasCylPlots {B : Base d L.X} {S : Bulk d L.X} (hc : Covers B S)
    (hB : IsDiffeomorphism L.smooth B id) {m : ℕ} (s : Set (ModelData.Euclidean m))
    (f : s → L.X × unitInterval) (x : s) :
    cyl L s f x ↔ charts S s f x := by
  obtain ⟨c,hc',b,hp⟩ := patches B (f x)
  have hx := ((patch_source _ _ _).mp hp).1
  have test : charts S s f x ↔ ContinuousAt f x ∧
      Good x (fun t => (Time.patch c b (f t)).val) := DGlue.testChart S (hc c hc' b) s f x hp
  have base : charts L.smooth s (Prod.fst ∘ f) x ↔ ContinuousAt (Prod.fst ∘ f) x ∧
      Good x (fun t => (c (f t).1).val) :=
    (DGlue.diffeoPlots hB (Prod.fst ∘ f) x).trans (DGlue.testChart B hc' s _ x hx)
  have time : Good x (fun t => (Time.patch c b (f t)).val (Fin.last d)) ↔
      Good x (fun t => (f t).2.val) := by
    simp only [Time.last]
    cases b
    · exact Iff.rfl
    · exact goodOneSub
  change charts L.smooth s (Prod.fst ∘ f) x ∧ Good x (fun t => (f t).2.val) ↔ _
  rw [test,base,goodPi,goodPi]
  constructor
  · rintro ⟨⟨hfst,h⟩,ht⟩
    have ct : ContinuousAt (Prod.snd ∘ f) x := by
      obtain ⟨V,hV,hv,g,hg,eg⟩ := ht
      exact IsInducing.subtypeVal.continuousAt_iff.mpr
        (((hg.contDiffAt (hV.mem_nhds hv)).continuousAt.comp continuous_subtype_val.continuousAt).congr eg)
    refine ⟨hfst.prodMk_nhds ct,fun i => Fin.lastCases (time.mpr ht) ?_ i⟩
    intro j
    simpa only [Time.first] using h j
  · rintro ⟨cf,h⟩
    exact ⟨⟨cf.fst,fun i => by simpa only [Time.first] using h i.castSucc⟩,
      time.mp (h (Fin.last d))⟩

lemma oldMarked (z : L.X × unitInterval) (hz : z ∈ D.oldArea) :
    MarkedAt (d+1) (cyl L) (P.old ⁻¹' markedEnds P) z := by
  obtain ⟨B,hf,hg⟩ := exists_boundaryless_euclidean_smoothManifold L.smooth L.closed.2
  obtain ⟨S,hc⟩ := covers_exists B
  have hd : IsDiffeomorphism L.smooth B id := ⟨hf,id,hg,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨c,hz',ht,hb,_⟩ := DGlue.standard S z
  have ho : IsOpen D.oldArea := by
    simpa [Set.preimage_image_eq _ P.left.injective] using D.sidesOpen.1.preimage P.left.continuous
  refine ⟨c.restrOpen _ ho,⟨hz',hz⟩,?_,?_⟩
  · intro m s f x h
    exact (atlasCylPlots hc hd s f x).trans (ht s f x h.1)
  · intro y hy
    refine Iff.trans ?_ (hb y hy.1)
    rw [Time.boundary_eq hc]
    change (P.old y ∈ range P.bottom ∨ P.old y ∈ P.outgoing) ↔ _
    rw [oldEnd]
    constructor
    · rintro (⟨x,h⟩|⟨h,_⟩)
      · exact .inl ⟨x,P.left.injective h⟩
      · exact .inr ⟨y.1,Prod.ext rfl h.symm⟩
    · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
      · exact .inl ⟨x,rfl⟩
      · refine .inr ⟨rfl,?_⟩
        rintro ⟨w,_,hw⟩
        exact hy.2.1 ⟨wall w,((P.meet _ _).mpr ⟨w,Prod.ext hw rfl,rfl⟩).symm⟩

lemma blockMarkedIff (p : Handle k q) :
    P.block p ∈ markedEnds P ↔ ‖p.2.val‖ = 1 := by
  refine (or_iff_right ?_).trans (blockEnd P p)
  rintro ⟨x,hx⟩
  obtain ⟨w,h,_⟩ := (P.meet _ _).mp hx
  exact one_ne_zero (congrArg Prod.snd h)

lemma patchMarkedIff (p : D.Patch) :
    D.chart p ∈ markedEnds P ↔ (flatten D.g p.2.val).2 = 0 := by
  refine (or_iff_right ?_).trans ((D.chart_end p).trans sub_eq_zero.symm)
  exact fun h => Set.disjoint_left.mp D.toCorner.bottom_away h ⟨(p.1,D.change.symm p.2),rfl⟩

lemma bandUnmarked (p : D.Strip) : D.band p ∉ markedEnds P := by
  obtain ⟨z,t⟩ := p
  have hn : ‖z.val.2.val‖ < 1 := insideSub (half_pos D.spos) z.property
  rcases le_total 0 t.val with h|h
  · let w : Half D.r := ⟨t.val,h,t.property.2⟩
    rw [show (z,t) = (z,plus w) from rfl,D.plusEq (z,w)]
    rintro (⟨x,hx⟩|ho)
    · have he : (0:ℝ) = 1-w.val := congrArg (fun y => y.2.val) (P.left.injective hx)
      linarith [w.property.2,D.small]
    · exact ((oldEnd P _).mp ho).2 ⟨z.val,hn,rfl⟩
  · let w : Half D.r := ⟨-t.val,neg_nonneg.mpr h,by simpa using neg_lt_neg t.property.1⟩
    have ht : t = minus w := Subtype.ext (neg_neg _).symm
    rw [ht,D.minusEq (z,w),blockMarkedIff]
    exact hn.ne
end LocalCharts
section Spheres
open scoped InnerProductSpace
set_option maxHeartbeats 800000
lemma sphereCoord (z : HandleData.Sphere k) :
    ∃ c : OpenPartialHomeomorph (HandleData.Sphere k) (V (k-1)), z ∈ c.source ∧
      ∀ {m} {s : Set (ModelData.Euclidean m)} (f : s → HandleData.Sphere k) (x : s),
        ContinuousAt f x → f x ∈ c.source →
        (Good x (fun y => (f y).val) ↔ Good x (fun y => c (f y))) := by
  have pos : 0 < k := by
    by_contra! h
    have he : z.val = 0 := by
      ext i
      exact absurd i.isLt (by omega)
    have hz : ‖z.val‖ = 1 := z.property
    simp [he] at hz
  let : Fact (Module.finrank ℝ (V k) = k-1+1) := ⟨by simp; omega⟩
  let e : HandleData.Sphere k ≃ₜ Metric.sphere (0 : V k) 1 :=
    Homeomorph.setCongr (by ext x; change ‖x‖ = 1 ↔ _; simp)
  let v := -(e z)
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    (k-1) (ne_zero_of_mem_unit_sphere v)).repr
  let c := e.toOpenPartialHomeomorph.trans (stereographic' (k-1) v)
  refine ⟨c,⟨mem_univ _,?_⟩,?_⟩
  · change e z ∈ (stereographic' (k-1) v).source
    rw [stereographic'_source]
    exact ne_neg_of_mem_unit_sphere ℝ (e z)
  intro m s f x hf hx
  constructor
  · rintro ⟨A,hA,ha,g,hg,eg⟩
    let W := {p : V k | innerSL ℝ v.val p ≠ 1}
    have hw : IsOpen W := isOpen_ne_fun (innerSL ℝ v.val).continuous continuous_const
    have hwx : g x.val ∈ W := by
      rw [show g x.val = (f x).val from eg.eq_of_nhds]
      have hn : e (f x) ∈ (stereographic' (k-1) v).source := hx.2
      rw [stereographic'_source] at hn
      exact fun h => hn (sphere_ext_iff v (e (f x)) |>.mpr h).symm
    have hn := (hg.continuousOn.continuousAt (hA.mem_nhds ha)).preimage_mem_nhds (hw.mem_nhds hwx)
    obtain ⟨B,hB,ho,hb⟩ := mem_nhds_iff.mp hn
    refine ⟨B ∩ A,ho.inter hA,⟨hb,ha⟩,_,U.contDiff.comp_contDiffOn
      (contDiffOn_stereoToFun.comp (hg.mono inter_subset_right) (fun _ h => hB h.1)),?_⟩
    exact eg.mono fun _ h => congrArg (fun p => U (stereoToFun v.val p)) h
  · intro h
    have hg := germMap h _ (((contDiff_stereoInvFunAux (v := v.val) (m := ∞)).comp
      (ℝ ∙ v.val)ᗮ.subtypeL.contDiff).comp U.symm.contDiff)
    apply germChange _ hg
    filter_upwards [hf.eventually (c.open_source.eventually_mem hx)] with y hy
    exact congrArg Subtype.val (c.left_inv hy)
end Spheres
section Models
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : Plots X} {B : Set X} {z : X}
abbrev Ray := ↥(Ici (0:ℝ))

omit [FiniteDimensional ℝ E] in
lemma linearGood {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {m} {s : Set (ModelData.Euclidean m)} {x : s} (f : s → E) :
    Good x (fun y => e (f y)) ↔ Good x f := by
  refine ⟨fun h => ?_,fun h => germMap h e e.contDiff⟩
  simpa only [e.symm_apply_apply] using germMap h e.symm e.symm.contDiff

lemma interiorMarked (c : OpenPartialHomeomorph X E) (hz : z ∈ c.source)
    (dim : Module.finrank ℝ E = d+1)
    (test : ∀ {m} (s : Set (ModelData.Euclidean m)) (f : s → X) (x : s), f x ∈ c.source →
      (Q s f x ↔ ContinuousAt f x ∧ Good x (fun y => c (f y))))
    (mark : ∀ y ∈ c.source, y ∉ B) : MarkedAt (d+1) Q B z := by
  let e : E ≃L[ℝ] ModelData.Euclidean (d+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using dim)
  have ht : DGlue.EuclideanTests Q (c.trans e.toHomeomorph.toOpenPartialHomeomorph) := by
    intro m s f x h
    exact (test s f x h.1).trans (and_congr_right fun _ => (linearGood e _).symm)
  obtain ⟨a,ha,t,hs,hn,_⟩ := DGlue.toHalf ht (x := z) ⟨hz,mem_univ _⟩
  exact ⟨a,ha,t,fun y hy => iff_of_false (mark y (hs hy).1) (hn y hy)⟩

lemma faceMarked (c : OpenPartialHomeomorph X (E × Ray)) (hz : z ∈ c.source)
    (dim : Module.finrank ℝ E = d)
    (test : ∀ {m} (s : Set (ModelData.Euclidean m)) (f : s → X) (x : s), f x ∈ c.source →
      (Q s f x ↔ ContinuousAt f x ∧ Good x (fun y => ((c (f y)).1,(c (f y)).2.val))))
    (mark : ∀ y ∈ c.source, y ∈ B ↔ (c y).2.val = 0) : MarkedAt (d+1) Q B z := by
  let e : E ≃L[ℝ] ModelData.Euclidean d := ContinuousLinearEquiv.ofFinrankEq (by simpa using dim)
  let t : ℝ ≃ₗ[ℝ] ModelData.Euclidean 1 :=
    { toFun := fun r _ => r
      invFun := fun v => v 0
      left_inv := fun _ => rfl
      right_inv := fun v => funext fun i => congrArg v (Subsingleton.elim _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let H := (e.prodCongr t.toContinuousLinearEquiv).trans (appendCoordinates d 1)
  have last (p : E × ℝ) : H p (Fin.last d) = p.2 :=
    appendCoordinates_natAdd d 1 (e p.1,t p.2) (Fin.last 0)
  let M := ModelData.modelSet (d+1) .halfSpace
  have nn (y : M) : 0 ≤ (H.symm y.val).2 := by
    rw [← last,H.apply_symm_apply]
    exact y.property
  let h : E × Ray ≃ₜ M :=
    { toFun := fun p => ⟨H (p.1,p.2.val),show 0 ≤ H (p.1,p.2.val) (Fin.last d) by
        rw [last]; exact p.2.property⟩
      invFun := fun y => ((H.symm y.val).1,⟨_,nn y⟩)
      left_inv := fun p => by simp
      right_inv := fun y => Subtype.ext (H.apply_symm_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨c.trans h.toOpenPartialHomeomorph,⟨hz,mem_univ _⟩,?_,?_⟩
  · intro m s f x hx
    exact (test s f x hx.1).trans (and_congr_right fun _ => (linearGood H _).symm)
  · intro y hy
    exact (mark y hy.1).trans (congrArg (· = 0) (last ((c y).1,(c y).2.val)).symm).to_iff
end Models
open private openInverse from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
set_option maxHeartbeats 900000

lemma positiveDim (z : HandleData.Sphere k) : 0 < k := by
  by_contra! h
  have he : z.val = 0 := by
    ext i
    exact absurd i.isLt (by omega)
  have hz : ‖z.val‖ = 1 := z.property
  simp [he] at hz

def graphCoords (p : rounded D.g D.r) : ℝ × Ray :=
  ((D.flattenHomeo p.val).1,⟨_,((D.flat_domain _).mp p.property).2⟩)

lemma graphOpen : IsOpenEmbedding D.graphCoords := by
  let i : ℝ × Ray → Plane := fun p => (p.1,p.2.val)
  let f := D.flattenHomeo.symm ∘ i
  have cf : Continuous f := D.flattenHomeo.symm.continuous.comp (by unfold i; fun_prop)
  have ho : IsOpen (square D.r) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  have eq (p : rounded D.g D.r) : f (D.graphCoords p) = p.val :=
    D.flattenHomeo.symm_apply_apply _
  let g : (f ⁻¹' square D.r) → rounded D.g D.r := fun y =>
    ⟨f y.val,(D.flat_domain _).mpr ⟨y.property,by
      simp only [f,Function.comp_apply,Homeomorph.apply_symm_apply]
      exact y.val.2.property⟩⟩
  refine openInverse (by have := D.smooth.continuous; unfold graphCoords; fun_prop) (ho.preimage cf)
    (fun p => show f _ ∈ square _ by rw [eq]; exact p.property.1)
    g ((cf.comp continuous_subtype_val).subtype_mk _) (fun p => Subtype.ext (eq p)) ?_
  intro y
  have e : D.flattenHomeo (g y).val = i y.val := D.flattenHomeo.apply_symm_apply _
  exact Prod.ext (congrArg (fun p : Plane => p.1) e) (Subtype.ext (congrArg (fun p : Plane => p.2) e))

lemma patchCover : TestedCover (d+1) D.cornerPlots (D.chart ⁻¹' markedEnds P) := by
  intro z
  obtain ⟨c,hc,tc⟩ := sphereCoord z.1.1
  obtain ⟨b,hb,tb⟩ := sphereCoord z.1.2
  let : Nonempty (rounded D.g D.r) := ⟨z.2⟩
  let e := D.graphOpen.toOpenPartialHomeomorph
  let w := ((c.prod b).prod e).trans
    (Homeomorph.prodAssoc (V (k-1) × V (q-1)) ℝ Ray).symm.toOpenPartialHomeomorph
  refine faceMarked (Q := D.cornerPlots) (B := D.chart ⁻¹' markedEnds P) (z := z)
    w ⟨⟨⟨hc,hb⟩,mem_univ _⟩,mem_univ _⟩ ?_ ?_ (fun y _ => D.patchMarkedIff y)
  · simp [Module.finrank_prod]
    have := a.dim
    have := positiveDim z.1.1
    have := positiveDim z.1.2
    omega
  intro m s f x hx
  refine Iff.trans (b := ContinuousAt f x ∧ D.cornerPlots s f x) ⟨fun h => ⟨D.patchContinuous f h,h⟩,And.right⟩ ?_
  refine and_congr_right fun hf => ?_
  refine (D.flat_test f).trans ?_
  change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,
    (flatten D.g (f y).2.val).1,(flatten D.g (f y).2.val).2)) ↔
    Good x (fun y => (((c (f y).1.1,b (f y).1.2),(flatten D.g (f y).2.val).1),
      (flatten D.g (f y).2.val).2))
  rw [goodPair,goodPair,goodPair,goodPair,goodPair,goodPair,
    tc (fun y => (f y).1.1) x hf.fst.fst hx.1.1.1,
    tb (fun y => (f y).1.2) x hf.fst.snd hx.1.1.2]
  tauto
lemma diskCoord (k : ℕ) :
    ∃ c : OpenPartialHomeomorph (Disk k) (V k), (∀ p, c p = p.val) ∧
      ∀ p, p ∈ c.source ↔ ‖p.val‖ < 1 := by
  let U : Set (Disk k) := {p | ‖p.val‖ < 1}
  let : Nonempty (Disk k) := ⟨⟨0,by simp⟩⟩
  have ho : IsOpen U := isOpen_lt continuous_subtype_val.norm continuous_const
  have he : IsOpenEmbedding (U.domRestrict (Subtype.val : Disk k → V k)) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
    rw [Set.range_domRestrict,show Subtype.val '' U = {x : V k | ‖x‖ < 1} from ?_]
    · exact isOpen_lt continuous_id.norm continuous_const
    ext x
    exact ⟨by rintro ⟨p,h,rfl⟩; exact h,fun h => ⟨⟨x,le_of_lt h⟩,h,rfl⟩⟩
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (Subtype.val_injective.injOn.toPartialEquiv Subtype.val U)
    continuous_subtype_val.continuousOn he.isOpenMap ho,fun _ => rfl,fun _ => Iff.rfl⟩

lemma bandCover : TestedCover (d+1) D.stripPlots (D.band ⁻¹' markedEnds P) := by
  intro z
  obtain ⟨c,hc,tc⟩ := sphereCoord z.1.val.1
  obtain ⟨b,eb,hb⟩ := diskCoord q
  let : Nonempty (inside k q (D.s/2)) := ⟨z.1⟩
  let : Nonempty (Both D.r) := ⟨z.2⟩
  let i := (insideOpen (k := k) (q := q) (D.s/2)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let t := (show IsOpen (Both D.r) from isOpen_Ioo).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let w := (i.trans (c.prod b)).prod t
  have hz : z ∈ w.source := ⟨⟨mem_univ _,hc,(hb _).mpr (insideSub (half_pos D.spos) z.1.property)⟩,mem_univ _⟩
  refine interiorMarked (Q := D.stripPlots) (B := D.band ⁻¹' markedEnds P) w hz ?_ ?_
    (fun y _ => D.bandUnmarked y)
  · simp [Module.finrank_prod]
    have := a.dim
    have := positiveDim z.1.val.1
    omega
  intro m s f x hx
  have ct (h : D.stripPlots s f x) : ContinuousAt f x :=
    D.bandOpen.toIsEmbedding.toIsInducing.continuousAt_iff.mpr
      (D.traceContinuous (f := D.band ∘ f) (Or.inr (Or.inl ⟨f,h,.rfl⟩)))
  refine Iff.trans (b := ContinuousAt f x ∧ D.stripPlots s f x) ⟨fun h => ⟨ct h,h⟩,And.right⟩ ?_
  refine and_congr_right fun hf => ?_
  change Good x (fun y => ((f y).1.val.1.val,(f y).1.val.2.val,(f y).2.val)) ↔
    Good x (fun y => ((c (f y).1.val.1,b (f y).1.val.2),(f y).2.val))
  simp only [eb,goodPair]
  rw [tc (fun y => (f y).1.val.1) x (continuous_subtype_val.continuousAt.comp hf.fst).fst hx.1.2.1]
  tauto

lemma radiusChart {r : ℝ} (hr : 0 < r) (hsml : r < 1) {p : Disk q} (hp : ‖p.val‖ = 1) :
    ∃ c : OpenPartialHomeomorph (Disk q) (V (q-1) × Ray), p ∈ c.source ∧
      (∀ y ∈ c.source, ‖y.val‖ = 1 ↔ (c y).2.val = 0) ∧
      ∀ {m} {s : Set (ModelData.Euclidean m)} (f : s → Disk q) (x : s),
        ContinuousAt f x → f x ∈ c.source →
        (Good x (fun y => (f y).val) ↔
          Good x (fun y => (c (f y)).1) ∧ Good x (fun y => (c (f y)).2.val)) := by
  let z : HandleData.Sphere q := ⟨p.val,hp⟩
  obtain ⟨b,hb,tb⟩ := sphereCoord z
  let t : Half r := ⟨0,le_rfl,hr⟩
  let : Nonempty (Half r) := ⟨t⟩
  let : Nonempty (HandleData.Sphere q) := ⟨z⟩
  let i : Half r → Ray := fun y => ⟨y.val,y.property.1⟩
  have hi : IsOpenEmbedding i := by
    let U : Set Ray := {v | v.val < r}
    have ho : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
    exact openInverse (by unfold i; fun_prop) ho (fun y => y.property.2)
      (fun y => ⟨y.val.val,y.val.property,y.property⟩)
      (by fun_prop) (fun _ => rfl) (fun _ => rfl)
  let e := (halfOpen (k := q) hsml).toOpenPartialHomeomorph
  have eq : e (z,t) = p := Subtype.ext (by
    change (1-(0:ℝ)) • p.val = p.val
    simp)
  have hs : (z,t) ∈ e.source := mem_univ _
  have he : e.symm p = (z,t) := by rw [← eq]; exact e.left_inv hs
  let c := e.symm.trans (b.prod hi.toOpenPartialHomeomorph)
  refine ⟨c,⟨by rw [← eq]; exact e.map_source hs,by
    change e.symm p ∈ (b.prod hi.toOpenPartialHomeomorph).source
    rw [he]
    exact ⟨hb,mem_univ _⟩⟩,?_,?_⟩
  · intro y hy
    have h : ‖y.val‖ = 1 - (e.symm y).2.val :=
      (congrArg (fun p => ‖p.val‖) (e.right_inv hy.1)).symm.trans (norm_polar (halfBound hsml) (e.symm y))
    change ‖y.val‖ = 1 ↔ (e.symm y).2.val = 0
    rw [h]
    constructor <;> intro h' <;> linarith
  intro m s f x hf hx
  have h := goodPolar (x := x) (halfBound hsml) (e.symm ∘ f)
  have hg : (fun y => (f y).val) =ᶠ[𝓝 x] fun y => (e (e.symm (f y))).val :=
    (hf.eventually (e.open_target.eventually_mem hx.1)).mono fun _ hy =>
      congrArg Subtype.val (e.right_inv hy).symm
  exact (Iff.intro (germChange hg) (germChange hg.symm)).trans
    (h.trans (and_congr (tb (fun y => (e.symm (f y)).1) x ((e.symm.continuousAt hx.1).comp hf).fst hx.2.1) Iff.rfl))

lemma handleContinuous {m} {s : Set (ModelData.Euclidean m)} {f : s → Handle k q} {x : s}
    (h : handlePlots k q s f x) : ContinuousAt f x := by
  change Good x (fun y => ((f y).1.val,(f y).2.val)) at h
  exact (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst h))).prodMk_nhds
    (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germSnd h)))

lemma blockCover (z : Handle k q) (hz : z ∈ D.blockArea) :
    MarkedAt (d+1) (handlePlots k q) (P.block ⁻¹' markedEnds P) z := by
  have hi : ‖z.1.val‖ < 1 := by
    refine lt_of_le_of_ne z.1.property fun he => ?_
    let w : Wall k q := (⟨z.1.val,he⟩,z.2)
    exact hz.1 ⟨topFoot a w,(P.meet _ _).mpr ⟨w,rfl,rfl⟩⟩
  obtain ⟨c,ec,hc⟩ := diskCoord k
  rcases lt_or_eq_of_le z.2.property with h|h
  · obtain ⟨b,eb,hb⟩ := diskCoord q
    refine interiorMarked (c.prod b) ⟨(hc _).mpr hi,(hb _).mpr h⟩ ?_ ?_ ?_
    · simpa [Module.finrank_prod] using a.dim
    · intro m s f x _
      change handlePlots k q s f x ↔ ContinuousAt f x ∧ Good x (fun y => (c (f y).1,b (f y).2))
      simp only [ec,eb]
      exact ⟨fun H => ⟨handleContinuous H,H⟩,And.right⟩
    · intro y hy
      exact fun H => ((hb _).mp hy.2).ne ((blockMarkedIff y).mp H)
  · obtain ⟨b,hb,mb,tb⟩ := radiusChart D.pos D.small h
    let w := (c.prod b).trans
      (Homeomorph.prodAssoc (V k) (V (q-1)) Ray).symm.toOpenPartialHomeomorph
    refine faceMarked w ⟨⟨(hc _).mpr hi,hb⟩,mem_univ _⟩ ?_ ?_ ?_
    · simp [Module.finrank_prod]
      have := positiveDim (k := q) ⟨z.2.val,h⟩
      have := a.dim
      omega
    · intro m s f x hx
      refine Iff.trans (b := ContinuousAt f x ∧ handlePlots k q s f x)
        ⟨fun H => ⟨handleContinuous H,H⟩,And.right⟩ ?_
      refine and_congr_right fun hf => ?_
      change Good x (fun y => ((f y).1.val,(f y).2.val)) ↔
        Good x (fun y => ((c (f y).1,(b (f y).2).1),(b (f y).2).2.val))
      simp only [ec,goodPair]
      rw [tb (fun y => (f y).2) x hf.snd hx.1.2,and_assoc]
    · intro y hy
      exact (blockMarkedIff y).trans (mb _ hy.1.2)

theorem atlas : Nonempty (Atlas D) :=
  D.atlasFromPieces D.patchCover D.bandCover D.oldMarked D.blockCover
end JointTopology.Surgery.TraceCharts.Prepared
