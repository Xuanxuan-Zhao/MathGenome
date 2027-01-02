import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleRimIsotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualSharpCollars

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology HandleData SurgeryData Set Topology Filter RelativeTrace.Sharp
open RelativeTrace.Sharp.Corner
open scoped unitInterval ContDiff
namespace RimComparison
attribute [local instance] Surgery.Radial.sphereCompact
variable {k q : ℕ} {r R : ℝ}

abbrev Thick (k q : ℕ) (R : ℝ) := Ann k q × Icc (-R) (0:ℝ)
abbrev Dom (k q : ℕ) (r : ℝ) := Domain k q (zone true r)
abbrev Neck (k q : ℕ) (r : ℝ) := Rim k q × Ico (0:ℝ) r
def nc (p : Neck k q r) := ((p.1.1.val,p.1.2.val),p.2.val)
def tc (p : Thick k q R) := (annCoord p.1,p.2.val)

def splitQ : Dom k q r ≃ₜ Neck k q r × Ioc (-r) (0:ℝ) where
  toFun p := ((p.1,⟨p.2.val.2,p.2.property.2.2,
    (abs_lt.mp p.2.property.1.2).2⟩),⟨p.2.val.1,(abs_lt.mp p.2.property.1.1).1,p.2.property.2.1⟩)
  invFun p := (p.1.1,⟨(p.2.val,p.1.2.val),by
    have a := p.2.property
    have b := p.1.2.property
    exact ⟨⟨by rw [abs_of_nonpos a.2]; linarith [a.1],by rw [abs_of_nonneg b.1]; exact b.2⟩,
      a.2,b.1⟩⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def extra (h : r ≤ R) (u : Ioc (-r) (0:ℝ)) : Icc (-R) (0:ℝ) :=
  ⟨u.val,(neg_le_neg h).trans u.property.1.le,u.property.2⟩

lemma extra_open (h : r ≤ R) : IsOpenEmbedding (extra h) := by
  refine ⟨IsEmbedding.of_comp (by unfold extra; fun_prop) continuous_subtype_val ?_,?_⟩
  · exact IsEmbedding.subtypeVal
  · have e : range (extra h) = {x | -r < x.val} := by
      ext x
      exact ⟨by rintro ⟨u,rfl⟩; exact u.property.1, fun hx => ⟨⟨_,hx,x.property.2⟩,rfl⟩⟩
    rw [e]
    exact isOpen_lt continuous_const continuous_subtype_val

def thicken (h : r ≤ R) (j : Neck k q r → Ann k q) : Dom k q r → Thick k q R :=
  Prod.map j (extra h) ∘ splitQ

lemma post {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {i : X → E}
    {m : ℕ} {S : Set (SmoothManifolds.Euclidean m)} {f : S → X} {x : S}
    (a : ambient i S f x) (g : E → F) (hg : ContDiff ℝ ∞ g) :
    ambient (g ∘ i) S f x :=
  Surgery.Radial.ambient_comp a isOpen_univ (mem_univ _) hg.contDiffOn

set_option maxHeartbeats 800000 in
lemma thick_open (h : r ≤ R) {j : Neck k q r → Ann k q}
    (hj : openProduct (ambient nc) (ambient annCoord) j) :
    openProduct (seamPlots k q _) (ambient tc) (thicken h j) := by
  refine ⟨(hj.1.prodMap (extra_open h)).comp splitQ.isOpenEmbedding,?_⟩
  intro z m S f x _
  let p := fun y => (splitQ (f y)).1
  have e := hj.2 _ m S p x rfl
  constructor
  · intro a
    have u : ambient nc S p x :=
      post a (fun w => ((w.1,w.2.1),w.2.2.2)) (by fun_prop)
    exact ambient_pair (e.mp u) (post a (fun w => w.2.2.1) (by fun_prop))
  · intro a
    have u : ambient annCoord S (j ∘ p) x := post a Prod.fst contDiff_fst
    exact post (ambient_pair (e.mpr u) (post a Prod.snd contDiff_snd))
      (fun w => (w.1.1.1,w.1.1.2,w.2,w.1.2)) (by fun_prop)

def standard (p : Neck k q 1) : Ann k q :=
  (p.1,⟨p.2.val,p.2.property.1,p.2.property.2.le⟩)

lemma standard_open : openProduct (ambient nc) (ambient annCoord) (@standard k q) := by
  refine ⟨⟨?_,?_⟩, fun _ _ _ _ _ _ => Iff.rfl⟩
  · have a : IsEmbedding (@nc k q 1) :=
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal
    exact IsEmbedding.of_comp (g := annCoord) (by unfold standard; fun_prop)
      (by unfold annCoord; fun_prop) a
  · have e : range (@standard k q) = {x | x.2.val < 1} := by
      ext x
      exact ⟨by rintro ⟨u,rfl⟩; exact u.2.property.2,
        fun hx => ⟨(x.1,⟨_,x.2.property.1,hx⟩),rfl⟩⟩
    rw [e]
    exact isOpen_lt (by fun_prop) continuous_const

lemma overlapThick (hr : 0 < r) (a : r ≤ R) (b : 1 ≤ R)
    {j : Neck k q r → Ann k q} (hj : openProduct (ambient nc) (ambient annCoord) j)
    (h0 : ∀ z, j (z,⟨0,le_rfl,hr⟩) = (z,0)) :
    Overlap (r := true) (ρ := r) («σ» := 1) (ambient tc)
      (thicken a j) (thicken b standard) := by
  refine ⟨hr,one_pos,thick_open a hj,thick_open b standard_open,fun z => Prod.ext (h0 z) rfl,
    1,one_pos,?_⟩
  intro w y _ e
  have u : w.2.val.1 = y.2.val.1 := congrArg (fun x => x.2.val) e
  refine ⟨fun h => u.symm.trans h,?_,fun _ _ => y.2.property.2.2⟩
  intro _ h
  have t : (splitQ w).1 = (w.1,⟨0,le_rfl,hr⟩) := Prod.ext rfl (Subtype.ext h)
  have v : j (splitQ w).1 = standard (splitQ y).1 := congrArg Prod.fst e
  rw [t,h0] at v
  exact congrArg (fun x => x.2.val) v.symm

variable {ε : ℝ}
def Rel (ε : ℝ) (f g : Dom k q r → Thick k q R) : Prop :=
  ∃ A : Change (ambient (@tc k q R)) (ambient (@tc k q R)),
    (∀ x, A.path 0 x = x) ∧
    (∀ t x, (A.path t x).2 = x.2) ∧
    (∀ t (x : Thick k q R), ε ≤ x.1.2.val → A.path t x = x) ∧
    (∀ t z (v : Icc (-R) (0:ℝ)), v.val = 0 → A.path t ((z,0),v) = ((z,0),v)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Dom k q r, w.2.val ∈ square δ → A.path 1 (f w) = g w

variable {f g l : Dom k q r → Thick k q R}

lemma Rel.symm (h : Rel ε f g) : Rel ε g f := by
  obtain ⟨A,a,b,c,d,δ,hδ,e⟩ := h
  refine ⟨A.symm,fun x => (A.path 0).symm_apply_eq.mpr (a x).symm,?_,
    fun t x h => (A.path t).symm_apply_eq.mpr (c t x h).symm,
    fun t z v h => (A.path t).symm_apply_eq.mpr (d t z v h).symm,
    δ,hδ,fun w hw => (A.path 1).symm_apply_eq.mpr (e w hw).symm⟩
  intro t x
  simpa only [Change.symm,Homeomorph.apply_symm_apply] using (b t ((A.path t).symm x)).symm

lemma Rel.trans (h : Rel ε f g) (i : Rel ε g l) : Rel ε f l := by
  obtain ⟨A,a,b,c,d,δ,hδ,e⟩ := h
  obtain ⟨B,u,v,w,y,η,hη,z⟩ := i
  refine ⟨A.trans B,fun x => (congrArg (B.path 0) (a x)).trans (u x),
    fun t x => (v t _).trans (b t x),
    fun t x h => (congrArg (B.path t) (c t x h)).trans (w t x h),
    fun t p q h => (congrArg (B.path t) (d t p q h)).trans (y t p q h),
    min δ η,lt_min hδ hη,?_⟩
  intro p hp
  rw [square_iff,lt_min_iff] at hp
  exact (congrArg (B.path 1) (e p ((square_iff _ _).mpr hp.1))).trans
    (z p ((square_iff _ _).mpr hp.2))

lemma propagateRel (F : ℝ → Dom k q r → Thick k q R)
    (step : ∀ s : I, ∀ᶠ t : I in 𝓝 s, Rel ε (F s.val) (F t.val)) :
    Rel ε (F 1) (F 0) := by
  let A := {s : I | Rel ε (F 1) (F s.val)}
  have ha : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun s hs =>
        (step s).mono fun _ ht h' => hs (Rel.trans h' ht.symm)
    · exact isOpen_iff_mem_nhds.mpr fun s hs =>
        (step s).mono fun _ ht => Rel.trans hs ht
  exact (show (0 : I) ∈ A from ha.eq_univ ⟨1,(step 1).self_of_nhds⟩ ▸ mem_univ _)

variable {j : Neck k q r → Ann k q} {a : r ≤ R} {b : 1 ≤ R}

lemma dummy (t : ℝ) (p : Dom k q r) :
    (motion (thicken a j) (thicken b standard) t p).2.val = p.2.val.1 := by
  unfold motion interpolate
  split
  · next h =>
      have e : h.choose.2.val.1 = p.2.val.1 := congrArg (fun x => x.2.val) h.choose_spec
      dsimp only
      split
      · change (blend t h.choose.2.val p.2.val).1 = _
        simp only [blend,Prod.fst_add,Prod.smul_fst,smul_eq_mul,e]
        ring
      · rfl
  · rfl

abbrev Good (a : r ≤ R) (b : 1 ≤ R) (j : Neck k q r → Ann k q) :=
  Overlap (r := true) (ρ := r) («σ» := 1) (ambient tc) (thicken a j) (thicken b standard)

lemma center_eq (H : Good a b j) (s : ℝ) (z : Rim k q) :
    motion (thicken a j) (thicken b standard) s (originPt true H.src z) =
      thicken b standard (originPt true H.tgt z) := by
  change interpolate _ s (thicken a j (originPt true H.src z)) z 0 = _
  rw [H.center]
  exact interpolate_fixed H.second.1.injective s z _

lemma tc_emb : IsEmbedding (@tc k q R) :=
  ((IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap
    IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal

set_option maxHeartbeats 1200000 in
lemma deformation (H : Good a b j) (he : 0 < ε) :
    Rel ε (motion (thicken a j) (thicken b standard) 1)
      (motion (thicken a j) (thicken b standard) 0) := by
  let F := motion (thicken a j) (thicken b standard)
  apply propagateRel F
  intro s
  obtain ⟨d,hd,inj,model⟩ := H.uniform s.property
  let U := {x : Thick k q R | x.1.2.val < ε}
  have o : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have near (z : Rim k q) : originPt true H.src z ∈ interior (F s.val ⁻¹' U) := by
    apply mem_interior_iff_mem_nhds.mpr
    change U ∈ map (F s.val) (𝓝 (originPt true H.src z))
    have h := (model (originPt true H.src z)
      (show (0 : Plane) ∈ square d by simp [square,hd])).choose_spec.slice H.second.1
    unfold F
    rw [h.1,center_eq H]
    exact o.mem_nhds he
  obtain ⟨c,hc,small⟩ := uniformSquare (zero_zone true H.src) isOpen_interior near
  let δ := min (min d c) (r/2)
  have pos : 0 < δ := lt_min (lt_min hd hc) (half_pos H.src)
  have sub (w : Dom k q r) (hw : w ∈ inner k q true r δ) :
      w.2.val ∈ square d ∧ w.2.val ∈ square c := by
    change w.2.val ∈ square (min (min d c) (r/2)) at hw
    simp only [square_iff,lt_min_iff] at hw ⊢
    exact hw.1
  have J : Strip (r := true) (ρ := r) («σ» := 1) (ambient tc)
      (thicken b standard) F s.val δ :=
    ⟨pos,lt_of_le_of_lt (min_le_right _ _) (half_lt_self H.src),H.second,
      inj.mono (fun w hw => (sub w hw).1),fun w hw => model w (sub w hw).1⟩
  let χ := cutoff pos
  have det : Detects (ambient (@tc k q R)) := fun h => ambient_cont tc_emb h
  have L := J.step χ (localAmbient _) det
  have hv : ContinuousAt (Subtype.val : I → ℝ) s := continuous_subtype_val.continuousAt
  filter_upwards [hv.eventually L.change] with t ht
  obtain ⟨A,hA⟩ := ht
  have h0 : stepTime s.val t.val 0 = s.val := by simp [stepTime]
  have h1 : stepTime s.val t.val 1 = t.val := by simp [stepTime]
  refine ⟨A,fun x => by rw [hA,h0,L.1],?_,?_,?_,δ/4,by positivity,?_⟩
  · intro u x
    rw [hA]
    by_cases hx : x ∈ F s.val '' inner k q true r δ
    · obtain ⟨p,hp,rfl⟩ := hx
      rw [J.eval χ _ _ hp]
      exact Subtype.ext ((dummy _ p).trans (dummy _ p).symm)
    · unfold extend
      rw [dite_eq_right hx]
  · intro u x hx
    have out : x ∉ F s.val '' inner k q true r δ := by
      rintro ⟨p,hp,rfl⟩
      exact (not_lt.mpr hx) (show p ∈ F s.val ⁻¹' U from interior_subset (small p (sub p hp).2))
    rw [hA]
    unfold extend
    rw [dite_eq_right out]
  · intro u z v hv
    let w := originPt true H.src z
    have eq (t : ℝ) : F t w = ((z,0),v) :=
      (center_eq H t z).trans (Prod.ext rfl (Subtype.ext hv.symm))
    have hw : w.2.val ∈ square (δ/4) := by
      change (0 : Plane) ∈ square (δ/4)
      simp [square,show 0 < δ/4 by positivity]
    rw [hA,← eq s.val,J.exact_near χ _ _ hw,eq,eq]
  · intro w hw
    rw [hA,h1]
    exact J.exact_near χ _ _ hw

def asIsotopy (P : PiecePath (ambient (@annCoord k q)))
    (fix : ∀ (t : I) z, P.path t.val (z,0) = (z,0)) : RimIsotopy k q where
  h t := P.path t.val
  start := P.start
  fixed := fix
  track := {
    toFun := fun p => (P.path p.2.val p.1,p.2)
    invFun := fun p => ((P.path p.2.val).symm p.1,p.2)
    left_inv := fun p => Prod.ext ((P.path p.2.val).symm_apply_apply _) rfl
    right_inv := fun p => Prod.ext ((P.path p.2.val).apply_symm_apply _) rfl
    continuous_toFun := (P.cont.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      continuous_fst)).prodMk continuous_snd
    continuous_invFun := (P.back.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      continuous_fst)).prodMk continuous_snd }
  track_eq _ := rfl
  smooth := by
    intro z m S v x _
    let τ := fun y => (v y).2.val
    let u := fun y => (v y).1
    constructor
    · intro h
      have t : ambient id S τ x := post h Prod.snd contDiff_snd
      have a : ambient annCoord S u x := post h Prod.fst contDiff_fst
      exact ambient_pair ((P.plots u τ x t).mp a) t
    · intro h
      have t : ambient id S τ x := post h Prod.snd contDiff_snd
      have a : ambient annCoord S (fun y => P.path (τ y) (u y)) x :=
        post h Prod.fst contDiff_fst
      exact ambient_pair ((P.plots u τ x t).mpr a) t

lemma restrictRel (h : Rel ε f g) (v : Icc (-R) (0:ℝ)) (hv : v.val = 0) :
    ∃ H : RimIsotopy k q, (∀ t (p : Ann k q), ε ≤ p.2.val → H.h t p = p) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ w : Dom k q r, w.2.val ∈ square δ → (f w).2 = v →
        H.h 1 (f w).1 = (g w).1 := by
  obtain ⟨A,start,pres,supp,fix,δ,hδ,eq⟩ := h
  let i := fun p : Ann k q => (p,v)
  have emb : IsEmbedding i := IsEmbedding.of_comp (g := Prod.fst)
    (continuous_id.prodMk continuous_const) continuous_fst IsEmbedding.id
  have sm : ∀ p, matchesAt (ambient annCoord) (ambient tc) i p := by
    intro p m S u x _
    constructor
    · exact fun a => post a (fun w => (w,v.val)) (by fun_prop)
    · exact fun a => post a Prod.fst contDiff_fst
  have keep (t : ℝ) (x : Thick k q R) : A.path t x ∈ range i ↔ x ∈ range i := by
    have m (y : Thick k q R) : y ∈ range i ↔ y.2 = v :=
      ⟨by rintro ⟨p,rfl⟩; rfl,fun e => ⟨y.1,Prod.ext rfl e.symm⟩⟩
    rw [m,m,pres]
  obtain ⟨P,hP⟩ := A.restrictPlots (ambient annCoord) emb emb sm sm keep (fun p => start _)
  have fixed (t : I) (z : Rim k q) : P.path t.val (z,0) = (z,0) :=
    emb.injective ((hP _ _).symm.trans (fix _ z v hv))
  refine ⟨asIsotopy P fixed,fun t p hp =>
    emb.injective ((hP t.val p).symm.trans (supp _ _ hp)),δ,hδ,?_⟩
  intro w hw ew
  have e : i (f w).1 = f w := Prod.ext rfl ew.symm
  exact congrArg Prod.fst ((hP 1 (f w).1).symm.trans
    ((congrArg (A.path 1) e).trans (eq w hw)))

end RimComparison

open RimComparison

set_option maxHeartbeats 800000 in
/-- Add an auxiliary negative coordinate to compare the two collars as quadrant
charts. The cut-off changes the interpolation time but leaves this coordinate
unchanged, so the resulting isotopy restricts to the original face. -/
theorem rim_isotopy {k q : ℕ} (_hk : 0 < k) (_hq : 0 < q) {r : ℝ} (hr : 0 < r)
    (j : Rim k q × Ico (0 : ℝ) r → Ann k q)
    (hj : openProduct (ambient (fun p => ((p.1.1.val, p.1.2.val), p.2.val)))
      (ambient annCoord) j)
    (h0 : ∀ z, j (z, ⟨0, le_rfl, hr⟩) = (z, 0))
    (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    ∃ H : RimIsotopy k q, (∀ t (p : Ann k q), ε ≤ p.2.val → H.h t p = p) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < min r ε ∧
        ∀ (z : Rim k q) (s : I) (u : Ico (0 : ℝ) r),
          s.val = u.val → s.val < δ → H.h 1 (z,s) = j (z,u) := by
  let R := max r 1
  have a : r ≤ R := le_max_left _ _
  have b : 1 ≤ R := le_max_right _ _
  have H := overlapThick hr a b hj h0
  let v : Icc (-R) (0:ℝ) := ⟨0,neg_nonpos.mpr (zero_le_one.trans b),le_rfl⟩
  obtain ⟨P,supp,d,hd,eq⟩ := restrictRel (deformation H he) v rfl
  have near (z : Rim k q) : originPt true H.src z ∈
      thicken a j ⁻¹' range (thicken b standard) :=
    ⟨_,(H.center z).symm⟩
  obtain ⟨c,hc,mem⟩ := uniformSquare (zero_zone true H.src)
    (H.second.1.isOpen_range.preimage H.first.1.continuous) near
  let m := min (min d c) (min r ε)
  have hm : 0 < m := lt_min (lt_min hd hc) (lt_min hr he)
  have lt : m/2 < min r ε := (half_lt_self hm).trans_le (min_le_right _ _)
  refine ⟨P,supp,m/2,half_pos hm,lt,?_⟩
  intro z s u e hs
  have small := lt_min_iff.mp (lt_min_iff.mp (show s.val < m from
    hs.trans (half_lt_self hm))).1
  have sq (l : ℝ) (hl : s.val < l) : ((0,s.val) : Plane) ∈ square l :=
    ⟨by simpa using s.property.1.trans_lt hl,by simpa [abs_of_nonneg s.property.1]⟩
  let w : Dom k q r := (z,⟨(0,s.val),sq r (hs.trans (lt_min_iff.mp lt).1),
    le_rfl,s.property.1⟩)
  have m1 : w.2.val ∈ zone true 1 :=
    ⟨sq 1 (hs.trans ((lt_min_iff.mp lt).2.trans he1)),le_rfl,s.property.1⟩
  have one : motion (thicken a j) (thicken b standard) 1 w = ((z,s),v) :=
    interpolate_one H.second.1.injective _ _ _ (mem w (sq c small.2)) m1
  have zero : motion (thicken a j) (thicken b standard) 0 w = thicken a j w :=
    interpolate_zero H.second.1.injective _ _ _
  have result := eq w (sq d small.1) (congrArg Prod.snd one)
  rw [one,zero] at result
  exact result.trans (congrArg j (Prod.ext rfl (Subtype.ext e)))

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
