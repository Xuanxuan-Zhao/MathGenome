import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFrameBoundary
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandPinch
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
namespace IndexGeometry.TOP08.BandPinch
open JointTopology.HandleData Geometry Surgery Set NormedSpace MeridianSpec BandPinchSpec
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Space} {q r : ℕ}

lemma unitNorm (X : S q) : ‖X.val‖ = 1 := mem_sphere_zero_iff_norm.mp X.property
lemma self (X : S q) : ⟪X.val,X.val⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq,unitNorm,one_pow]

lemma normCont {Z : Type} [TopologicalSpace Z] {g : Z → V (q+1)}
    (hg : Continuous g) (hn : ∀ t, g t ≠ 0) : Continuous (fun t => normalize (g t)) :=
  (hg.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hn t))).smul hg

lemma fixedNorm (x : S q) : normalize x.val = x.val :=
  normalize_eq_self_of_norm_eq_one (unitNorm x)

/-- Normalized interpolation stays defined when one path lies in a closed hemisphere and the other enters its interior at every interior time. -/
lemma hemisphere {x y : S q} (a b : Path x y) (e : V (q+1))
    (ha : ∀ t, 0 ≤ ⟪e,(a t).val⟫_ℝ)
    (hb : ∀ t : unitInterval, 0 < t.val → t.val < 1 → 0 < ⟪e,(b t).val⟫_ℝ) :
    a.Homotopic b := by
  let g := fun z : unitInterval × unitInterval =>
    (1-z.1.val) • (a z.2).val + z.1.val • (b z.2).val
  have eq (s t : unitInterval) (ht : a t = b t) : g (s,t) = (a t).val := by
    simp only [g,← ht,← add_smul,sub_add_cancel,one_smul]
  have hn (z) : g z ≠ 0 := by
    obtain ⟨s,t⟩ := z
    by_cases h : a t = b t
    · rw [eq s t h]; exact norm_ne_zero_iff.mp (by rw [unitNorm]; norm_num)
    have ht : 0 < t.val := t.property.1.lt_of_ne fun he =>
      h (by rw [show t = 0 from Subtype.ext he.symm,Path.source,Path.source])
    have ht' : t.val < 1 := t.property.2.lt_of_ne fun he =>
      h (by rw [show t = 1 from Subtype.ext he,Path.target,Path.target])
    rcases s.property.1.eq_or_lt with hs|hs
    · simp only [g,← hs,sub_zero,one_smul,zero_smul,add_zero]
      exact norm_ne_zero_iff.mp (by rw [unitNorm]; norm_num)
    intro he
    have hz := congrArg (fun w => ⟪e,w⟫_ℝ) he
    simp only [g,inner_add_right,real_inner_smul_right,inner_zero_right] at hz
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.property.2) (ha t))
      (mul_pos hs (hb t ht ht'))).ne' hz
  refine ⟨{ toFun := fun z => ⟨normalize (g z),mem_sphere_zero_iff_norm.mpr (norm_normalize (hn z))⟩
            continuous_toFun := (normCont (by unfold g; fun_prop) hn).subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t; exact Subtype.ext (by simp [g,fixedNorm])
  · intro t; exact Subtype.ext (by simp [g,fixedNorm])
  · intro s t ht
    have he : a t = b t := by rcases ht with rfl|ht <;> simp_all only [mem_singleton_iff,Path.source,Path.target]
    exact Subtype.ext ((congrArg NormedSpace.normalize (eq s t he)).trans (fixedNorm _))

lemma coreEmb (C : Datum M q r) : Topology.IsEmbedding (core C) :=
  C.embedding.comp (isEmbedding_prodMkLeft _)

lemma liftAlong (C : Datum M q r) {x y : S q} (a : Path x y) (e : V (q+1))
    (ha : ∀ t : unitInterval, 0 < t.val → t.val < 1 → 0 < ⟪e,(a t).val⟫_ℝ)
    (p : Path (core C x) (core C y))
    (hp : ∀ t, ∃ w : S q, p t = core C w ∧ 0 ≤ ⟪e,w.val⟫_ℝ) :
    p.Homotopic (along C a) := by
  choose w hw he using hp
  have hc := (coreEmb C).isInducing.continuous_iff.mpr
    (show Continuous (core C ∘ w) by rw [show core C ∘ w = p from (funext hw).symm]; exact p.continuous)
  let b : Path x y := ⟨⟨w,hc⟩,(coreEmb C).injective ((hw 0).symm.trans p.source),
    (coreEmb C).injective ((hw 1).symm.trans p.target)⟩
  rw [show p = along C b from Path.ext (funext hw)]
  exact (hemisphere b a e he ha).map ⟨core C,(coreEmb C).continuous⟩


variable {C B T : Datum M q r} {X Y u v : S q} {R : V (q+1) ≃ₗᵢ[ℝ] V (q+1)}
  {L : Path (core C u) (core T v)} {h : ℝ} {f : C(S q,M)}

/-- Read the boundary of the homotopy square along p. The first half follows the new core and the second half follows the center track. -/
lemma routeFromPath (H : C(unitInterval × S q,M)) (h0 : ∀ x, H (0,x) = core B x)
    (h1 : ∀ x, H (1,x) = f x) (hx : core B X = core C X)
    (hX : ∀ t, H (t,X) = core C X) (γ : Path (core C X) (core T Y))
    (p : Path X u) (a : Path (core C X) (core T Y)) (ha : ∀ t, a t = f (p t))
    (hag : a.Homotopic γ) (U : Set (S q)) (hu : u ∈ U)
    (G : Germs T) (z : S r) (d : Ioo (-G.width) G.width) (hd : 0 < d.val)
    (he : core B u = G.radial ((Y,z),d))
    (hw : ∃ W : Set (S q), IsOpen W ∧ Y ∈ W ∧
      (fun w => G.radial ((w,z),d)) '' W ⊆ core B '' U)
    (hr : ∀ t, (∃ b : Ioo (-G.width) G.width, b.val ∈ Icc 0 d.val ∧
      H (t,u) = G.radial ((Y,z),b)) ∨ ∃ b : D r, H (t,u) = T.a (Y,b)) :
    BandSpec.Route C B T X Y γ U := by
  let b := (along B p).cast hx.symm rfl
  let l : Path (core B u) (core T Y) :=
    ⟨⟨fun t => H (t,u),H.continuous.comp (continuous_id.prodMk continuous_const)⟩,h0 u,
      (h1 u).trans (by rw [← p.target,← ha,a.target])⟩
  refine ⟨G,z,d,hd,u,p,b.trans l,hu,he,?_,?_,hw,?_⟩
  · let F : (ContinuousMap.mk (core B) (coreEmb B).continuous).Homotopy f := ⟨H,h0,h1⟩
    have E := (Path.Homotopic.map_trans_evalAt F p).pathCast hx.symm
      (show core T Y = f u by rw [← p.target,← ha,a.target])
    have E' : (b.trans l).Homotopic ((Path.refl (core C X)).trans a) := by
      convert E using 1
      · ext t; simp only [Path.cast_coe,Path.trans_apply]; split <;> rfl
      · ext t; simp only [Path.cast_coe,Path.trans_apply]; split
        · exact (hX _).symm
        · exact ha _
    exact E'.trans ((Path.Homotopic.refl_trans _).trans hag)
  · intro t
    rw [Path.trans_apply,dite_eq_left (by linarith [t.property.2])]
    exact congrArg (fun s => b s) (Subtype.ext (by dsimp; ring) : _ = t)
  · intro t ht
    rw [← Path.extend_apply _ t.property,Path.extend_trans_of_half_le _ _ ht,
      Path.extend_apply l (show 2*t.val-1 ∈ Icc (0:ℝ) 1 from
        ⟨by linarith,by linarith [t.property.2]⟩)]
    exact hr _

lemma tangentData (hu : ⟪u.val,X.val⟫_ℝ ∈ Ioo (-1 : ℝ) 0) :
    ‖tangent X u‖ = 1 ∧ ⟪u.val,tangent X u⟫_ℝ = 0 ∧ 0 < ⟪tangent X u,X.val⟫_ℝ := by
  let p := X.val - ⟪u.val,X.val⟫_ℝ • u.val
  have ep : 0 < ⟪p,X.val⟫_ℝ := by
    unfold p
    rw [inner_sub_left,real_inner_smul_left,self]
    nlinarith [hu.1,hu.2]
  have hn : p ≠ 0 := by intro e; simp [e] at ep
  refine ⟨norm_normalize hn,?_,?_⟩
  · simp [tangent,NormedSpace.normalize,real_inner_smul_right,inner_sub_right]
  · change 0 < ⟪‖p‖⁻¹ • p,X.val⟫_ℝ
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) ep

def ray (u : S q) (e : V (q+1)) (ho : ⟪u.val,e⟫_ℝ = 0) (t : ℝ) : S q :=
  ⟨ξ u (t • e),mem_sphere_zero_iff_norm.mpr (norm_normalize (by
    intro he
    have := congrArg (fun w => ⟪u.val,w⟫_ℝ) he
    simp [inner_add_right,real_inner_smul_right,ho] at this))⟩

lemma rayCont (u : S q) (e : V (q+1)) (ho : ⟪u.val,e⟫_ℝ = 0) :
    Continuous (ray u e ho) := by
  refine Continuous.subtype_mk (normCont (g := fun t : ℝ => u.val + t • e) (by fun_prop) ?_) _
  intro t
  exact norm_normalize_eq_one_iff.mp (unitNorm (ray u e ho t))


lemma approach (hu : ⟪u.val,X.val⟫_ℝ < 0) (e : V (q+1)) (he : ‖e‖ = 1)
    (ho : ⟪u.val,e⟫_ℝ = 0) (hx : 0 < ⟪e,X.val⟫_ℝ) (hh : 0 < h) :
    ∃ a : Path X (ray u e ho (2*h)), ∀ t, 0 < ⟪e,(a t).val⟫_ℝ ∧
      2*h * ⟪u.val,(a t).val⟫_ℝ ≤ ⟪e,(a t).val⟫_ℝ := by
  let y := ray u e ho (2*h)
  have hy : 0 < ⟪e,y.val⟫_ℝ ∧ 2*h * ⟪u.val,y.val⟫_ℝ = ⟪e,y.val⟫_ℝ := by
    have hn : 0 < ‖u.val + (2*h) • e‖ :=
      norm_pos_iff.mpr (norm_normalize_eq_one_iff.mp (unitNorm y))
    simp only [y,ray,ξ,NormedSpace.normalize,real_inner_smul_right,inner_add_right,
      ho,real_inner_comm u.val e,real_inner_self_eq_norm_sq,he,unitNorm]
    constructor
    · positivity
    · ring
  let g := fun t : unitInterval => (1-t.val) • X.val + t.val • y.val
  have pos (t) : 0 < ⟪e,g t⟫_ℝ := by
    simp only [g,inner_add_right,real_inner_smul_right]
    rcases t.property.1.eq_or_lt with ht|ht
    · simpa [← ht] using hx
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hx.le) (mul_pos ht hy.1)
  have nz (t) : g t ≠ 0 := by intro eq; have := pos t; simp [eq] at this
  refine ⟨⟨⟨fun t => ⟨normalize (g t),mem_sphere_zero_iff_norm.mpr (norm_normalize (nz t))⟩,
    (normCont (by unfold g; fun_prop) nz).subtype_mk _⟩,Subtype.ext (by simp [g,fixedNorm]),
    Subtype.ext (by simp [g,fixedNorm,y])⟩,?_⟩
  intro t
  change 0 < ⟪e,normalize (g t)⟫_ℝ ∧ 2*h * ⟪u.val,normalize (g t)⟫_ℝ ≤ ⟪e,normalize (g t)⟫_ℝ
  simp only [NormedSpace.normalize,real_inner_smul_right]
  have hp := inv_pos.mpr (norm_pos_iff.mpr (nz t))
  refine ⟨mul_pos hp (pos t),?_⟩
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hp.le
  simp only [g,inner_add_right,real_inner_smul_right,mul_add]
  rw [mul_left_comm (2*h) t.val,hy.2,mul_left_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hu.le).trans hx.le)
    (sub_nonneg.mpr t.property.2)) _

lemma outerImage (F : Model C T u v R L h f) (hh : 0 < h) {e : V (q+1)}
    (he : ‖e‖ = 1) (ho : ⟪u.val,e⟫_ℝ = 0) (x : S q)
    (hx : 0 < ⟪e,x.val⟫_ℝ ∧ 2*h * ⟪u.val,x.val⟫_ℝ ≤ ⟪e,x.val⟫_ℝ) :
    ∃ y : S q, f x = core C y ∧ 0 ≤ ⟪e,y.val⟫_ℝ := by
  by_cases hn : x ∈ N u h
  · obtain ⟨p,hp,hle,hx'⟩ := hn
    have hk := hx.2
    have hnz : 0 < ‖u.val+p‖ := norm_pos_iff.mpr
      (norm_normalize_eq_one_iff.mp (by rw [← show x.val = normalize (u.val+p) from hx',unitNorm]))
    rw [hx'] at hk
    simp only [ξ,NormedSpace.normalize,real_inner_smul_right,inner_add_right,self,hp,
      real_inner_comm u.val e,ho,add_zero,zero_add,mul_one] at hk
    rw [mul_comm] at hk
    have hl := (mul_le_mul_iff_right₀ (inv_pos.mpr hnz)).mp hk
    have hb := real_inner_le_norm e p
    rw [he,one_mul] at hb
    obtain ⟨y,hy,hf⟩ := F.outer x p hp hx' ⟨hl.trans hb,hle⟩
    refine ⟨y,hf,?_⟩
    rw [hy]
    simp only [ξ,NormedSpace.normalize,real_inner_smul_right,inner_add_right,
      real_inner_comm u.val e,ho,zero_add]
    exact mul_nonneg (by positivity) (mul_nonneg (div_nonneg (sub_nonneg.mpr (hl.trans hb)) hh.le)
      (le_trans (by positivity) hl))
  exact ⟨x,F.outside x hn,hx.1.le⟩


lemma centerImage (F : Model C T u v R L h f) (hh : 0 < h) (hv : v.val = -Y.val) :
    f u = core T Y := by
  obtain ⟨y,hy,hf⟩ := F.innerDisk u 0 (by simp) (by simp [ξ,fixedNorm]) (by simpa using hh.le)
  have ey : y = Y := by
    apply Subtype.ext
    rw [hy]
    simp only [bubble,norm_zero,map_zero,smul_zero,add_zero,zero_add,hv,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,zero_sub,neg_smul,smul_neg,neg_neg]
    rw [← mul_smul,inv_mul_cancel₀ (by positivity),one_smul]
  rw [hf,ey]

/-- Use a straight approach to slope 2h followed by two radial intervals. Lifting through the embeddings reduces both end comparisons to hemisphere homotopies, including for q = 1. -/
lemma modelPath (F : Model C T u v R L h f) (hh : 0 < h)
    (hu : ⟪u.val,X.val⟫_ℝ ∈ Ioo (-1 : ℝ) 0) (hv : v.val = -Y.val) (hR : R u.val = v.val)
    (α : Path X u) (β : Path v Y) (ha : Source α) (hb : Target R (tangent X u) β) :
    ∃ (p : Path X u) (a : Path (core C X) (core T Y)), (∀ t, a t = f (p t)) ∧
      a.Homotopic (((along C α).trans L).trans (along T β)) := by
  let e := tangent X u
  obtain ⟨he,ho,hx⟩ := tangentData hu
  change ‖e‖ = 1 at he
  change ⟪u.val,e⟫_ℝ = 0 at ho
  change 0 < ⟪e,X.val⟫_ℝ at hx
  obtain ⟨a,ea⟩ := approach hu.2 e he ho hx hh
  let b : Path (ray u e ho (2*h)) (ray u e ho h) :=
    ⟨⟨fun t => ray u e ho (2*h-t.val*h),(rayCont u e ho).comp (by fun_prop)⟩,
      by simp,by simp [two_mul]⟩
  let c : Path (ray u e ho h) u :=
    ⟨⟨fun t => ray u e ho (h-t.val*h),(rayCont u e ho).comp (by fun_prop)⟩,
      by simp,Subtype.ext (by simp [ray,ξ,fixedNorm])⟩
  have eb (t : unitInterval) : f (b t) = L t := by
    have ht := mul_le_of_le_one_left hh.le t.property.2
    have hs := mul_nonneg t.property.1 hh.le
    have en : ‖(2*h-t.val*h) • e‖ = 2*h-t.val*h := by
      rw [norm_smul,he,mul_one,Real.norm_of_nonneg (by linarith)]
    obtain ⟨w,hw,ef⟩ := F.neck (b t) ((2*h-t.val*h) • e)
      (by rw [real_inner_smul_right,ho,mul_zero]) rfl (by rw [en]; constructor <;> linarith)
    have ew : w = t := Subtype.ext (by rw [hw,en]; field_simp; ring)
    rw [ef,ew]
  have ex : f X = core C X := by
    apply F.outside
    rintro ⟨p,hp,_,eq⟩
    have ht := hu.2
    rw [eq,ξ,NormedSpace.normalize,real_inner_smul_right,inner_add_right,self,hp] at ht
    exact (not_lt_of_ge (by positivity)) ht
  have e0 : f (ray u e ho (2*h)) = core C u := by simpa using eb 0
  have e1 : f (ray u e ho h) = core T v := by simpa using eb 1
  let A := (a.map f.continuous).cast ex.symm e0.symm
  let D := (c.map f.continuous).cast e1.symm (centerImage F hh hv).symm
  refine ⟨(a.trans b).trans c,(A.trans L).trans D,?_,?_⟩
  · intro t
    simp only [Path.trans_apply]
    split
    · split
      · rfl
      · exact (eb _).symm
    · rfl
  refine Path.Homotopic.hcomp (Path.Homotopic.hcomp
    (liftAlong C α e ?_ A (fun t => outerImage F hh he ho _ (ea t))) (.refl _))
    (liftAlong T β (R e) ?_ D ?_)
  · intro t _ ht
    rw [ha,NormedSpace.normalize,real_inner_smul_right,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_comm u.val e,ho,mul_zero,add_zero]
    have hn := norm_normalize_eq_one_iff.mp ((congrArg norm (ha t)).symm.trans (unitNorm _))
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) (mul_pos (sub_pos.mpr ht) hx)
  · intro t ht ht'
    rw [hb,inner_add_right,real_inner_smul_right,real_inner_smul_right,← hR,
      R.inner_map_map,R.inner_map_map,real_inner_comm u.val e,ho,mul_zero,zero_add,
      real_inner_self_eq_norm_sq,he,one_pow,mul_one]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht)
      (mul_lt_of_lt_one_right Real.pi_pos ht')
  · intro t
    have ht := mul_le_of_le_one_left hh.le t.property.2
    have hs := mul_nonneg t.property.1 hh.le
    have en : ‖(h-t.val*h) • e‖ = h-t.val*h := by
      rw [norm_smul,he,mul_one,Real.norm_of_nonneg (by linarith)]
    obtain ⟨y,hy,ef⟩ := F.innerDisk (c t) ((h-t.val*h) • e)
      (by rw [real_inner_smul_right,ho,mul_zero]) rfl (by rw [en]; linarith)
    refine ⟨y,ef,?_⟩
    rw [hy]
    simp only [bubble,en,real_inner_smul_right,inner_add_right,← hR,R.inner_map_map,
      real_inner_comm u.val e,ho,mul_zero,zero_add,real_inner_self_eq_norm_sq,he]
    have hl : 0 ≤ h^2 - (h-t.val*h)^2 := by nlinarith
    have h0 := sub_nonneg.mpr ht
    positivity


theorem route (F : Model C T u v R L h f) (hh : 0 < h)
    (hu : ⟪u.val,X.val⟫_ℝ ∈ Ioo (-1 : ℝ) 0) (hv : v.val = -Y.val) (hR : R u.val = v.val)
    (α : Path X u) (β : Path v Y) (ha : Source α) (hb : Target R (tangent X u) β)
    (H : C(unitInterval × S q,M)) (h0 : ∀ x, H (0,x) = core B x)
    (h1 : ∀ x, H (1,x) = f x) (hx : core B X = core C X)
    (hX : ∀ t, H (t,X) = core C X) (γ : Path (core C X) (core T Y))
    (hag : (((along C α).trans L).trans (along T β)).Homotopic γ)
    (U : Set (S q)) (hm : u ∈ U) (G : Germs T) (z : S r) (d : Ioo (-G.width) G.width)
    (hd : 0 < d.val) (he : core B u = G.radial ((Y,z),d))
    (hw : ∃ W : Set (S q), IsOpen W ∧ Y ∈ W ∧
      (fun w => G.radial ((w,z),d)) '' W ⊆ core B '' U)
    (hr : ∀ t, (∃ b : Ioo (-G.width) G.width, b.val ∈ Icc 0 d.val ∧
      H (t,u) = G.radial ((Y,z),b)) ∨ ∃ b : D r, H (t,u) = T.a (Y,b)) :
    BandSpec.Route C B T X Y γ U := by
  obtain ⟨p,a,ea,eg⟩ := modelPath F hh hu hv hR α β ha hb
  exact routeFromPath H h0 h1 hx hX γ p a ea (eg.trans hag) U hm G z d hd he hw hr

open CategoryTheory JointTopology.DiskCopies BandSpec
open P202Specs.RelativeSingularChains P202Specs.PrismHomotopy
def pairMap (g : C(S q,S q)) : spherePair q ⟶ spherePair q :=
  ⟨TopCat.ofHom g,fun _ hx => False.elim hx⟩

lemma identityPush {g : C(S q,S q)} (hg : g.Homotopic (.id _)) :
    pushH q (pairMap g) = 𝟙 _ := by
  obtain ⟨H⟩ := hg
  let K : PairHomotopy (pairMap g) (𝟙 _) := ⟨H,fun _ x => False.elim x.property⟩
  exact (P202.PrismHomotopy.relativeHomology ℤ ℤ K q).1.trans (CategoryTheory.Functor.map_id _ _)


abbrev Orth (q : ℕ) := V (q+1) ≃ₗᵢ[ℝ] V (q+1)

def act (A : Orth q) : C(S q,S q) :=
  ⟨fun x => ⟨A x.val,mem_sphere_zero_iff_norm.mpr (by rw [A.norm_map,unitNorm])⟩,
    (A.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma actHomotopy (hq : 1 ≤ q) (A : Orth q)
    (ha : 0 < LinearMap.det A.toLinearEquiv.toLinearMap) :
    (act A).Homotopic (.id _) := by
  have : Nontrivial (Fin (q+1)) := ⟨0,⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp at this⟩
  let b := (EuclideanSpace.basisFun (Fin (q+1)) ℝ).toBasis
  obtain ⟨P,hP,hp,h0,h1⟩ := JointTopology.DFrameBoundary.positive_path
    (LinearMap.toMatrix b b A.toLinearEquiv.toLinearMap) (by rw [LinearMap.det_toMatrix]; exact ha)
  let D : Matrix (Fin (q+1)) (Fin (q+1)) ℝ →ₗ[ℝ] V (q+1) →L[ℝ] V (q+1) :=
    { toFun := fun m => (Matrix.toLin b b m).toContinuousLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let g := fun z : unitInterval × S q => D (P z.1.val) z.2.val
  have hc : Continuous P := continuous_matrix (fun i j => (hP i j).continuous)
  have cg : Continuous g := by
    exact (D.continuous_of_finiteDimensional.comp (hc.comp
      (continuous_subtype_val.comp continuous_fst))).clm_apply (continuous_subtype_val.comp continuous_snd)
  have nz (z : unitInterval × S q) : g z ≠ 0 := by
    have hu : IsUnit (Matrix.toLin b b (P z.1.val)) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (by
        rw [LinearMap.det_toLin]; exact isUnit_iff_ne_zero.mpr (hp _).ne')
    intro eq
    have he := ((Module.End.isUnit_iff _).mp hu).1 (show Matrix.toLin b b (P z.1.val) z.2.val =
      Matrix.toLin b b (P z.1.val) 0 by rw [map_zero]; exact eq)
    have := unitNorm z.2
    simp [he] at this
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨fun z => ⟨normalize (g z),mem_sphere_zero_iff_norm.mpr (norm_normalize (nz z))⟩,
    (normCont cg nz).subtype_mk _⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    change normalize (Matrix.toLin b b (P 0) x.val) = x.val
    rw [show P 0 = 1 from h0.eq_of_nhds,Matrix.toLin_one,LinearMap.id_apply,fixedNorm]
  · intro x
    apply Subtype.ext
    change normalize (Matrix.toLin b b (P 1) x.val) = A x.val
    rw [show P 1 = _ from h1.eq_of_nhds,Matrix.toLin_toMatrix]
    exact fixedNorm (act A x)

open scoped RealInnerProductSpace in
def mirror (u : S q) : Orth q := (ℝ ∙ u.val)ᗮ.reflection

lemma mirrorEq (u : S q) (w : V (q+1)) :
    mirror u w = w - (2 * ⟪u.val,w⟫_ℝ) • u.val := by
  rw [mirror,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    unitNorm]
  simp
  module

lemma detMirror (u : S q) : LinearMap.det (mirror u).toLinearEquiv.toLinearMap = -1 := by
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unitNorm]; norm_num)
  rw [mirror,Submodule.det_reflection,Submodule.orthogonal_orthogonal,
    finrank_span_singleton hn,pow_one]

/-- Remove the sign by a target reflection if needed. The remaining orthogonal map has positive determinant. -/
lemma signed (hq : 1 ≤ q) (u : S q) (ε : ℤˣ)
    (hr : LinearMap.det R.toLinearEquiv.toLinearMap = -(ε.val : ℝ))
    (g : C(S q,S q)) (hg : g.Homotopic (act ((mirror u).trans R))) :
    ∃ ρ d : spherePair q ⟶ spherePair q,
      (∀ x : S q, (ρ.map x : S q).val = if ε = 1 then x.val else
        x.val - (2 * ⟪u.val,x.val⟫_ℝ) • u.val) ∧
      pushH q d = 𝟙 _ ∧ ∀ x : S q, ρ.map (d.map x) = g x := by
  rcases Int.units_eq_one_or ε with rfl|rfl
  · refine ⟨𝟙 _,pairMap g,fun x => by rw [ite_eq_left rfl]; rfl,
      identityPush (hg.trans (actHomotopy hq _ ?_)),fun x => rfl⟩
    change 0 < LinearMap.det (R.toLinearEquiv.toLinearMap.comp (mirror u).toLinearEquiv.toLinearMap)
    rw [LinearMap.det_comp,hr,detMirror]; norm_num
  · refine ⟨pairMap (act (mirror u)),pairMap ((act (mirror u)).comp g),?_,?_,?_⟩
    · intro x; rw [ite_eq_right (by decide)]; exact mirrorEq u _
    · apply identityPush
      apply ((ContinuousMap.Homotopic.refl (act (mirror u))).comp hg).trans
      apply actHomotopy hq (((mirror u).trans R).trans (mirror u))
      change 0 < LinearMap.det ((mirror u).toLinearEquiv.toLinearMap.comp
        (R.toLinearEquiv.toLinearMap.comp (mirror u).toLinearEquiv.toLinearMap))
      rw [LinearMap.det_comp,LinearMap.det_comp,hr,detMirror]; norm_num
    · intro x
      exact Subtype.ext (Submodule.reflection_reflection _ _)


def height (u x : S q) := max 0 ⟪u.val,x.val⟫_ℝ
/-- Continuous dimensionless radius. The denominator cutoff affects only the exterior of the slope disk, as shown by radiusChart and radiusSlope. -/
def radius (u : S q) (h : ℝ) (x : S q) :=
  ‖x.val - height u x • u.val‖ / max (height u x) (1/(1+3*h)) / h

lemma radiusCont (u : S q) (hh : 0 < h) : Continuous (radius u h) := by
  have hn (x : S q) : 0 < max (height u x) (1/(1+3*h)) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  unfold radius
  refine Continuous.div_const (Continuous.div ?_ ?_ (fun x => (hn x).ne')) _
  all_goals unfold height; fun_prop

lemma radiusChart (hh : 0 < h) (x : S q) (hs : radius u h x ≤ 2) :
    ∃ p : V (q+1), ⟪u.val,p⟫_ℝ = 0 ∧ x.val = ξ u p ∧ ‖p‖ = radius u h x * h := by
  let k := height u x
  have hk : 0 ≤ k := le_max_left _ _
  have ha : 1/(1+3*h) < k := by
    by_contra! he
    change ‖x.val - k • u.val‖ / max k (1/(1+3*h)) / h ≤ 2 at hs
    rw [max_eq_right he,div_le_iff₀ hh,div_le_iff₀ (by positivity)] at hs
    have hn := norm_add_le (x.val - k • u.val) (k • u.val)
    rw [sub_add_cancel,unitNorm,norm_smul,unitNorm,Real.norm_of_nonneg hk,mul_one] at hn
    have ht : 2*h*(1/(1+3*h)) + 1/(1+3*h) < 1 := by
      rw [← mul_div_assoc,← add_div,div_lt_one (by positivity)]; linarith
    linarith
  have hp : 0 < k := lt_trans (by positivity) ha
  have eq : k = ⟪u.val,x.val⟫_ℝ := max_eq_right (by
    by_contra! hn
    exact hp.ne (max_eq_left hn.le).symm)
  refine ⟨k⁻¹ • (x.val - k • u.val),?_,?_,?_⟩
  · rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,self,← eq]; ring
  · rw [ξ,smul_sub,inv_smul_smul₀ hp.ne',add_sub_cancel,normalize_smul_of_pos (inv_pos.mpr hp),fixedNorm]
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk),radius,div_mul_cancel₀ _ hh.ne',
      max_eq_left ha.le,div_eq_inv_mul]

lemma radiusSlope (_hh : 0 < h) {x : S q} {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0)
    (he : x.val = ξ u p) (hb : ‖p‖ ≤ 3*h) : radius u h x = ‖p‖ / h := by
  have hn : 0 < ‖u.val+p‖ := norm_pos_iff.mpr
    (norm_normalize_eq_one_iff.mp (by rw [← show x.val = normalize (u.val+p) from he,unitNorm]))
  have hm : 1/(1+3*h) ≤ ‖u.val+p‖⁻¹ := by
    rw [← one_div ‖u.val+p‖]
    apply one_div_le_one_div_of_le hn
    exact (norm_add_le _ _).trans (by rw [unitNorm]; linarith)
  have hk : height u x = ‖u.val+p‖⁻¹ := by
    rw [height,he,ξ,NormedSpace.normalize,real_inner_smul_right,inner_add_right,self,hp,
      add_zero,mul_one,max_eq_right (by positivity)]
  rw [radius,hk,max_eq_left hm,he,ξ,NormedSpace.normalize,smul_add,add_sub_cancel_left,
    norm_smul,Real.norm_of_nonneg (by positivity),mul_div_cancel_left₀ _ (by positivity)]

lemma baseFar (hh : 0 < h) (hu : ⟪u.val,X.val⟫_ℝ < 0) : 2 < radius u h X := by
  by_contra! he
  obtain ⟨p,hp,eq,_⟩ := radiusChart hh X he
  rw [eq,ξ,NormedSpace.normalize,real_inner_smul_right,inner_add_right,self,hp] at hu
  exact (not_lt_of_ge (by positivity)) hu


lemma neckValue (F : Model C T u v R L h f) (hh : 0 < h) (x : S q)
    (ha : 1 ≤ radius u h x) (hb : radius u h x ≤ 2) :
    f x = L.extend (2-radius u h x) := by
  obtain ⟨p,hp,eq,hn⟩ := radiusChart hh x hb
  obtain ⟨t,et,ef⟩ := F.neck x p hp eq (by rw [hn]; constructor <;> nlinarith)
  rw [hn,← sub_mul,mul_div_cancel_right₀ _ hh.ne'] at et
  rw [ef,← et,Path.extend_apply]

lemma chord {a b : C(S q,S q)} (hne : ∀ x, (a x).val ≠ -(b x).val) :
    a.Homotopic b := by
  let g := fun z : unitInterval × S q =>
    (1-z.1.val) • (a z.2).val + z.1.val • (b z.2).val
  have hn (z) : g z ≠ 0 := by
    rintro h
    have e := eq_neg_of_add_eq_zero_left h
    have en := congrArg norm e
    rw [norm_neg,norm_smul,norm_smul,unitNorm,unitNorm,
      Real.norm_of_nonneg z.1.property.1,Real.norm_of_nonneg (sub_nonneg.mpr z.1.property.2)] at en
    rw [show 1-z.1.val = z.1.val by linarith,← smul_neg] at e
    have ns : z.1.val ≠ 0 := by linarith
    apply hne z.2
    simpa only [inv_smul_smul₀ ns] using congrArg (fun w => z.1.val⁻¹ • w) e
  refine ⟨⟨⟨fun z => ⟨normalize (g z),mem_sphere_zero_iff_norm.mpr (norm_normalize (hn z))⟩,
    (normCont (by unfold g; fun_prop) hn).subtype_mk _⟩,?_,?_⟩⟩
  · intro x; exact Subtype.ext (by simp [g,fixedNorm])
  · intro x; exact Subtype.ext (by simp [g,fixedNorm])

lemma liftMap {Z : Type} [TopologicalSpace Z] (C : Datum M q r) (g : Z → M)
    (hc : Continuous g) (hg : ∀ z, ∃ y, g z = core C y) :
    ∃ a : C(Z,S q), ∀ z, core C (a z) = g z := by
  choose a ha using hg
  refine ⟨⟨a,(coreEmb C).isInducing.continuous_iff.mpr ?_⟩,fun z => (ha z).symm⟩
  rw [show core C ∘ a = g from (funext ha).symm]
  exact hc

lemma outerCore (F : Model C T u v R L h f) (hh : 0 < h)
    (x : S q) (hs : 2 ≤ radius u h x) :
    ∃ y : S q, f x = core C y ∧ y.val ≠ -x.val := by
  by_cases hn : x ∈ N u h
  · obtain ⟨p,hp,he,hx⟩ := hn
    rw [radiusSlope hh hp hx he,le_div_iff₀ hh] at hs
    obtain ⟨y,hy,hf⟩ := F.outer x p hp hx ⟨hs,he⟩
    refine ⟨y,hf,?_⟩
    intro eq
    have nz : 0 < ‖u.val+p‖ := norm_pos_iff.mpr (norm_normalize_eq_one_iff.mp
      ((congrArg norm hx).symm.trans (unitNorm x)))
    have e := congrArg (fun w => ⟪u.val,w⟫_ℝ) eq
    simp only [hy,hx,ξ,NormedSpace.normalize,inner_neg_right,real_inner_smul_right,
      inner_add_right,self,hp,mul_zero,add_zero,mul_one] at e
    exact (not_lt_of_ge (inv_nonneg.mpr (norm_nonneg _))) (e.trans_lt (neg_neg_of_pos (inv_pos.mpr nz)))
  refine ⟨x,F.outside x hn,fun eq => ?_⟩
  have e := congrArg (fun w => ⟪x.val,w⟫_ℝ) eq
  simp only [inner_neg_right,self] at e
  linarith

/-- Collapse the inner patch to X, then contract its meridian back to u before comparing with the identity by chords. -/
lemma sourceMap (F : Model C T u v R L h f) (hh : 0 < h) (α : Path X u)
    (hu : ⟪u.val,X.val⟫_ℝ < 0) :
    ∃ c : C(S q,S q), c.Homotopic (.id _) ∧ c X = X ∧
      (∀ x, radius u h x ≤ 2 → c x = α.extend (4*radius u h x-7)) ∧
      (∀ x, 2 ≤ radius u h x → core C (c x) = f x) := by
  let s := radius u h
  have cs := radiusCont u hh
  have ef (x) (he : s x = 2) : f x = core C u := by
    rw [neckValue F hh x (by change 1 ≤ s x; linarith) he.le,show radius u h x = 2 from he,
      sub_self,Path.extend_zero]
  let g := fun z : unitInterval × S q => if s z.2 ≤ 2 then
    core C (α.extend ((1-z.1.val)*(4*s z.2-7)+z.1.val)) else f z.2
  have cg : Continuous g := by
    apply continuous_if_le (cs.comp continuous_snd) continuous_const
    · exact ((coreEmb C).continuous.comp (α.continuous_extend.comp
        (show Continuous (fun z : unitInterval × S q => (1-z.1.val)*(4*s z.2-7)+z.1.val) by
          change Continuous s at cs; fun_prop))).continuousOn
    · exact (f.continuous.comp continuous_snd).continuousOn
    · intro z hz
      change s z.2 = 2 at hz
      rw [show (1-z.1.val)*(4*s z.2-7)+z.1.val = 1 by rw [hz]; ring,Path.extend_one,ef _ hz]
  obtain ⟨a,ea⟩ := liftMap C g cg (by
    intro z; unfold g; split
    · exact ⟨_,rfl⟩
    · rename_i h'
      obtain ⟨y,hy,_⟩ := outerCore F hh z.2 (le_of_not_ge h')
      exact ⟨y,hy⟩)
  let c := a.comp ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  let b := a.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  have hc : c.Homotopic b := ⟨⟨a,fun _ => rfl,fun _ => rfl⟩⟩
  have eo (x) (hs : 2 ≤ s x) : core C (c x) = f x := by
    rw [show core C (c x) = g (0,x) from ea _]
    unfold g; split
    · rename_i he
      have ht := le_antisymm he hs
      norm_num [ht,ef x ht,Path.extend_one]
    · rfl
  refine ⟨c,hc.trans (chord ?_),?_,?_,eo⟩
  · intro x
    have eb : core C (b x) = g (1,x) := ea _
    unfold g at eb
    split at eb
    · simp at eb
      have eq := (coreEmb C).injective eb
      rw [eq]
      rename_i hs
      obtain ⟨p,hp,hx,_⟩ := radiusChart hh x hs
      intro en
      change u.val = -x.val at en
      have et := congrArg (fun w => ⟪u.val,w⟫_ℝ) en
      simp only [hx,ξ,NormedSpace.normalize,inner_neg_right,real_inner_smul_right,
        inner_add_right,self,hp,add_zero,mul_one] at et
      linarith [inv_nonneg.mpr (norm_nonneg (u.val+p))]
    · rename_i hs
      obtain ⟨y,hy,hn⟩ := outerCore F hh x (le_of_not_ge hs)
      rw [(coreEmb C).injective (eb.trans hy)]
      exact hn
  · apply (coreEmb C).injective
    rw [eo X (baseFar hh hu).le]
    apply F.outside
    rintro ⟨p,hp,_,eq⟩
    rw [eq,ξ,NormedSpace.normalize,real_inner_smul_right,inner_add_right,self,hp] at hu
    exact (not_lt_of_ge (by positivity)) hu
  · intro x hs
    apply (coreEmb C).injective
    rw [show core C (c x) = g (0,x) from ea _]
    simp [g,show s x ≤ 2 from hs,s]


lemma bubbleAvoid (hh : 0 < h) (hr : R u.val = v.val)
    {x : S q} {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0)
    (hx : x.val = ξ u p) (hb : ‖p‖ ≤ h) :
    bubble v R h p ≠ -R (mirror u x.val) := by
  have hn : 0 < ‖u.val+p‖ := norm_pos_iff.mpr (norm_normalize_eq_one_iff.mp
    ((congrArg norm hx).symm.trans (unitNorm x)))
  have em : mirror u x.val = ‖u.val+p‖⁻¹ • (p-u.val) := by
    rw [mirrorEq,hx,ξ,NormedSpace.normalize,real_inner_smul_right,inner_add_right,self,hp]
    module
  rw [em]
  by_cases h0 : p = 0
  · subst p
    have nv : v.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unitNorm]; norm_num)
    simp only [bubble,norm_zero,map_zero,smul_zero,add_zero,zero_add,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,zero_sub,neg_smul,smul_neg,
      neg_neg,unitNorm,inv_one,one_smul,map_neg,hr]
    rw [← mul_smul,inv_mul_cancel₀ (by positivity),one_smul]
    intro he
    have en := congrArg (fun w => ⟪v.val,w⟫_ℝ) he
    simp only [inner_neg_right,self] at en
    linarith
  intro he
  have et := congrArg (fun w => ⟪R p,w⟫_ℝ) he
  simp only [bubble,← hr,inner_neg_right,real_inner_smul_right,inner_add_right,
    R.inner_map_map,inner_sub_right,real_inner_comm u.val p,hp,mul_zero,zero_add,
    sub_zero,real_inner_self_eq_norm_sq,map_smul] at et
  have hl : 0 ≤ h^2 - ‖p‖^2 := by nlinarith [norm_nonneg p]
  have ht := norm_pos_iff.mpr h0
  exact (not_lt_of_ge (by positivity)) (et.trans_lt (neg_neg_of_pos (by positivity)))


/-- Extend the inner bubble along β to Y. Retracting this collar gives a map avoiding the antipode of R composed with reflection. -/
lemma targetMap (F : Model C T u v R L h f) (hh : 0 < h) (β : Path v Y)
    (hr : R u.val = v.val) :
    ∃ d : C(S q,S q), d.Homotopic (act ((mirror u).trans R)) ∧
      (∀ x, radius u h x ≤ 1 → core T (d x) = f x) ∧
      (∀ x, 1 ≤ radius u h x → d x = β.extend (2*(radius u h x-1))) := by
  let s := radius u h
  have cs : Continuous s := radiusCont u hh
  have ef (x) (he : s x = 1) : f x = core T v := by
    rw [neckValue F hh x he.ge (by change s x ≤ 2; linarith),show radius u h x = 1 from he,
      show (2:ℝ)-1 = 1 by norm_num,Path.extend_one]
  have inner (x) (hs : s x ≤ 1) : ∃ y : S q, f x = core T y ∧ y.val ≠ -R (mirror u x.val) := by
    obtain ⟨p,hp,hx,hn⟩ := radiusChart hh x (show s x ≤ 2 by linarith)
    have hb : ‖p‖ ≤ h := hn.trans_le (mul_le_of_le_one_left hh.le hs)
    obtain ⟨y,hy,hf⟩ := F.innerDisk x p hp hx hb
    exact ⟨y,hf,by rw [hy]; exact bubbleAvoid hh hr hp hx hb⟩
  let g := fun z : unitInterval × S q => if s z.2 ≤ 1 then f z.2 else
    core T (β.extend ((1-z.1.val)*(2*(s z.2-1))))
  have cg : Continuous g := by
    apply continuous_if_le (cs.comp continuous_snd) continuous_const
    · exact (f.continuous.comp continuous_snd).continuousOn
    · exact ((coreEmb T).continuous.comp (β.continuous_extend.comp
        (show Continuous (fun z : unitInterval × S q => (1-z.1.val)*(2*(s z.2-1))) by
          fun_prop))).continuousOn
    · intro z hz
      change s z.2 = 1 at hz
      simp [hz,ef z.2 hz]
  obtain ⟨a,ea⟩ := liftMap T g cg (by
    intro z; unfold g; split
    · rename_i h'
      obtain ⟨y,hy,_⟩ := inner z.2 h'
      exact ⟨y,hy⟩
    · exact ⟨_,rfl⟩)
  let d := a.comp ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  let b := a.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  have hd : d.Homotopic b := ⟨⟨a,fun _ => rfl,fun _ => rfl⟩⟩
  refine ⟨d,hd.trans (chord ?_),?_,?_⟩
  · intro x
    have eb : core T (b x) = g (1,x) := ea _
    unfold g at eb
    split at eb
    · rename_i hs
      obtain ⟨y,hy,hn⟩ := inner x hs
      rw [(coreEmb T).injective (eb.trans hy)]
      exact hn
    · simp at eb
      rw [(coreEmb T).injective eb]
      rename_i hs
      intro eq
      change v.val = -R (mirror u x.val) at eq
      rw [← hr,← map_neg] at eq
      have em := R.injective eq
      have ex : x = u := by
        have en : mirror u u.val = -u.val := by rw [mirrorEq,self]; module
        exact Subtype.ext ((mirror u).injective (by rw [en,em,neg_neg]))
      subst x
      apply hs
      change radius u h u ≤ 1
      simp [radius,height]
  · intro x hs
    rw [show core T (d x) = g (0,x) from ea _]
    exact ite_eq_left hs
  · intro x hs
    apply (coreEmb T).injective
    rw [show core T (d x) = g (0,x) from ea _]
    change 1 ≤ s x at hs
    change g (0,x) = core T (β.extend (2*(s x-1)))
    simp only [g,show (0 : unitInterval).val = 0 from rfl,sub_zero,one_mul]
    split
    · rename_i he
      have ht := le_antisymm he hs
      simp [ht,ef x ht]
    · rfl

def weight (s : ℝ) := min 1 (2*(s-1))
def startTime (s : ℝ) := (1-weight s)/2 + max 0 (4*s-7)/4

/-- On the neck, interpolate from the junction at path time 1/2 to the reversed path. Above radius 3/2 the whole reversed path is traversed. -/
lemma whisker (F : Model C T u v R L h f) (hh : 0 < h)
    (α : Path X u) (β : Path v Y) (d : C(S q,S q))
    (di : ∀ x, radius u h x ≤ 1 → core T (d x) = f x)
    (do' : ∀ x, 1 ≤ radius u h x → d x = β.extend (2*(radius u h x-1))) :
    let η := ((along C α).trans L).trans (along T β)
    ∃ G : C(unitInterval × S q,M), (∀ x, G (0,x) = core T (d x)) ∧
      (∀ x, 3/2 ≤ radius u h x → ∀ t, G (t,x) = η.symm t) ∧
      (∀ x, radius u h x ≤ 1 → G (1,x) = f x) ∧
      (∀ x, 1 ≤ radius u h x → radius u h x ≤ 7/4 → G (1,x) = η.extend (startTime (radius u h x))) := by
  intro η
  let s := radius u h
  have cs : Continuous s := radiusCont u hh
  let w := fun z : unitInterval × S q => weight (s z.2)
  let k := fun z : unitInterval × S q => (1-w z)/2 + w z * (1-z.1.val)
  have ck : Continuous k := by unfold k w weight; fun_prop
  have ef (x) (he : s x = 1) : f x = η.extend (1/2) := by
    rw [neckValue F hh x he.ge (by change s x ≤ 2; linarith),show radius u h x = 1 from he]
    unfold η
    rw [Path.extend_trans_of_half_le _ _ le_rfl]
    norm_num [Path.extend_zero,Path.extend_one]
  let G := fun z : unitInterval × S q => if s z.2 ≤ 1 then f z.2 else η.extend (k z)
  have cg : Continuous G := by
    apply continuous_if_le (cs.comp continuous_snd) continuous_const
    · exact (f.continuous.comp continuous_snd).continuousOn
    · exact (η.continuous_extend.comp ck).continuousOn
    · intro z hz
      change s z.2 = 1 at hz
      rw [ef _ hz]
      norm_num [k,w,weight,hz]
  refine ⟨⟨G,cg⟩,?_,?_,?_,?_⟩
  · intro x
    change G (0,x) = _
    unfold G
    split
    · exact (di x (by assumption)).symm
    · rename_i hs
      change ¬ s x ≤ 1 at hs
      rw [do' x (le_of_not_ge hs)]
      have e : k (0,x) = (1+weight (s x))/2 := by simp [k,w]; ring
      have hn : 0 ≤ weight (s x) := le_min (by norm_num) (by linarith)
      rw [e]
      unfold η
      rw [Path.extend_trans_of_half_le _ _ (by linarith),
        show 2*((1+weight (s x))/2)-1 = weight (s x) by ring]
      change core T (β.extend (weight (s x))) = core T (β.extend (2*(s x-1)))
      unfold weight
      rcases le_total 1 (2*(s x-1)) with h'|h'
      · rw [min_eq_left h',Path.extend_one,Path.extend_of_one_le _ h']
      · rw [min_eq_right h']
  · intro x hx t
    change 3/2 ≤ s x at hx
    change G (t,x) = _
    unfold G
    rw [ite_eq_right (show ¬ s x ≤ 1 by linarith),
      show k (t,x) = 1-t.val by simp [k,w,weight,min_eq_left (show 1 ≤ 2*(s x-1) by linarith)],
      ← Path.extend_symm_apply,Path.extend_apply]
  · intro x hx
    exact ite_eq_left (show s x ≤ 1 from hx)
  · intro x hx hy
    change 1 ≤ s x at hx
    change s x ≤ 7/4 at hy
    change G (1,x) = η.extend (startTime (s x))
    unfold G
    split
    · rename_i hs
      have he : s x = 1 := le_antisymm hs hx
      rw [ef x he,he]; norm_num [startTime,weight]
    · simp [startTime,k,w,max_eq_left (show 4*s x-7 ≤ 0 by linarith)]


/-- Interpolate the initial path times to the linear neck profile. The endpoints of the annulus stay at times 1/2 and 1/4 throughout. -/
lemma straighten (F : Model C T u v R L h f) (hh : 0 < h)
    (α : Path X u) (β : Path v Y) :
    let η := ((along C α).trans L).trans (along T β)
    ∃ K : C(unitInterval × S q,M), (∀ x, K (1,x) = f x) ∧
      (∀ x, radius u h x ≤ 1 → K (0,x) = f x) ∧
      (∀ x, 1 ≤ radius u h x → radius u h x ≤ 2 →
        K (0,x) = η.extend (startTime (radius u h x))) ∧
      (∀ x, 2 < radius u h x → ∀ t, K (t,x) = f x) := by
  intro η
  let s := radius u h
  have cs : Continuous s := radiusCont u hh
  let k := fun z : unitInterval × S q =>
    (1-z.1.val)*startTime (s z.2)+z.1.val*((3-s z.2)/4)
  have ck : Continuous k := by unfold k startTime weight; fun_prop
  have ef (x) (ha : 1 ≤ s x) (hb : s x ≤ 2) : η.extend ((3-s x)/4) = f x := by
    rw [neckValue F hh x ha hb]
    unfold η
    rw [Path.extend_trans_of_le_half _ _ (by linarith),
      Path.extend_trans_of_half_le _ _ (by linarith),
      show 2*(2*((3-s x)/4))-1 = 2-s x by ring]
  have edge (z : unitInterval × S q) (hz : s z.2 = 1 ∨ s z.2 = 2) :
      η.extend (k z) = f z.2 := by
    rw [← ef z.2 (by rcases hz with h|h <;> linarith) (by rcases hz with h|h <;> linarith)]
    congr 1
    rcases hz with he|he <;> norm_num [k,startTime,weight,he] <;> ring
  let g := fun z : unitInterval × S q => if s z.2 ≤ 2 then η.extend (k z) else f z.2
  have cg : Continuous g := continuous_if_le (cs.comp continuous_snd) continuous_const
    (η.continuous_extend.comp ck).continuousOn (f.continuous.comp continuous_snd).continuousOn
      (fun z hz => edge z (.inr hz))
  let K := fun z : unitInterval × S q => if s z.2 ≤ 1 then f z.2 else g z
  have cK : Continuous K := by
    apply continuous_if_le (cs.comp continuous_snd) continuous_const
      (f.continuous.comp continuous_snd).continuousOn cg.continuousOn
    intro z hz
    change s z.2 = 1 at hz
    unfold g
    rw [ite_eq_left (by linarith : s z.2 ≤ 2),edge z (.inl hz)]
    rfl
  refine ⟨⟨K,cK⟩,?_,fun x hx => ite_eq_left (show s x ≤ 1 from hx),?_,?_⟩
  · intro x
    change K (1,x) = _
    unfold K g
    split
    · rfl
    · split
      · rename_i ha hb
        simpa [k] using ef x (le_of_not_ge ha) hb
      · rfl
  · intro x ha hb
    change K (0,x) = η.extend (startTime (s x))
    unfold K g
    rw [ite_eq_left (show s x ≤ 2 from hb)]
    split
    · rename_i he
      simpa [k] using (edge (0,x) (.inl (le_antisymm he ha))).symm
    · simp [k]
  · intro x hx t
    change 2 < s x at hx
    change K (t,x) = _
    unfold K g
    rw [ite_eq_right (show ¬ s x ≤ 1 by linarith),ite_eq_right hx.not_ge]

lemma finishHomotopy (K H : C(unitInterval × S q,M))
    (hk : ∀ x, K (1,x) = f x) (h0 : ∀ x, H (0,x) = core B x)
    (h1 : ∀ x, H (1,x) = f x) (a : M)
    (he : ∀ t, K (t,X) = a) (hf : ∀ t, H (t,X) = a) :
    ∃ J : C(unitInterval × S q,M), (∀ x, J (0,x) = K (0,x)) ∧
      (∀ t, J (t,X) = a) ∧ (∀ x, J (1,x) = core B x) := by
  let A : C(S q,M) := K.comp ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  let P : A.Homotopy f := ⟨K,fun _ => rfl,hk⟩
  let Q : (ContinuousMap.mk (core B) (coreEmb B).continuous).Homotopy f := ⟨H,h0,h1⟩
  let D := P.trans Q.symm
  refine ⟨D.toContinuousMap,D.map_zero_left,?_,D.map_one_left⟩
  intro t
  change (P.trans Q.symm) (t,X) = _
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact he _
  · exact hf _


open BandRoundingSpec

theorem result : BandPinchSpec.result := by
  intro M q r hq _ C B T X Y u v R ε hu hv hR hdet α β ha hb L h hh f F H h0 h1 hx hX γ η
  refine ⟨?_,route F hh hu hv hR α β ha hb H h0 h1 hx hX γ⟩
  intro previous hadj
  obtain ⟨c,hc,cX,ci,co⟩ := sourceMap F hh α hu.2
  obtain ⟨b,bh,bi,bo⟩ := targetMap F hh β hR
  obtain ⟨ρ,d,hρ,hd,ed⟩ := signed hq u ε hdet b bh
  obtain ⟨G,g0,go',gi,gm⟩ := whisker F hh α β b bi bo
  obtain ⟨K,k1,ki,km,ko⟩ := straighten F hh α β
  have far := baseFar hh hu.2
  have fx : f X = core C X := (h1 X).symm.trans (hX 1)
  obtain ⟨J,j0,jx,j1⟩ := finishHomotopy K H k1 h0 h1 (core C X)
    (fun t => (ko X far t).trans fx) hX
  let s := radius u h
  have cs : Continuous s := radiusCont u hh
  refine ⟨η,hadj,u,ρ,hρ,{x | 3/2 < s x},{x | s x < 7/4},
    isOpen_lt continuous_const cs,isOpen_lt cs continuous_const,?_,?_,
    pairMap c,d,identityPush hc,hd,cX,?_,?_,G,J,?_,?_,?_,?_,jx,j1⟩
  · apply eq_univ_of_forall
    intro x
    change 3/2 < s x ∨ s x < 7/4
    by_cases e : 3/2 < s x
    · exact Or.inl e
    · exact Or.inr (by linarith)
  · change 3/2 < radius u h X
    linarith
  · intro x hs
    change radius u h x < 7/4 at hs
    change c x = X
    rw [ci x (by linarith),Path.extend_of_le_zero _ (by linarith)]
  · intro x hs
    change 3/2 < radius u h x at hs
    rw [ed,bo x (by linarith),Path.extend_of_one_le _ (by linarith)]
  · intro x
    rw [ed]; exact g0 x
  · intro x hs
    exact go' x (le_of_lt hs)
  · intro x hs
    change 3/2 < radius u h x at hs
    change J (0,x) = core C (c x)
    rw [j0]
    rcases le_or_gt (radius u h x) 2 with ht|ht
    · rw [km x (by linarith) ht,ci x ht]
      have e : startTime (radius u h x) = max 0 (4*radius u h x-7)/4 := by
        unfold startTime weight
        rw [min_eq_left (by linarith)]; ring
      have he : max 0 (4*radius u h x-7) ≤ 1 := max_le (by norm_num) (by linarith)
      rw [e,Path.extend_trans_of_le_half _ _ (by linarith),
        Path.extend_trans_of_le_half _ _ (by linarith),
        show 2*(2*(max 0 (4*radius u h x-7)/4)) = max 0 (4*radius u h x-7) by ring]
      rcases le_total 0 (4*radius u h x-7) with hz|hz
      · rw [max_eq_right hz]; rfl
      · rw [max_eq_left hz,Path.extend_zero,Path.extend_of_le_zero _ hz]
    · rw [ko x ht,co x ht.le]
  · intro x hs
    change radius u h x < 7/4 at hs
    rw [j0]
    rcases le_total (radius u h x) 1 with ht|ht
    · rw [ki x ht,gi x ht]
    · rw [km x ht (by linarith),gm x ht hs.le]

end IndexGeometry.TOP08.BandPinch

