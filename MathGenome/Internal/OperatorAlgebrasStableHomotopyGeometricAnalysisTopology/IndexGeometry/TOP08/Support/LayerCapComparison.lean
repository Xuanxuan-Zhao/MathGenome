import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandEndpointModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerCapComparison

noncomputable section
namespace IndexGeometry.TOP08.LayerCapComparison
open Geometry Surgery JointTopology.HandleData Set NormedSpace BandPinchSpec BandPinch
open BandEndpointModel
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {M : Space} {q r : ℕ}

/-- Local input for a band whose far end lies on a parametrized strip. -/
structure Patch (M : Space) (q r : ℕ) where
  C : Datum M q r
  T : Datum M q r
  B : S q → M
  u : S q
  v : S q
  Y : S q
  R : Orth q
  h : ℝ
  pos : 0 < h
  align : R u.val = v.val
  pole : Y.val = -v.val
  η : ℝ
  d : Ioo (0:ℝ) η
  P : S q × Ioo (0:ℝ) η → M
  cont : Continuous P
  A : Path (core C u) (P (v,d))
  Q : ∀ w, Path (core T w) (P (w,d))
  paths : Continuous (fun a : S q × I => Q a.1 a.2)
  l : ℝ
  τ : ℝ
  b : ℝ
  neg : l < 0
  K : S q × ℝ → M
  e : S q → ℝ
  F : V (q+1) → V (q+1)
  ck : ContinuousOn K (N u h ×ˢ Icc l 1)
  ce : Continuous e
  cf : Continuous F
  start : ∀ x ∈ N u h, K (x,l) = core C x ∧ e x ∈ Icc l 1
  axis : ∀ t : I, K (u,if t.val ≤ 1/2 then l*(1-2*t.val) else 2*t.val-1) = A t
  endStrip : ∀ x ∈ N u h, ∀ t ∈ Ioc τ 1, ∃ w : S q, w.val = R x.val ∧
    ∃ s : Ioo (0:ℝ) η, s.val = d.val + b*(1-t) ∧ K (x,t) = P (w,s)
  origin : F 0 = Y.val
  unchanged : ∀ x ∉ N u h, B x = core C x
  rings : ∀ (x : S q) (p : V (q+1)), ⟪u.val,p⟫_ℝ = 0 → x.val = ξ u p →
    (‖p‖ ∈ Icc (2*h) (3*h) → B x = core C x) ∧
    (‖p‖ ∈ Icc h (2*h) → B x = K (x,e x)) ∧
    (‖p‖ = 2*h → e x = l) ∧
    (‖p‖ = h → τ < e x ∧ F p = v.val + R p ∧
      (1+d.val)*‖F p‖-1 = d.val + b*(1-e x)) ∧
    (‖p‖ ≤ h → (p ≠ 0 → 0 < ⟪R p,F p⟫_ℝ) ∧
      ∃ w : S q, w.val = normalize (F p) ∧
        ∃ s : Ioo (0:ℝ) η, s.val = (1+d.val)*‖F p‖-1 ∧ B x = P (w,s))

namespace Patch
variable (D : Patch M q r)

abbrev ρ := distSlope D.u D.h
abbrev slope := read D.u
lemma continuousRadius : Continuous D.ρ :=
  (radiusCont D.u (by linarith [D.pos] : 0 < 2*D.h)).mul continuous_const

def cap := {x | D.ρ x ≤ D.h}
def band := {x | D.ρ x ∈ Icc D.h (2*D.h)}
def ring := {x | D.ρ x ∈ Icc (2*D.h) (3*D.h)}
def rest := {x | 3*D.h ≤ D.ρ x}

lemma bound (x : D.cap) : D.ρ x ≤ 3*D.h :=
  le_trans x.property (by linarith [D.pos] : D.h ≤ 3*D.h)

lemma continuousSlope {Z : Type} [TopologicalSpace Z] {f : Z → S q}
    (c : Continuous f) (b : ∀ z, D.ρ (f z) ≤ 3*D.h) :
    Continuous (fun z => D.slope (f z)) := by
  have e := continuous_subtype_val.comp c
  have i := (continuous_const (y := D.u.val)).inner (𝕜 := ℝ) e
  exact ((i.inv₀ fun z => (chart D.pos (b z)).1.ne').smul e).sub continuous_const

lemma capData (x : D.cap) :
    ⟪D.u.val,D.slope x⟫_ℝ = 0 ∧ ‖D.slope x‖ ≤ D.h ∧
    (D.slope x ≠ 0 → 0 < ⟪D.R (D.slope x),D.F (D.slope x)⟫_ℝ) ∧
    ∃ w : S q, w.val = normalize (D.F (D.slope x)) ∧
      ∃ s : Ioo (0:ℝ) D.η, s.val = (1+D.d.val)*‖D.F (D.slope x)‖-1 ∧ D.B x = D.P (w,s) := by
  obtain ⟨_,hp,hx,hn,_⟩ := chart D.pos (D.bound x)
  have le := hn.trans_le x.property
  exact ⟨hp,le,(D.rings _ _ hp hx).2.2.2.2 le⟩

/-- On a noncentral ray the bubble has nonnegative radial component,
while the given cap has strictly positive radial component. -/
def vector (z : I × D.cap) :=
  (1-z.1.val) • D.F (D.slope z.2) + z.1.val • bubble D.v D.R D.h (D.slope z.2)

lemma nonzero (z : I × D.cap) : D.vector z ≠ 0 := by
  obtain ⟨hp,hn,hf,_⟩ := D.capData z.2
  by_cases h0 : D.slope z.2 = 0
  · have e : D.vector z = D.Y.val := by
      simp only [vector,h0,D.origin,bubZero D.pos,← D.pole]
      module
    exact norm_ne_zero_iff.mp (by rw [e,unitNorm]; simp)
  rcases z.1.property.2.eq_or_lt with ht|ht
  · simp only [vector,ht,sub_self,zero_smul,one_smul,zero_add]
    exact norm_ne_zero_iff.mp (by rw [bubNorm D.pos D.align hp]; simp)
  have orth : ⟪D.R (D.slope z.2),D.v.val⟫_ℝ = 0 := by
    rw [← D.align,D.R.inner_map_map,real_inner_comm,hp]
  have ge : 0 ≤ ⟪D.R (D.slope z.2),bubble D.v D.R D.h (D.slope z.2)⟫_ℝ := by
    simp only [bubble,real_inner_smul_right,inner_add_right,orth,mul_zero,zero_add,
      real_inner_self_eq_norm_sq]
    have := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    positivity
  intro hz
  have gt := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) (hf h0))
    (mul_nonneg z.1.property.1 ge)
  rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,← vector,hz,
    inner_zero_right] at gt
  exact lt_irrefl _ gt

def direction (z : I × D.cap) : S q :=
  ⟨normalize (D.vector z),mem_sphere_zero_iff_norm.mpr (norm_normalize (D.nonzero z))⟩

lemma finalDirection (x : D.cap) :
    (D.direction (1,x)).val = bubble D.v D.R D.h (D.slope x) := by
  simp [direction,vector,normalize_eq_self_of_norm_eq_one (bubNorm D.pos D.align (D.capData x).1)]

def radial (z : I × D.cap) : Ioo (0:ℝ) D.η :=
  ⟨mix z.1.val ((1+D.d.val)*‖D.F (D.slope z.2)‖-1) D.d.val, by
    obtain ⟨_,_,_,_,_,s,hs,_⟩ := D.capData z.2
    rw [← hs]
    have m := BandEndpointModel.between z.1.property s.val D.d.val
    exact ⟨(lt_min s.property.1 D.d.property.1).trans_le m.1,
      m.2.trans_lt (max_lt s.property.2 D.d.property.2)⟩⟩

def sweep (z : I × D.cap) := D.P (D.direction z,D.radial z)
def retreat (z : I × D.cap) := (D.Q (D.direction (1,z.2))).symm z.1
def inner := run D.sweep D.retreat

lemma continuousInner : Continuous D.inner := by
  have c := D.continuousSlope (f := fun z : I × D.cap => z.2.val) (by fun_prop)
    (fun z => D.bound z.2)
  have f := D.cf.comp c
  have t : Continuous (fun z : I × D.cap => z.1.val) := by fun_prop
  have n := c.norm.pow 2
  have k := (continuous_const (y := D.h^2)).sub n
  have b : Continuous (fun z : I × D.cap => bubble D.v D.R D.h (D.slope z.2)) :=
    ((n.add (k.pow 2)).inv₀ (fun z => (denom D.pos (D.slope z.2)).ne')).smul
      (((n.sub (k.pow 2)).smul continuous_const).add
        ((continuous_const.mul k).smul (D.R.continuous.comp c)))
  have v : Continuous D.vector := ((continuous_const.sub t).smul f).add (t.smul b)
  have a : Continuous D.direction := (normCont v D.nonzero).subtype_mk _
  have d : Continuous D.radial := Continuous.subtype_mk
    (((continuous_const.sub t).mul ((continuous_const.mul f.norm).sub continuous_const)).add
      (t.mul continuous_const)) _
  refine runCont (D.cont.comp (a.prodMk d)) (D.paths.comp
    ((a.comp (continuous_const.prodMk continuous_snd)).prodMk
      (show Continuous (fun z : I × D.cap => unitInterval.symm z.1) by fun_prop))) ?_
  intro x
  have hd : D.radial (1,x) = D.d := Subtype.ext (by simp [radial,mix])
  change D.sweep (1,x) = D.retreat (0,x)
  simp [sweep,retreat,hd]

lemma innerStart (x : D.cap) : D.inner (0,x) = D.B x := by
  obtain ⟨_,_,_,w,hw,s,hs,e⟩ := D.capData x
  have a : D.direction (0,x) = w := Subtype.ext (by simp [direction,vector,hw])
  have d : D.radial (0,x) = s := Subtype.ext (by simp [radial,mix,hs])
  rw [inner,runZero,sweep,a,d,e]

/-- Shrink a slope, keeping its direction in the tangent plane. -/
def scale (x : S q) (hx : D.ρ x ≤ 3*D.h) :=
  BandPinch.ray D.u (D.slope x) (chart D.pos hx).2.1

lemma scaleAtOne (x : S q) (hx : D.ρ x ≤ 3*D.h) : D.scale x hx 1 = x := by
  apply Subtype.ext
  change ξ _ (1 • _) = _
  rw [one_smul]
  exact (chart D.pos hx).2.2.1.symm

lemma scaleAtZero (x : S q) (hx : D.ρ x ≤ 3*D.h) : D.scale x hx 0 = D.u := by
  exact Subtype.ext (by simp [scale,BandPinch.ray,ξ,fixedNorm])

lemma scaleIn (x : S q) (hx : D.ρ x ≤ 3*D.h) (t : I) :
    D.scale x hx (1-t.val) ∈ N D.u D.h := by
  obtain ⟨_,hp,_,hn,_⟩ := chart D.pos hx
  refine ⟨(1-t.val) • D.slope x,?_,?_,rfl⟩
  · rw [real_inner_smul_right,hp,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.property.1)).trans (hn.trans_le hx)

lemma continuousScale {Z : Type} [TopologicalSpace Z] {x : Z → S q} {a : Z → ℝ}
    (cx : Continuous x) (ca : Continuous a) (b : ∀ z, D.ρ (x z) ≤ 3*D.h) :
    Continuous (fun z => D.scale (x z) (b z) (a z)) := by
  have c : Continuous (fun z => D.u.val + a z • D.slope (x z)) :=
    continuous_const.add (ca.smul (D.continuousSlope cx b))
  exact (normCont c (fun z => norm_normalize_eq_one_iff.mp
    (unitNorm (D.scale _ (b z) (a z))))).subtype_mk _

lemma rimValue (x : D.cap) (hx : D.ρ x = D.h) (t : I) :
    D.sweep (t,x) = D.K (D.scale x (D.bound x) (1-t.val),mix t.val (D.e x) 1) := by
  obtain ⟨_,hp,he,hn,hm⟩ := chart D.pos (D.bound x)
  have rim := hn.trans hx
  obtain ⟨lo,vec,rad⟩ := (D.rings _ _ hp he).2.2.2.1 rim
  have hi := (D.start _ hm).2.2
  have m := BandEndpointModel.between t.property (D.e x) 1
  have ht : mix t.val (D.e x) 1 ∈ Ioc D.τ 1 :=
    ⟨(lt_min lo (lo.trans_le hi)).trans_le m.1,m.2.trans (max_le hi le_rfl)⟩
  obtain ⟨w,hw,s,hs,ek⟩ := D.endStrip _ (D.scaleIn x (D.bound x) t) _ ht
  have ev : D.vector (t,x) = D.R (D.u.val + (1-t.val) • D.slope x) := by
    simp only [vector,vec,bubRim D.pos D.v D.R rim,map_add,map_smul,D.align]
    module
  have ew : D.direction (t,x) = w := by
    apply Subtype.ext
    rw [hw]
    change normalize (D.vector (t,x)) = D.R (normalize (D.u.val + (1-t.val) • D.slope x))
    rw [ev,NormedSpace.normalize,NormedSpace.normalize,map_smul,D.R.norm_map]
  have es : D.radial (t,x) = s := by
    apply Subtype.ext
    simp only [radial,rad,hs,mix]
    ring
  rw [sweep,ek,ew,es]

/-- The axis parameter for the path from the old pole to the strip. -/
def parameter (t : I) := if t.val ≤ 1/2 then D.l*(1-2*t.val) else 2*t.val-1

lemma parameterMem (t : I) : D.parameter t ∈ Icc D.l 1 := by
  unfold parameter
  split
  · constructor <;> nlinarith [D.neg,t.property.1]
  constructor <;> linarith [D.neg,t.property.2]

lemma parameterCont : Continuous D.parameter := by
  apply continuous_if_le continuous_subtype_val continuous_const
  · fun_prop
  · fun_prop
  intro t e
  change t.val = 1/2 at e
  rw [e]; ring

lemma bandBound (x : D.band) : D.ρ x ≤ 3*D.h :=
  x.property.2.trans (by linarith [D.pos])

def progress (x : D.band) : I :=
  ⟨(2*D.h-D.ρ x)/D.h,div_nonneg (sub_nonneg.mpr x.property.2) D.pos.le,
    (div_le_iff₀ D.pos).mpr (by linarith [x.property.1])⟩

def joinPath := D.A.trans (D.Q D.v).symm

/-- Stop at the end of A during the contraction. The second stage
releases the remainder of the path at the same rate as the cap. -/
def contraction (z : I × D.band) :=
  D.K (D.scale z.2 (D.bandBound z.2) (1-z.1.val),
    mix z.1.val (D.e z.2) (D.parameter (first (D.progress z.2))))
def release (z : I × D.band) :=
  D.joinPath.extend (min (D.progress z.2).val ((1+z.1.val)/2))
def middle := run D.contraction D.release

lemma middleCont : Continuous D.middle := by
  have x : Continuous (fun z : I × D.band => z.2.val) := by fun_prop
  have t : Continuous (fun z : I × D.band => z.1.val) := by fun_prop
  have p : Continuous (fun z : I × D.band => D.progress z.2) :=
    ((continuous_const.sub (D.continuousRadius.comp x)).div_const _).subtype_mk _
  have cf : Continuous first := by unfold first; fun_prop
  apply runCont
  · have cs := D.continuousScale x (continuous_const (y := (1:ℝ)) |>.sub t)
      (fun z => D.bandBound z.2)
    have ct := ((continuous_const (y := (1:ℝ)) |>.sub t).mul (D.ce.comp x)).add
      (t.mul (D.parameterCont.comp (cf.comp p)))
    refine D.ck.comp_continuous (cs.prodMk ct) ?_
    intro z
    have hx := (D.start _ (chart D.pos (D.bandBound z.2)).2.2.2.2).2
    have hy := D.parameterMem (first (D.progress z.2))
    have m := BandEndpointModel.between z.1.property (D.e z.2) (D.parameter (first (D.progress z.2)))
    exact ⟨D.scaleIn _ (D.bandBound z.2) z.1,(le_min hx.1 hy.1).trans m.1,m.2.trans (max_le hx.2 hy.2)⟩
  · exact D.joinPath.continuous_extend.comp ((continuous_subtype_val.comp p).min
      ((continuous_const.add t).div_const _))
  intro a
  simp only [contraction,show (1:I).val = 1 from rfl,sub_self,D.scaleAtZero,mix,zero_mul,one_mul,
    zero_add,parameter,D.axis,release,show (0:I).val = 0 from rfl,add_zero,joinPath]
  rw [Path.extend_trans_of_le_half _ _ (min_le_right _ _)]
  change D.A (first (D.progress a)) = D.A (projIcc 0 1 zero_le_one (2 * min (D.progress a).val (1/2)))
  apply congrArg D.A
  apply Subtype.ext
  simp only [first,coe_projIcc]
  rcases le_total (D.progress a).val (1/2) with e|e
  · rw [min_eq_left e]
  rw [min_eq_right e,min_eq_left (show 1 ≤ 2*(D.progress a).val by linarith)]
  norm_num

lemma innerMatch (t : I) (x : S q) (a : x ∈ D.cap) (b : x ∈ D.band) :
    D.inner (t,⟨x,a⟩) = D.middle (t,⟨x,b⟩) := by
  have e : D.ρ x = D.h := le_antisymm a b.1
  have p : D.progress ⟨x,b⟩ = 1 := by
    apply Subtype.ext
    change (2*D.h-D.ρ x)/D.h = 1
    rw [div_eq_iff D.pos.ne']; linarith
  unfold inner middle run
  split
  · rw [D.rimValue ⟨x,a⟩ e,contraction,p]
    norm_num [first,coe_projIcc,parameter]
  · have hv : D.direction (1,⟨x,a⟩) = D.v :=
      Subtype.ext ((D.finalDirection _).trans
        (bubRim D.pos _ _ ((chart D.pos (D.bound ⟨x,a⟩)).2.2.2.1.trans e)))
    let j := second t
    rw [retreat,release,hv,p]
    change (D.Q D.v).symm j = D.joinPath.extend (min 1 ((1+j.val)/2))
    rw [min_eq_right (by linarith [j.property.2] : (1+j.val)/2 ≤ 1),joinPath,
      Path.extend_trans_of_half_le _ _ (by linarith [j.property.1]),
      show 2*((1+j.val)/2)-1 = j.val by ring,Path.extend_extends']

def weightAt (z : I × D.ring) :=
  mix (first z.1).val 1 ((D.ρ z.2-2*D.h)/D.h)

def annular (z : I × D.ring) :=
  core D.C (D.scale z.2 z.2.property.2 (D.weightAt z))

lemma annularCont : Continuous D.annular := by
  have x : Continuous (fun z : I × D.ring => z.2.val) := by fun_prop
  have f : Continuous first := by unfold first; fun_prop
  have t := continuous_subtype_val.comp (f.comp (continuous_fst (Y := ↥D.ring)))
  have c : Continuous D.weightAt :=
    ((continuous_const.sub t).mul continuous_const).add
      (t.mul (((D.continuousRadius.comp x).sub continuous_const).div_const _))
  exact (coreEmb D.C).continuous.comp (D.continuousScale x c (fun z => z.2.property.2))

lemma annularMatch (t : I) (x : S q) (a : x ∈ D.band) (b : x ∈ D.ring) :
    D.middle (t,⟨x,a⟩) = D.annular (t,⟨x,b⟩) := by
  have e : D.ρ x = 2*D.h := le_antisymm a.2 b.1
  have p : D.progress ⟨x,a⟩ = 0 := Subtype.ext (by simp [progress,e])
  have w : D.weightAt (t,⟨x,b⟩) = 1-(first t).val := by simp [weightAt,e,mix]
  obtain ⟨_,hp,hx,hn,_⟩ := chart D.pos (show D.ρ x ≤ 3*D.h from b.2)
  have he := (D.rings _ _ hp hx).2.2.1 (hn.trans e)
  rw [annular,w,middle,run]
  split
  · have l : mix (first t).val (D.e x) (D.parameter (first 0)) = D.l := by
      norm_num [he,parameter,first,coe_projIcc,mix]
      ring
    rw [contraction,p,l,(D.start _ (D.scaleIn x b.2 (first t))).1]
  · next ht =>
      have one : first t = 1 := by
        apply Subtype.ext
        simp only [first,coe_projIcc,show (1:I).val = 1 from rfl]
        rw [min_eq_left (by linarith : 1 ≤ 2*t.val),max_eq_right zero_le_one]
      rw [release,p,one,show (1:I).val = 1 from rfl,sub_self,D.scaleAtZero,show (0:I).val = 0 from rfl,
        min_eq_left (by linarith [(second t).property.1] : 0 ≤ (1+(second t).val)/2),
        Path.extend_zero]

lemma restMatch (t : I) (x : S q) (a : x ∈ D.ring) (b : x ∈ D.rest) :
    D.annular (t,⟨x,a⟩) = core D.C x := by
  have e : D.ρ x = 3*D.h := le_antisymm a.2 b
  have w : D.weightAt (t,⟨x,a⟩) = 1 := by
    unfold weightAt mix
    rw [e,show 3*D.h-2*D.h = D.h by ring,div_self D.pos.ne']
    ring
  rw [annular,w,D.scaleAtOne]

/-- Record the four restrictions separately so that the boundary values
can be read from either side of each seam. -/
structure Fits (H : C(I × S q,M)) : Prop where
  onCap : ∀ t (x : D.cap), H (t,x.val) = D.inner (t,x)
  onBand : ∀ t (x : D.band), H (t,x.val) = D.middle (t,x)
  onRing : ∀ t (x : D.ring), H (t,x.val) = D.annular (t,x)
  onRest : ∀ t x, x ∈ D.rest → H (t,x) = core D.C x

lemma existsTrack : ∃ H, D.Fits H := by
  have a : IsClosed D.cap := isClosed_le D.continuousRadius continuous_const
  have b : IsClosed D.band := isClosed_Icc.preimage D.continuousRadius
  have c : IsClosed D.ring := isClosed_Icc.preimage D.continuousRadius
  have d : IsClosed D.rest := isClosed_le continuous_const D.continuousRadius
  obtain ⟨L,cl,capL,bandL⟩ := glue a b _ _ D.continuousInner D.middleCont D.innerMatch
  obtain ⟨U,cu,ringU,restU⟩ := glue c d _ (fun z => core D.C z.2.val) D.annularCont
    ((coreEmb D.C).continuous.comp (continuous_subtype_val.comp continuous_snd)) D.restMatch
  have cover (x : S q) : x ∈ (D.cap ∪ D.band) ∪ (D.ring ∪ D.rest) := by
    simp only [cap,band,ring,rest,mem_union,mem_ofPred_eq,mem_Icc]
    grind
  have agree (t : I) (x : S q) (i : x ∈ D.cap ∪ D.band) (j : x ∈ D.ring ∪ D.rest) :
      L (t,⟨x,i⟩) = U (t,⟨x,j⟩) := by
    have both : x ∈ D.band ∧ x ∈ D.ring := by
      have := D.pos
      simp only [cap,band,ring,rest,mem_union,mem_ofPred_eq,mem_Icc] at i j ⊢
      grind
    exact (bandL t ⟨x,i⟩ both.1).trans
      ((D.annularMatch t x both.1 both.2).trans (ringU t ⟨x,j⟩ both.2).symm)
  obtain ⟨G,cg,left,right⟩ := glue (a.union b) (c.union d) L U cl cu agree
  let inc := fun x => (⟨x,cover x⟩ : ↥((D.cap ∪ D.band) ∪ (D.ring ∪ D.rest)))
  have ci : Continuous inc := continuous_id.subtype_mk _
  let H : C(I × S q,M) := ⟨fun z => G (z.1,inc z.2),
    cg.comp (continuous_fst.prodMk (ci.comp continuous_snd))⟩
  refine ⟨H,⟨?_,?_,?_,?_⟩⟩
  · intro t x
    exact (left t (inc x) (.inl x.property)).trans (capL t ⟨x.val,.inl x.property⟩ x.property)
  · intro t x
    exact (left t (inc x) (.inr x.property)).trans (bandL t ⟨x.val,.inr x.property⟩ x.property)
  · intro t x
    exact (right t (inc x) (.inl x.property)).trans (ringU t ⟨x.val,.inl x.property⟩ x.property)
  · intro t x hx
    exact (right t (inc x) (.inr hx)).trans (restU t ⟨x,.inr hx⟩ hx)

lemma fixed {H : C(I × S q,M)} (g : D.Fits H) (t : I) (x : S q) (hx : x ∉ N D.u D.h) :
    H (t,x) = core D.C x :=
  g.onRest t x (le_of_not_ge fun h => hx (chart D.pos h).2.2.2.2)

lemma initialValue {H : C(I × S q,M)} (g : D.Fits H) (x : S q) : H (0,x) = D.B x := by
  by_cases h : x ∈ N D.u D.h
  · obtain ⟨p,hp,hn,hx⟩ := h
    have e : D.ρ x = ‖p‖ := distance D.pos hp hx hn
    have f := D.rings x p hp hx
    rcases le_total ‖p‖ D.h with i|i
    · let a : D.cap := ⟨x,e.trans_le i⟩
      exact (g.onCap 0 a).trans (D.innerStart a)
    rcases le_total ‖p‖ (2*D.h) with j|j
    · let a : D.band := ⟨x,i.trans_eq e.symm,e.trans_le j⟩
      refine (g.onBand 0 a).trans (Eq.trans ?_ (f.2.1 ⟨i,j⟩).symm)
      simp [middle,contraction,mix,D.scaleAtOne,a]
    let a : D.ring := ⟨x,j.trans_eq e.symm,e.trans_le hn⟩
    refine (g.onRing 0 a).trans (Eq.trans ?_ (f.1 ⟨j,hn⟩).symm)
    have w : D.weightAt (0,a) = 1 := by norm_num [weightAt,first,coe_projIcc,mix]
    rw [annular,w,D.scaleAtOne]
  exact (D.fixed g 0 x h).trans (D.unchanged x h).symm

def endpoint (H : C(I × S q,M)) : C(S q,M) :=
  ⟨fun x => H (1,x),H.continuous.comp (continuous_const.prodMk continuous_id)⟩

lemma finalValue {H : C(I × S q,M)} (g : D.Fits H) :
    Model D.C D.T D.u D.v D.R D.joinPath D.h (endpoint H) := by
  refine ⟨D.fixed g 1,?_,?_,?_⟩
  · intro x p hp hx hn
    have e : D.ρ x = ‖p‖ := distance D.pos hp hx hn.2
    let a : D.ring := ⟨x,hn.1.trans_eq e.symm,e.trans_le hn.2⟩
    refine ⟨D.scale x a.property.2 (D.weightAt (1,a)),?_,g.onRing 1 a⟩
    change ξ D.u (D.weightAt (1,a) • D.slope x) = _
    have w : D.weightAt (1,a) = (‖p‖-2*D.h)/D.h := by
      norm_num [weightAt,first,coe_projIcc,mix,a,e]
    rw [w,slope,(recover hp hx).2]
  · intro x p hp hx hn
    have e : D.ρ x = ‖p‖ := distance D.pos hp hx (hn.2.trans (by linarith [D.pos]))
    let a : D.band := ⟨x,hn.1.trans_eq e.symm,e.trans_le hn.2⟩
    refine ⟨D.progress a,by simp [progress,a,e],(g.onBand 1 a).trans ?_⟩
    rw [middle,runOne,release,show (1:I).val = 1 from rfl,show (1+1:ℝ)/2 = 1 by norm_num,
      min_eq_left (D.progress a).property.2,Path.extend_extends']
  · intro x p hp hx hn
    have e : D.ρ x = ‖p‖ := distance D.pos hp hx (hn.trans (by linarith [D.pos]))
    let a : D.cap := ⟨x,e.trans_le hn⟩
    refine ⟨D.direction (1,a),?_,(g.onCap 1 a).trans ?_⟩
    · exact (D.finalDirection a).trans (congrArg (bubble D.v D.R D.h) (recover hp hx).2)
    simp [inner,retreat]

lemma poleValues {H : C(I × S q,M)} (g : D.Fits H) :
    D.B D.u = D.P (D.Y,D.d) ∧ ∀ t, ∃ s, H (t,D.u) = D.Q D.Y s := by
  have e : D.ρ D.u = ‖(0 : V (q+1))‖ :=
    distance D.pos (by simp) (by simp [ξ,fixedNorm]) (by simp; linarith [D.pos])
  let a : D.cap := ⟨D.u,e.trans_le (by rw [norm_zero]; exact D.pos.le)⟩
  have p : D.slope a = 0 := by simp [a,slope,BandEndpointModel.read,BandPinch.self]
  have ang (t : I) : D.direction (t,a) = D.Y := by
    have vec : D.vector (t,a) = D.Y.val := by
      simp only [vector,p,D.origin,bubZero D.pos,← D.pole]
      module
    exact Subtype.ext (by simp [direction,vec,fixedNorm])
  have constant (t : I) : D.sweep (t,a) = D.P (D.Y,D.d) := by
    have h : D.radial (t,a) = D.d := by
      apply Subtype.ext
      simp only [radial,p,D.origin,unitNorm,mix]
      ring
    rw [sweep,ang,h]
  constructor
  · exact (D.innerStart a).symm.trans ((runZero _ _ a).trans (constant 0))
  intro t
  change ∃ s, H (t,a.val) = _
  rw [g.onCap t a,inner,run]
  split
  · exact ⟨1,(constant _).trans (D.Q D.Y).target.symm⟩
  · exact ⟨unitInterval.symm (second t),by rw [retreat,ang]; rfl⟩

end Patch

theorem compare : LayerCapComparisonSpec.result := by
  intro q r M _hq _hr C T B _cB u v Y R h pos align pole η d hd P cont A Q paths
    l τ b neg _hτ _hb K e F ck ce cf start axis tip origin off rings
  let D : Patch M q r := ⟨C,T,B,u,v,Y,R,h,pos,align,pole,η,⟨d,hd⟩,P,cont,A,Q,paths,
    l,τ,b,neg,K,e,F,ck,ce,cf,start,axis,tip,origin,off,rings⟩
  obtain ⟨H,g⟩ := D.existsTrack
  obtain ⟨center,track⟩ := D.poleValues g
  exact ⟨center,Patch.endpoint H,H,D.finalValue g,D.initialValue g,fun _ => rfl,D.fixed g,track⟩

end IndexGeometry.TOP08.LayerCapComparison
