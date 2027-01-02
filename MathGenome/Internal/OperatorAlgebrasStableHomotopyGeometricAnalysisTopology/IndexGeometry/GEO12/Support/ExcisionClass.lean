import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ExcisionClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ExcisionGluing

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec IndexGeometry.TOP05.BundleKSpec
open scoped unitInterval Manifold ContDiff Topology OnePoint
namespace IndexGeometry.GEO12.Excision
open D01_02 SymbolSpec LocalTripleSpec
open Support.SymbolTriples Support.BundlePairs
open BundleGroup Transport GluingSpec
set_option maxHeartbeats 1800000

/- The framed pullback and descent argument is adapted from the supplied D01.02
   draft. Keep it local to this comparison so the parent can import the result. -/
namespace Comparison
variable {X : Type} [TopologicalSpace X] {M : Manifold}
namespace Framing
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  {G : PlaneBundle ℂ Y} {n : ℕ} {W : Set Y}
  (r : Identification (single G) (single (PlaneBundle.trivial ℂ Y n)) (inc W) (inc W))
  {A : Set X} {f : C(X,Y)} {E : PlaneBundle ℂ X}
  (l : Identification (single E) (single G) (ContinuousMap.id X) f)
  (hf : Set.MapsTo f A W)

def frameTriple : Triple A :=
  ofBundles E (.trivial ℂ X n) {
    e := fun x => (l.e x.val).trans (r.e ⟨f x.val,hf x.property⟩)
    cont := by
      intro T _ b v hv
      let p : C(A,W) := ⟨fun x => ⟨f x.val,hf x.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
      let u := (inc A).comp b
      exact (trivialGood n u u.continuous _).mpr
        ((trivialGood n (f.comp u) (f.comp u).continuous _).mp
          (r.cont (p.comp b) _ (l.cont u v hv)))
    back := by
      intro T _ b v hv
      let p : C(A,W) := ⟨fun x => ⟨f x.val,hf x.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
      let u := (inc A).comp b
      exact l.back u _ (r.back (p.comp b) _
        ((trivialGood n (f.comp u) (f.comp u).continuous _).mpr
          ((trivialGood n u u.continuous _).mp hv))) }

def pullId (G : PlaneBundle ℂ Y) (f : C(X,Y)) :
    Identification (single (G.pullback f)) (single G) (ContinuousMap.id X) f where
  e _ := LinearEquiv.refl _ _
  cont := by intro T _ b v hv; exact (pull_cont G f b b.continuous _).mp hv
  back := by intro T _ b v hv; exact (pull_cont G f b b.continuous _).mpr hv

def alongPull {Z : Type} [TopologicalSpace Z] (g : C(Z,X)) :
    Identification (single ((E.pullback g))) (single G) (ContinuousMap.id Z) (f.comp g) where
  e x := l.e (g x)
  cont := by
    intro T _ b v hv
    exact l.cont (g.comp b) _ ((pull_cont E g b b.continuous _).mp hv)
  back := by
    intro T _ b v hv
    exact (pull_cont E g b b.continuous _).mpr (l.back (g.comp b) _ hv)

lemma restriction {B : Set Z} (g : C(Z,Y)) (hg : Set.MapsTo g B W)
    (u : C(X,Z)) (hu : Set.MapsTo u A B) (eq : f = g.comp u) :
    IsRestriction (frameTriple r l hf) (frameTriple r (pullId G g) hg) u hu := by
  subst f
  refine ⟨⟨l.e,?_,?_⟩,⟨fun _ => LinearEquiv.refl _ _,?_,?_⟩,fun _ _ => rfl⟩
  · intro T _ b v hv
    exact (pull_cont G g _ (u.comp b).continuous _).mpr (l.cont b v hv)
  · intro T _ b v hv
    exact l.back b _ ((pull_cont G g _ (u.comp b).continuous _).mp hv)
  · intro T _ b v hv
    exact (trivialGood n _ (u.comp b).continuous _).mpr ((trivialGood n b b.continuous _).mp hv)
  · intro T _ b v hv
    exact (trivialGood n b b.continuous _).mpr ((trivialGood n _ (u.comp b).continuous _).mp hv)

lemma homotopy {g : C(X,Y)} {F : PlaneBundle ℂ X}
    (k : Identification (single F) (single G) (ContinuousMap.id X) g)
    (hg : Set.MapsTo g A W)
    (H : C(X × I,Y)) (h : ∀ x ∈ A, ∀ t, H (x,t) ∈ W)
    (h0 : f = H.comp (endpoint X 0)) (h1 : g = H.comp (endpoint X 1)) :
    Rel (frameTriple r l hf) (frameTriple r k hg) := by
  have hh : Set.MapsTo H ((Prod.fst : X × I → X) ⁻¹' A) W := fun x hx => h x.1 hx x.2
  exact .path ⟨_,restriction r l hf H hh _ (fun _ a => a) h0,
    restriction r k hg H hh _ (fun _ a => a) h1⟩
end Framing

namespace Framing
open GluingSpec
variable {Y : Type} [TopologicalSpace Y] {G : PlaneBundle ℂ Y} {n : ℕ} {W : Set Y}
  (r : Identification (single G) (single (PlaneBundle.trivial ℂ Y n)) (inc W) (inc W))
  {A : Set X}

lemma point_eq {Z : Type} [TopologicalSpace Z] (k : C(Z,Y))
    {x y : Z} (hx : k x ∈ W) (hy : k y ∈ W) (e : x = y) (v : G.Fiber (k x)) :
    (G.pullback k).point x v = (G.pullback k).point y
      ((r.e ⟨k y,hy⟩).symm (r.e ⟨k x,hx⟩ v)) := by
  subst y
  exact congrArg ((G.pullback k).point x) ((r.e ⟨k x,hx⟩).symm_apply_apply v).symm

variable [CompactSpace X] [T2Space X]
lemma descends (h : IsClosed A) (k : C(pairSpace A h,Y))
    (hk : k (pairSpace A h).point ∈ W)
    (hf : Set.MapsTo (k.comp (collapse A h)) A W) :
    Descends h (frameTriple r (alongPull (pullId G k) (collapse A h)) hf)
      (G.pullback k) n := by
  refine ⟨.trivial ℂ X 0, Gluing.dropZero (G.pullback k) (collapse A h),
    Gluing.dropZeroTrivial X n,(r.e ⟨_,hk⟩).symm,?_⟩
  intro x v
  exact point_eq r k (hf x.property) hk (Gluing.collapse_on h x) v.1

end Framing
section
variable {C : SymbolSpec.Model M} (B : Ambient M C)
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable [T2Space C.V.Total] [LocallyCompactSpace C.V.Total] [CompactSpace (Ball C)]

omit [T2Space C.V.Total] [LocallyCompactSpace C.V.Total] [CompactSpace (Ball C)] in
lemma radialOpen (hm : Closed M) :
    Topology.IsOpenEmbedding B.radial ∧ Set.range B.radial = (A C)ᶜ := by
  obtain ⟨_,_,_,_,j,hj,hr,he,_⟩ := Support.SymbolTriples.comparison hm C
  have eq : B.radial = j := funext fun x => Subtype.ext ((B.formula x).trans (he x).symm)
  rw [eq]
  exact ⟨hj,hr⟩

lemma pulledClass (hm : Closed M) {j : Y → C.V.Total}
    {e : compactSupport 0 Y →+ compactSupport 0 C.V.Total}
    (he : ExtendsByZero j e) (z : compactSupport 0 Y) (G : PlaneBundle ℂ (OnePoint Y))
    (n : ℕ) (hz : z.val = ofBundle G - ofBundle (.trivial ℂ (OnePoint Y) n)) :
    ∃ k : C(pairSpace (A C) B.closed,OnePoint Y),
      k (pairSpace (A C) B.closed).point = OnePoint.infty ∧
      (∀ y, k (collapse (A C) B.closed (B.radial (j y))) = ↑y) ∧
      (∀ x, x ∉ Set.range (B.radial ∘ j) → k (collapse (A C) B.closed x) = OnePoint.infty) ∧
      (B.e (e z)).val = ofBundle (G.pullback k) -
        ofBundle (.trivial ℂ (pairSpace (A C) B.closed) n) := by
  obtain ⟨c,p,hc,hc',hp,he⟩ := he
  let d : C(pairSpace (A C) B.closed,OnePoint C.V.Total) := ⟨B.d,B.d.continuous⟩
  let k := c.comp d
  refine ⟨k,?_,?_,?_,?_⟩
  · change c (B.d _) = _
    rw [B.infinity]
    exact hc' _ (by simp)
  · intro y
    change c (B.d _) = _
    rw [B.interior,hc]
  · intro x hx
    apply hc'
    rintro ⟨y,hy⟩
    have h := B.d.injective ((B.interior (j y)).trans hy)
    by_cases ha : x ∈ A C
    · rw [Gluing.collapse_on B.closed ⟨x,ha⟩] at h
      have h' := congrArg B.d h
      rw [B.interior,B.infinity] at h'
      simp at h'
    · have hr : x ∈ Set.range B.radial := by
        rw [(radialOpen B hm).2]; exact ha
      obtain ⟨v,rfl⟩ := hr
      have h' := congrArg B.d h
      rw [B.interior,B.interior] at h'
      exact hx ⟨y,congrArg B.radial (OnePoint.coe_injective h')⟩
  · let _ := Gluing.compactPair B.closed
    let _ := Gluing.hausdorffPair B.closed
    obtain ⟨q,hq,_⟩ := BundleGroup.pull d
    have h := BundleGroup.composition d c q p hq hp
    let F := PlaneBundle.trivial ℂ (OnePoint Y) n
    have hz' : (e z).val = ofBundle (G.pullback c) - ofBundle (F.pullback c) := by
      rw [he,hz,map_sub,hp,hp]
    rw [B.pull _ _ _ hz']
    change ofBundle ((G.pullback c).pullback d) - ofBundle ((F.pullback c).pullback d) = _
    rw [← hq,← hq,← hp,← hp]
    exact congrArg₂ (· - ·) (h G) ((h F).trans (BundleK.ofBundle_iso (Gluing.pullTrivial k n)))
end
end Comparison

namespace Change
open Topology
variable {U M N : Manifold} {C : SymbolSpec.Model M} {D : SymbolSpec.Model N}
  {i : Inclusion U M} {j : Inclusion U N}
  [TopologicalSpace (Covectors U)] [T2Space (Covectors U)] [LocallyCompactSpace (Covectors U)]

abbrev Patch (D : SymbolSpec.Model N) (j : Inclusion U N) :=
  {v : Covectors U // Thom.normSq D.V D.g (lift D j v) ≤ 1}

def disk (v : Patch D j) : Ball D := ⟨lift D j v.val,v.property⟩

lemma diskRange : Set.range (disk (D := D) (j := j)) = πd D ⁻¹' Set.range j.f := by
  ext d
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val.1,rfl⟩
  · obtain ⟨⟨n,⟨⟨y,hy⟩,w⟩⟩,hd⟩ := d
    subst n
    rintro ⟨x,hx⟩
    change j.f x = y at hx
    subst y
    obtain ⟨ξ,rfl⟩ := ((pushEquiv j x).trans (D.dual _).symm).surjective w
    exact ⟨⟨⟨x,ξ⟩,hd⟩,rfl⟩

lemma diskOpen (hj : IsOpenEmbedding (lift D j)) :
    IsOpenEmbedding (disk (D := D) (j := j)) :=
  ⟨IsEmbedding.of_comp ((hj.continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val (hj.isEmbedding.comp IsEmbedding.subtypeVal),
    by rw [diskRange]; exact j.embedding.isOpen_range.preimage (πd D).continuous⟩

lemma baseCont (hj : IsOpenEmbedding (lift D j)) :
    Continuous (fun v : Patch D j => v.val.1) :=
  j.embedding.isEmbedding.continuous_iff.mpr ((πd D).continuous.comp (diskOpen hj).continuous)

variable (C i)
/- Invert radial compression in D and compress again in C. Cancelling the
   common factor gives a formula defined even on the unit sphere. -/
def denom (v : Patch D j) := 1 - rad D (lift D j v.val) + rad C (lift C i v.val)

lemma nonzero (v : Patch D j) (h : disk v ∈ A D) : v.val.2 ≠ 0 := by
  intro e
  apply LocalTriple.Rays.ray_ne D ⟨disk v,h⟩
  change D.dual _ ((D.dual _).symm (push j _ v.val.2)) = _
  rw [LinearEquiv.apply_symm_apply,e]
  exact map_zero (pushEquiv j _)

lemma pos (v : Patch D j) : 0 < denom C i v := by
  by_cases h : disk v ∈ A D
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (rad_le D _ v.property))
      (Real.sqrt_pos.mpr (RadialSeams.positive C _ _ (push_ne i _ (nonzero v h))))
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ((rad_lt D _).mpr
      (lt_of_le_of_ne v.property h))) (Real.sqrt_nonneg _)

def move (v : Patch D j) : Ball C :=
  ⟨scale C.V (denom C i v)⁻¹ (lift C i v.val), by
    have h := pos C i v
    have a : rad C (scale C.V (denom C i v)⁻¹ (lift C i v.val)) ≤ 1 := by
      rw [rad_scale _ _ (inv_pos.mpr h).le,inv_mul_le_iff₀ h,mul_one]
      exact le_add_of_nonneg_left (sub_nonneg.mpr (rad_le D _ v.property))
    have b := Real.sq_sqrt (nonneg C (scale C.V (denom C i v)⁻¹ (lift C i v.val)))
    exact b.symm.le.trans ((pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2).trans_eq (one_pow _))⟩

lemma moveCont (hi : Continuous (lift C i)) (hj : Continuous (lift D j)) :
    Continuous (move C i (D := D) (j := j)) := by
  have c := hi.comp (continuous_subtype_val (p := fun v => Thom.normSq D.V D.g (lift D j v) ≤ 1))
  have d : Continuous (denom C i (D := D) (j := j)) :=
    (continuous_const.sub ((rad_cont D).comp (hj.comp continuous_subtype_val))).add
      ((rad_cont C).comp c)
  exact (scale_cont C.V _ _ (d.inv₀ (fun v => (pos C i v).ne')) c).subtype_mk _

lemma sphere (v : Patch D j) (h : disk v ∈ A D) : move C i v ∈ A C := by
  have e : rad D (lift D j v.val) = 1 := (congrArg Real.sqrt
    (show Thom.normSq D.V D.g (lift D j v.val) = 1 from h)).trans Real.sqrt_one
  have a : rad C (move C i v).val = 1 := by
    change rad C (scale C.V _ _) = 1
    rw [rad_scale _ _ (inv_pos.mpr (pos C i v)).le]
    have b := pos C i v
    unfold denom at *
    rw [e,sub_self,zero_add] at b ⊢
    exact inv_mul_cancel₀ b.ne'
  exact (Real.sq_sqrt (nonneg C (move C i v).val)).symm.trans (by rw [show Real.sqrt _ = 1 from a,one_pow])

def compress (R : Ambient N D) (j : Inclusion U N) (y : Covectors U) : Patch D j :=
  ⟨⟨y.1,(1 + rad D (lift D j y))⁻¹ • y.2⟩, by
    have h := (shrink D (lift D j y)).le
    convert h using 2
    change D.V.point _ ((D.dual _).symm (pushEquiv j _ ((1 + rad D (lift D j y))⁻¹ • y.2))) = D.V.point _ ((1 + rad D (lift D j y))⁻¹ • _)
    rw [map_smul,map_smul]
    rfl⟩

lemma lift_scale (v : Covectors U) (t : ℝ) :
    lift C i ⟨v.1,t • v.2⟩ = scale C.V t (lift C i v) := by
  change C.V.point _ ((C.dual _).symm (pushEquiv i _ (t • v.2))) = C.V.point _ (t • _)
  rw [map_smul,map_smul]
  rfl

lemma diskCompress (R : Ambient N D) (y : Covectors U) :
    disk (compress R j y) = R.radial (lift D j y) :=
  Subtype.ext ((lift_scale D j y _).trans (R.formula (lift D j y)).symm)

lemma moveCompress (B : Ambient M C) (R : Ambient N D) (y : Covectors U) :
    move C i (compress R j y) = B.radial (lift C i y) := by
  let t := (1 + rad D (lift D j y))⁻¹
  have ht : 0 < t := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))
  have a : denom C i (compress R j y) = t * (1 + rad C (lift C i y)) := by
    change 1 - rad D (lift D j ⟨y.1,t • y.2⟩) + rad C (lift C i ⟨y.1,t • y.2⟩) = _
    rw [lift_scale D j y,lift_scale C i y,rad_scale _ _ ht.le,rad_scale _ _ ht.le]
    have h : t * (1 + rad D (lift D j y)) = 1 :=
      inv_mul_cancel₀ (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
    linarith
  apply Subtype.ext
  rw [B.formula]
  change scale C.V (denom C i (compress R j y))⁻¹ (lift C i ⟨y.1,t • y.2⟩) =
    scale C.V (1 + rad C (lift C i y))⁻¹ (lift C i y)
  rw [a,lift_scale C i y]
  have aux (w : C.V.Total) (s : ℝ) :
      scale C.V (t*s)⁻¹ (scale C.V t w) = scale C.V s⁻¹ w := by
    obtain ⟨n,x,u⟩ := w
    change (⟨n,⟨x,(t*s)⁻¹ • t • u⟩⟩ : C.V.Total) = ⟨n,⟨x,s⁻¹ • u⟩⟩
    rw [smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]
  exact aux _ _
end Change

namespace Patchwork
open Topology
variable {X Y Z T : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace T] {E : PlaneBundle ℂ X} {F : PlaneBundle ℂ Y}
  {a : C(Z,X)} {b : C(Z,Y)}

/- Continuity of an identification can be tested in open parametrizations
   by restricting each test map to the inverse image of a chart. -/
lemma localAlong (e : ∀ z, E.Fiber (a z) → F.Fiber (b z))
    (h : ∀ z, ∃ (P : Type) (_ : TopologicalSpace P) (k : C(P,Z)),
      IsOpenEmbedding k ∧ z ∈ Set.range k ∧
      Along (single E) (single F) (a.comp k) (b.comp k) (fun p => e (k p))) :
    Along (single E) (single F) a b e := by
  intro W _ u v hv
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨P,_,k,hk,hw,he⟩ := h (u w)
  apply ((hk.isOpen_range.preimage u.continuous).continuousOn_iff.mp _ hw)
  apply continuousOn_iff_continuous_domRestrict.mpr
  let s := u ⁻¹' Set.range k
  have aux (r : C(s,Z)) (hr : ∀ t, r t ∈ Set.range k) :
      Along (single E) (single F) (a.comp r) (b.comp r) (fun p => e (r p)) := by
    choose l hl using hr
    let d : C(s,P) := ⟨l,hk.isEmbedding.continuous_iff.mpr
      (r.continuous.congr fun t => (hl t).symm)⟩
    have eq : r = k.comp d := ContinuousMap.ext fun t => (hl t).symm
    rw [eq]
    intro V _ y m hm
    exact he (d.comp y) m hm
  exact aux (u.comp (inc s)) (fun t => t.property) (ContinuousMap.id _) (fun t => v t.val)
    (Continuous.comp (show Continuous (fun t => E.point _ (v t)) from hv) continuous_subtype_val)

lemma paste (k : C(T,Z)) (hk : IsOpenEmbedding k) (W : Set Z) (hw : IsOpen W)
    (cover : ∀ z, z ∉ Set.range k → z ∈ W)
    (l : Identification (single E) (single F) (a.comp k) (b.comp k))
    (r : Identification (single E) (single F) (a.comp (inc W)) (b.comp (inc W)))
    (eq : ∀ t (h : k t ∈ W), l.e t = r.e ⟨k t,h⟩) :
    ∃ d : Identification (single E) (single F) a b,
      (∀ t, d.e (k t) = l.e t) ∧ ∀ z : W, d.e z.val = r.e z := by
  classical
  let V := fun z => E.Fiber (a z) ≃ₗ[ℂ] F.Fiber (b z)
  have nb (z) : Nonempty (V z) := by
    by_cases h : z ∈ Set.range k
    · obtain ⟨t,rfl⟩ := h
      exact ⟨l.e t⟩
    exact ⟨r.e ⟨z,cover z h⟩⟩
  obtain ⟨e,h1,h2⟩ := extendDependent k hk.injective V l.e
    (fun z => if h : z ∈ W then r.e ⟨z,h⟩ else Classical.choice (nb z))
  have h3 (z : W) : e z.val = r.e z := by
    obtain ⟨z,hz⟩ := z
    by_cases h : z ∈ Set.range k
    · obtain ⟨t,rfl⟩ := h
      exact (h1 t).trans (eq t hz)
    exact (h2 _ h).trans (dite_eq_left hz)
  refine ⟨⟨e,localAlong (fun z => e z) ?_,localAlong (fun z => (e z).symm) ?_⟩,h1,h3⟩
  · intro z
    by_cases h : z ∈ Set.range k
    · refine ⟨T,_,k,hk,h,?_⟩
      simp_rw [h1]
      exact l.cont
    refine ⟨W,_,inc W,hw.isOpenEmbedding_subtypeVal,⟨⟨z,cover z h⟩,rfl⟩,?_⟩
    simp_rw [show ∀ t, e (inc W t) = r.e t from h3]
    exact r.cont
  · intro z
    by_cases h : z ∈ Set.range k
    · refine ⟨T,_,k,hk,h,?_⟩
      simp_rw [h1]
      exact l.back
    refine ⟨W,_,inc W,hw.isOpenEmbedding_subtypeVal,⟨⟨z,cover z h⟩,rfl⟩,?_⟩
    simp_rw [show ∀ t, e (inc W t) = r.e t from h3]
    exact r.back
end Patchwork

namespace Change
open Topology
variable {U M N : Manifold} {C : SymbolSpec.Model M} {D : SymbolSpec.Model N}
  {i : Inclusion U M} {j : Inclusion U N}
  [TopologicalSpace (Covectors U)] [T2Space (Covectors U)] [LocallyCompactSpace (Covectors U)]
  {B : Ambient M C} {z : compactSupport 0 (Covectors U)}
  (p : First B i z) (q : Glued p D j)

lemma compactMove {K : Set M} (hk : IsCompact K) (hs : K ⊆ Set.range i.f)
    (j : Inclusion U N) : IsCompact (j.f '' (i.f ⁻¹' K)) := by
  apply IsCompact.image _ j.embedding.continuous
  rw [i.embedding.isEmbedding.isCompact_iff,Set.image_preimage_eq_of_subset hs]
  exact hk

/- Extend by infinity. For each neighborhood of infinity, the projection
   of its inverse image complement in the first cylinder is compact in U. -/
lemma hom [CompactSpace (Ball C)] (hi : Continuous (lift C i)) (hj : IsOpenEmbedding (lift D j)) :
    ∃ H : C(Ball D × I,OnePoint (Covectors U)),
      (∀ (v : Patch D j) t, H (disk v,t) = p.a.H (move C i v,t)) ∧
      (∀ d, d ∉ Set.range (disk (D := D) (j := j)) → ∀ t, H (d,t) = OnePoint.infty) := by
  let k := Prod.map (disk (D := D) (j := j)) (id : I → I)
  have hk : IsOpenEmbedding k := (diskOpen hj).prodMap .id
  let l := Prod.map (move C i (D := D) (j := j)) (id : I → I)
  have hl : Continuous l := (moveCont C i hi hj.continuous).prodMap continuous_id
  obtain ⟨F,hf,ho⟩ := extendDependent k hk.injective (fun _ => OnePoint (Covectors U))
    (p.a.H ∘ l) (fun _ => OnePoint.infty)
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Set.range k
    · obtain ⟨u,rfl⟩ := hx
      apply hk.continuousAt_iff.mp
      exact ((p.a.H.continuous.comp hl).congr (fun y => (hf y).symm)).continuousAt
    rw [ContinuousAt,ho x hx]
    intro V hv
    obtain ⟨W,hw,ow,iw⟩ := mem_nhds_iff.mp hv
    let L := (fun a : Ball C × I => πd C a.1) '' (p.a.H ⁻¹' W)ᶜ
    have cl : IsCompact L := (ow.preimage p.a.H.continuous).isClosed_compl.isCompact.image
      ((πd C).continuous.comp continuous_fst)
    have sl : L ⊆ Set.range i.f := by
      rintro _ ⟨⟨d,t⟩,h,rfl⟩
      by_contra hn
      exact h (show p.a.H (d,t) ∈ W by rw [p.a.fixed d hn]; exact iw)
    have hn : πd D x.1 ∉ j.f '' (i.f ⁻¹' L) := by
      intro h
      have r : x.1 ∈ Set.range (disk (D := D) (j := j)) := by
        rw [diskRange]; exact Set.image_subset_range _ _ h
      obtain ⟨v,hv⟩ := r
      exact hx ⟨(v,x.2),Prod.ext hv rfl⟩
    have o := (compactMove cl sl j).isClosed.isOpen_compl.preimage
      ((πd D).continuous.comp (continuous_fst (Y := I)))
    change F ⁻¹' V ∈ 𝓝 x
    filter_upwards [o.mem_nhds (x := x) hn] with y hy
    change F y ∈ V
    apply hw
    by_cases h : y ∈ Set.range k
    · obtain ⟨v,rfl⟩ := h
      rw [hf]
      by_contra bad
      exact hy ⟨v.1.val.1,⟨l v,bad,rfl⟩,rfl⟩
    rw [ho y h]
    exact iw
  refine ⟨⟨F,cf⟩,fun v t => hf (v,t),fun d hd t => ho _ ?_⟩
  rintro ⟨v,hv⟩
  exact hd ⟨v.1,congrArg Prod.fst hv⟩

abbrev endMap := p.a.H.comp (endpoint _ 1)

def adjustOn (s : C(M,I)) {X : Type} [TopologicalSpace X]
    (u : C(X,Ball C)) (hu : ∀ x, u x ∈ edge C p.a.K) :
    Identification (single p.a.E) (single p.a.G) ((πd C).comp u) ((endMap p).comp u) where
  e x := (p.H.e (⟨u x,hu x⟩,s (πd C (u x)))).trans
    (p.a.frame.e ⟨_,p.a.collar _ (hu x) 1⟩).symm
  cont := by
    intro T _ b v hv
    let w : C(X,edge C p.a.K × I) := ⟨_,(u.continuous.subtype_mk hu).prodMk
      (s.continuous.comp ((πd C).continuous.comp u.continuous))⟩
    let r : C(X,p.a.W) := ⟨_,((endMap p).continuous.comp u.continuous).subtype_mk
      (fun x => p.a.collar _ (hu x) 1)⟩
    exact p.a.frame.back (r.comp b) _
      ((trivialGood p.a.n _ (((endMap p).comp u).comp b).continuous _).mpr
        ((trivialGood p.a.n _ (((πd C).comp u).comp b).continuous _).mp (p.H.cont (w.comp b) v hv)))
  back := by
    intro T _ b v hv
    let w : C(X,edge C p.a.K × I) := ⟨_,(u.continuous.subtype_mk hu).prodMk
      (s.continuous.comp ((πd C).continuous.comp u.continuous))⟩
    let r : C(X,p.a.W) := ⟨_,((endMap p).continuous.comp u.continuous).subtype_mk
      (fun x => p.a.collar _ (hu x) 1)⟩
    exact p.H.back (w.comp b) _
      ((trivialGood p.a.n _ (((πd C).comp u).comp b).continuous _).mpr
        ((trivialGood p.a.n _ (((endMap p).comp u).comp b).continuous _).mp
          (p.a.frame.cont (r.comp b) v hv)))

/- Use time zero near the core and time one beyond a larger compact set.
   In between, the frame converts the edge homotopy into disk transport. -/
lemma adjust [CompactSpace M] :
    ∃ (L : Set M) (s : C(M,I))
      (l : Identification (single p.a.E) (single p.a.G) (πd C) (endMap p)),
      IsCompact L ∧ L ⊆ Set.range i.f ∧ p.a.K ⊆ L ∧ (∀ x ∉ L, s x = 1) ∧
      ∀ d (h : d ∈ edge C p.a.K) v, p.a.frame.e ⟨_,p.a.collar d h 1⟩ (l.e d v) =
        p.H.e (⟨d,h⟩,s (πd C d)) v := by
  obtain ⟨K,_,hk,hk',hs,_⟩ := LocalTriple.buffer p.a.compact i.embedding.isOpen_range p.a.sub
  obtain ⟨L,f,hl,hl',hu,hf,hr,h1,h0⟩ := LocalTriple.buffer hk i.embedding.isOpen_range hs
  let s : C(M,I) := ⟨fun x => unitInterval.symm ⟨f x,hr (Set.mem_range_self x)⟩,by
    have c := (contMDiffOn_univ.mp hf).continuous
    fun_prop⟩
  have s0 (x) (h : x ∈ K) : s x = 0 :=
    (congrArg unitInterval.symm (show (⟨f x,hr (Set.mem_range_self x)⟩ : I) = 1 from
      Subtype.ext (h1 x h))).trans unitInterval.symm_one
  let V := πd C ⁻¹' _root_.interior K
  let W := πd C ⁻¹' p.a.Kᶜ
  let a : Identification (single p.a.E) (single p.a.G) ((πd C).comp (inc V))
      ((endMap p).comp (inc V)) :=
    ⟨fun d => p.a.transport.e d.val,fun b v h => p.a.transport.cont ((inc V).comp b) v h,
      fun b v h => p.a.transport.back ((inc V).comp b) v h⟩
  have eq (d : V) (h : d.val ∈ edge C p.a.K) (v) :
      p.a.frame.e ⟨_,p.a.collar _ h 1⟩ (a.e d v) =
        p.H.e (⟨d.val,h⟩,s (πd C d.val)) v := by
    rw [s0 _ (interior_subset d.property),p.start]
    exact (p.a.represents ⟨d.val,h⟩ v).symm
  obtain ⟨l,la,lb⟩ := Patchwork.paste (inc V)
    (isOpen_interior.preimage (πd C).continuous).isOpenEmbedding_subtypeVal W
    (p.a.compact.isClosed.isOpen_compl.preimage (πd C).continuous)
    (fun d h hd => h ⟨⟨d,hk' hd⟩,rfl⟩) a
    (adjustOn p s (inc W) (fun d => Or.inr d.property)) (by
      intro d h
      ext v : 1
      exact ((p.a.frame.e ⟨_,p.a.collar d.val (Or.inr h) 1⟩).eq_symm_apply.mpr (eq d (Or.inr h) v)))
  refine ⟨L,s,l,hl,hu,hk'.trans (interior_subset.trans (hl'.trans interior_subset)),?_,?_⟩
  · intro x h
    exact (congrArg unitInterval.symm (show (⟨f x,hr (Set.mem_range_self x)⟩ : I) = 0 from
      Subtype.ext (h0 x h))).trans unitInterval.symm_zero
  intro d h v
  by_cases hv : πd C d ∈ p.a.K
  · rw [show l.e d = a.e ⟨d,hk' hv⟩ from la ⟨d,hk' hv⟩]
    exact eq ⟨d,hk' hv⟩ h v
  rw [show l.e d = _ from lb ⟨d,hv⟩]
  exact (p.a.frame.e ⟨_,p.a.collar _ h 1⟩).apply_symm_apply _


lemma rebase {X : Type} [TopologicalSpace X] {a : C(X,N)}
    {b c : C(X,OnePoint (Covectors U))} (e : b = c)
    (l : Identification (single q.E) (single p.a.G) a b) :
    ∃ r : Identification (single q.E) (single p.a.G) a c,
    ∀ x (hb : b x ∈ p.a.W) (hc : c x ∈ p.a.W) v,
      p.a.frame.e ⟨_,hc⟩ (r.e x v) = p.a.frame.e ⟨_,hb⟩ (l.e x v) := by
  subst c
  exact ⟨l,fun _ _ _ _ => rfl⟩

lemma exteriorEq (v : Patch D j) (h : i.f v.val.1 ∉ p.a.K)
    (h' : j.f v.val.1 ∉ core p j) (w) :
    q.exterior.e ⟨_,h'⟩ w =
      p.H.e (⟨move C i v,Or.inr h⟩,1) ((q.domain.top.e v.val.1).symm w) := by
  obtain ⟨u,rfl⟩ := (q.domain.top.e v.val.1).surjective w
  rw [LinearEquiv.symm_apply_apply]
  apply (q.r.iso (j.f v.val.1)).injective
  erw [← q.exterior_eq ⟨_,h'⟩]
  erw [← q.domain.compat,q.mult_eq,p.exterior (move C i v) h,q.target.compat,q.canonical] <;> rfl

lemma boundaryEq (v : Patch D j) (h : disk v ∈ A D) (w) :
    q.seam.e ⟨disk v,h⟩ w =
      p.H.e (⟨move C i v,Or.inl (sphere C i v h)⟩,1) ((q.domain.top.e v.val.1).symm w) := by
  obtain ⟨u,rfl⟩ := (q.domain.top.e v.val.1).surjective w
  rw [LinearEquiv.symm_apply_apply]
  apply (q.r.iso (j.f v.val.1)).injective
  have a := q.boundary ⟨disk v,h⟩ (q.domain.top.e v.val.1 u)
  change q.sym (j.f v.val.1) (D.dual _ ((D.dual _).symm (push j _ v.val.2)))
    (q.l.iso _ (q.domain.top.e v.val.1 u)) = _ at a
  erw [LinearEquiv.apply_symm_apply,← q.domain.compat,q.sym_eq _ _ (nonzero v h)] at a
  have b := p.boundary ⟨move C i v,sphere C i v h⟩ u
  change p.sym (i.f v.val.1) (C.dual _ ((denom C i v)⁻¹ • (C.dual _).symm (push i _ v.val.2)))
    (p.l.iso _ u) = _ at b
  rw [map_smul,LinearEquiv.apply_symm_apply,p.rays _ _ (push_ne i _ (nonzero v h)) _
    (inv_pos.mpr (pos C i v))] at b
  erw [b,q.target.compat,q.canonical] at a
  exact a.symm

variable (H : C(Ball D × I,OnePoint (Covectors U)))
  (hin : ∀ (v : Patch D j) t, H (disk v,t) = p.a.H (move C i v,t))
  (hout : ∀ d, d ∉ Set.range (disk (D := D) (j := j)) → ∀ t, H (d,t) = OnePoint.infty)

include hin hout in
lemma boundaryW (d) (h : d ∈ A D) (t) : H (d,t) ∈ p.a.W := by
  by_cases he : d ∈ Set.range (disk (D := D) (j := j))
  · obtain ⟨v,rfl⟩ := he
    rw [hin]
    exact p.a.collar _ (Or.inl (sphere C i v h)) t
  rw [hout d he]
  exact p.a.infinity

include hin hout in
lemma transport [CompactSpace M] (hi : Continuous (lift C i)) (hj : IsOpenEmbedding (lift D j)) :
    ∃ (L : Set M) (s : C(M,I))
      (l : Identification (single q.E) (single p.a.G) (πd D) (H.comp (endpoint _ 1))),
      IsCompact L ∧ L ⊆ Set.range i.f ∧ p.a.K ⊆ L ∧ (∀ x ∉ L, s x = 1) ∧
      (∀ v : Patch D j, ∀ h : disk v ∈ A D, ∀ w,
        p.a.frame.e ⟨_,boundaryW p H hin hout _ h 1⟩ (l.e (disk v) w) =
          p.H.e (⟨move C i v,Or.inl (sphere C i v h)⟩,s (i.f v.val.1))
            ((q.domain.top.e v.val.1).symm w)) ∧
      ∀ d : S D, d.val ∉ Set.range (disk (D := D) (j := j)) → ∀ w,
        p.a.frame.e ⟨_,boundaryW p H hin hout _ d.property 1⟩ (l.e d.val w) = q.seam.e d w := by
  obtain ⟨L,s,l,hl,hu,hk,hs,he⟩ := adjust p
  let k : C(Patch D j,Ball D) := ⟨disk,(diskOpen hj).continuous⟩
  let m : C(Patch D j,Ball C) := ⟨move C i,moveCont C i hi hj.continuous⟩
  let u : C(Patch D j,U) := ⟨fun v => v.val.1,baseCont hj⟩
  let b := H.comp (endpoint _ 1)
  let left : Identification (single q.E) (single p.a.G) ((πd D).comp k) ((endMap p).comp m) :=
    ⟨fun v => (q.domain.top.e (u v)).symm.trans (l.e (m v)),
      fun t v h => l.cont (m.comp t) _ (q.domain.top.back (u.comp t) v h),
      fun t v h => q.domain.top.cont (u.comp t) _ (l.back (m.comp t) v h)⟩
  obtain ⟨r,hr⟩ := rebase p q (c := b.comp k) (ContinuousMap.ext fun v => (hin v 1).symm) left
  let W := πd D ⁻¹' (j.f '' (i.f ⁻¹' L))ᶜ
  have outside (v : Patch D j) (h : k v ∈ W) : i.f v.val.1 ∉ L :=
    fun e => h ⟨v.val.1,e,rfl⟩
  have out (d : W) : πd D d.val ∉ core p j :=
    fun h => d.property (Set.image_mono (Set.preimage_mono hk) h)
  have good (d : W) : b d.val ∈ p.a.W := by
    change H (d.val,1) ∈ _
    by_cases h : d.val ∈ Set.range k
    · obtain ⟨d,hd⟩ := d
      obtain ⟨v,hv⟩ := h
      change k v = d at hv
      subst d
      rw [show H (k v,1) = _ from hin v 1]
      exact p.a.collar _ (Or.inr (fun e => outside v hd (hk e))) 1
    rw [hout _ h]
    exact p.a.infinity
  let y : C(W,↥((core p j)ᶜ)) := ⟨_,((πd D).continuous.comp continuous_subtype_val).subtype_mk out⟩
  let g : C(W,p.a.W) := ⟨_,(b.continuous.comp continuous_subtype_val).subtype_mk good⟩
  let right : Identification (single q.E) (single p.a.G) ((πd D).comp (inc W)) (b.comp (inc W)) :=
    ⟨fun d => (q.exterior.e (y d)).trans (p.a.frame.e (g d)).symm, by
      intro T _ t v hv
      exact p.a.frame.back (g.comp t) _
        ((trivialGood p.a.n _ ((b.comp (inc W)).comp t).continuous _).mpr
          ((trivialGood p.a.n _ (((πd D).comp (inc W)).comp t).continuous _).mp
            (q.exterior.cont (y.comp t) v hv))),by
      intro T _ t v hv
      exact q.exterior.back (y.comp t) _
        ((trivialGood p.a.n _ (((πd D).comp (inc W)).comp t).continuous _).mpr
          ((trivialGood p.a.n _ ((b.comp (inc W)).comp t).continuous _).mp
            (p.a.frame.cont (g.comp t) v hv)))⟩
  have cover (d) (h : d ∉ Set.range k) : d ∈ W := by
    intro e
    apply h
    rw [show Set.range k = _ from diskRange (D := D) (j := j)]
    exact Set.image_subset_range _ _ e
  obtain ⟨a,ha,ha'⟩ := Patchwork.paste k (diskOpen hj) W
    ((compactMove hl hu j).isClosed.isOpen_compl.preimage (πd D).continuous) cover r right (by
      intro v h
      ext w : 1
      have hn := outside v h
      have ed : move C i v ∈ edge C p.a.K := Or.inr (fun e => hn (hk e))
      refine (p.a.frame.e (g ⟨_,h⟩)).eq_symm_apply.mpr ?_
      refine (hr v (p.a.collar _ ed 1) (good ⟨_,h⟩) w).trans ?_
      refine (he _ ed ((q.domain.top.e v.val.1).symm w)).trans ?_
      rw [show s (πd C (move C i v)) = 1 from hs _ hn]
      exact (exteriorEq p q v (fun e => hn (hk e)) (out ⟨_,h⟩) w).symm)
  refine ⟨L,s,a,hl,hu,hk,hs,?_,?_⟩
  · intro v h w
    rw [show a.e (disk v) = _ from ha v]
    have ed : move C i v ∈ edge C p.a.K := Or.inl (sphere C i v h)
    exact (hr v (p.a.collar _ ed 1) (boundaryW p H hin hout _ h 1) w).trans
      (he _ ed ((q.domain.top.e v.val.1).symm w))
  intro d h w
  let x : W := ⟨d.val,cover _ h⟩
  rw [show a.e d.val = _ from ha' x]
  refine ((p.a.frame.e (g x)).apply_symm_apply (q.exterior.e (y x) w)).trans ?_
  apply (q.r.iso (πs D d)).injective
  exact (q.exterior_eq (y x) w).symm.trans
    ((DFunLike.congr_fun (q.outside _ (out x) _ (LocalTriple.Rays.ray_ne D d)).symm
      (q.l.iso _ w)).trans (q.boundary d w))

abbrev Face (D : SymbolSpec.Model N) (j : Inclusion U N) :=
  {v : Patch D j // disk v ∈ A D}

def face (v : Face D j) : S D := ⟨disk v.val,v.property⟩

lemma faceOpen (hj : IsOpenEmbedding (lift D j)) :
    IsOpenEmbedding (face (D := D) (j := j)) := by
  refine ⟨IsEmbedding.of_comp (((diskOpen hj).continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val ((diskOpen hj).isEmbedding.comp IsEmbedding.subtypeVal),?_⟩
  have e : Set.range (face (D := D) (j := j)) =
      (inc (A D)) ⁻¹' Set.range (disk (D := D) (j := j)) := by
    ext d
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,rfl⟩
    obtain ⟨d,h⟩ := d
    rintro ⟨v,hv⟩
    change disk v = d at hv
    subst d
    exact ⟨⟨v,h⟩,rfl⟩
  rw [e]
  exact (diskOpen hj).isOpen_range.preimage (inc _).continuous

/- Run the remaining part of the edge homotopy on the sphere. This stays
   constant wherever the adjusted transport already uses the final time. -/
def clock (s t : I) := max s t
lemma clock_zero (s : I) : clock s 0 = s := max_eq_left s.property.1
lemma clock_one (s : I) : clock s 1 = 1 := max_eq_right s.property.2
lemma clock_full (s : I) : clock 1 s = 1 := max_eq_left s.property.2

def localPath (hi : Continuous (lift C i)) (hj : IsOpenEmbedding (lift D j)) (s : C(M,I)) :
    Identification (single q.E) (single (LocalTripleSpec.trivial N p.a.n))
      ((πs D).comp (⟨fun x : Face D j × I => face x.1,(faceOpen hj).continuous.comp continuous_fst⟩))
      ((πs D).comp (⟨fun x : Face D j × I => face x.1,(faceOpen hj).continuous.comp continuous_fst⟩)) := by
  let u : C(Face D j × I,U) := ⟨fun x => x.1.val.val.1,
    (baseCont hj).comp (continuous_subtype_val.comp continuous_fst)⟩
  let d : C(Face D j × I,edge C p.a.K) :=
    ⟨fun x => ⟨move C i x.1.val,Or.inl (sphere C i _ x.1.property)⟩,
      ((moveCont C i hi hj.continuous).comp
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩
  let w : C(Face D j × I,edge C p.a.K × I) :=
    ⟨fun x => (d x,clock (s (i.f (u x))) x.2),d.continuous.prodMk
      ((s.continuous.comp (i.embedding.continuous.comp u.continuous)).max continuous_snd)⟩
  exact ⟨fun x => ((q.domain.top.e (u x)).symm.trans (p.H.e (w x))).trans (q.target.top.e (u x)),
    fun t v h => q.target.top.cont (u.comp t) _ (p.H.cont (w.comp t) _
      (q.domain.top.back (u.comp t) v h)),
    fun t v h => q.domain.top.cont (u.comp t) _ (p.H.back (w.comp t) _
      (q.target.top.back (u.comp t) v h))⟩

include hin hout in
lemma pathExists [CompactSpace M] (hi : Continuous (lift C i)) (hj : IsOpenEmbedding (lift D j)) :
    ∃ (l : Identification (single q.E) (single p.a.G) (πd D) (H.comp (endpoint _ 1)))
      (P : PathIso D q.E (LocalTripleSpec.trivial N p.a.n)),
      (∀ d : S D, ∀ w, P.e (d,0) w =
        p.a.frame.e ⟨_,boundaryW p H hin hout _ d.property 1⟩ (l.e d.val w)) ∧
      ∀ d, P.e (d,1) = q.seam.e d := by
  obtain ⟨L,s,l,hl,hu,hk,hs,he,ho⟩ := transport p q H hin hout hi hj
  let k : C(Face D j × I,S D × I) := ⟨Prod.map face id,
    ((faceOpen hj).prodMap .id).continuous⟩
  let W := (fun x : S D × I => πs D x.1) ⁻¹' (j.f '' (i.f ⁻¹' L))ᶜ
  let a := (πs D).comp (ContinuousMap.fst : C(S D × I,S D))
  let r : Identification (single q.E) (single (LocalTripleSpec.trivial N p.a.n))
      (a.comp (inc W)) (a.comp (inc W)) :=
    ⟨fun x => q.seam.e x.val.1,
      fun b v h => q.seam.cont (ContinuousMap.fst.comp ((inc W).comp b)) v h,
      fun b v h => q.seam.back (ContinuousMap.fst.comp ((inc W).comp b)) v h⟩
  have cover (x) (hx : x ∉ Set.range k) : x ∈ W := by
    intro h
    have h' : x.1.val ∈ Set.range (disk (D := D) (j := j)) := by
      rw [diskRange]
      exact Set.image_subset_range _ _ h
    obtain ⟨v,hv⟩ := h'
    exact hx ⟨(⟨v,by rw [hv]; exact x.1.property⟩,x.2),Prod.ext (Subtype.ext hv) rfl⟩
  have eval (v : Face D j) (t : I) (w) :
      (localPath p q hi hj s).e (v,t) w =
        p.H.e (⟨move C i v.val,Or.inl (sphere C i _ v.property)⟩,
          clock (s (i.f v.val.val.1)) t) ((q.domain.top.e v.val.val.1).symm w) :=
    q.canonical _ _
  obtain ⟨P,hP,hR⟩ := Patchwork.paste (a := a) (b := a) k ((faceOpen hj).prodMap .id) W
    ((compactMove hl hu j).isClosed.isOpen_compl.preimage
      ((πs D).continuous.comp continuous_fst)) cover (localPath p q hi hj s) r (by
        rintro ⟨v,t⟩ h
        have hn : i.f v.val.val.1 ∉ L := fun e => h ⟨v.val.val.1,e,rfl⟩
        ext w : 1
        refine (eval v t w).trans ?_
        rw [hs _ hn,clock_full]
        exact (boundaryEq p q v.val v.property w).symm)
  refine ⟨l,P,?_,?_⟩
  · intro d w
    by_cases h : d.val ∈ Set.range (disk (D := D) (j := j))
    · obtain ⟨d,hd⟩ := d
      obtain ⟨v,hv⟩ := h
      change disk v = d at hv
      subst d
      let x : Face D j := ⟨v,hd⟩
      rw [show P.e (⟨disk v,hd⟩,0) = _ from hP (x,0)]
      refine (eval x 0 w).trans ?_
      rw [clock_zero]
      exact (he v hd w).symm
    have hw := cover (d,0) (by
      rintro ⟨x,hx⟩
      exact h ⟨x.1.val,congrArg (fun y : S D × I => y.1.val) hx⟩)
    rw [show P.e (d,0) = _ from hR ⟨_,hw⟩]
    exact (ho d h w).symm
  intro d
  by_cases h : (d,1) ∈ Set.range k
  · obtain ⟨⟨v,t⟩,hv⟩ := h
    have eq : face v = d := congrArg Prod.fst hv
    subst d
    ext w : 1
    rw [show P.e (face v,1) = _ from hP (v,1)]
    refine (eval v 1 w).trans ?_
    rw [clock_one]
    exact (boundaryEq p q v.val v.property w).symm
  exact hR ⟨_,cover _ h⟩

include hin hout in
lemma initial (R : Ambient N D)
    (hc : Set.range (B.radial ∘ lift C i) = (A C)ᶜ ∩ πd C ⁻¹' Set.range i.f)
    (hr : Set.range (R.radial ∘ lift D j) = (A D)ᶜ ∩ πd D ⁻¹' Set.range j.f)
    (k : C(pairSpace (A D) R.closed,OnePoint (Covectors U)))
    (hk : ∀ y, k (collapse (A D) R.closed (R.radial (lift D j y))) = ↑y)
    (ho : ∀ d, d ∉ Set.range (R.radial ∘ lift D j) →
      k (collapse (A D) R.closed d) = OnePoint.infty) :
    k.comp (collapse (A D) R.closed) = H.comp (endpoint _ 0) := by
  apply ContinuousMap.ext
  intro d
  change k (collapse (A D) R.closed d) = H (d,0)
  by_cases h : d ∈ Set.range (R.radial ∘ lift D j)
  · obtain ⟨y,rfl⟩ := h
    change k (collapse (A D) R.closed (R.radial (lift D j y))) = H (R.radial (lift D j y),0)
    rw [hk,← diskCompress (j := j) R y,hin,moveCompress C i (j := j) B R]
    exact (p.a.inside y).symm
  rw [ho d h]
  by_cases e : d ∈ Set.range (disk (D := D) (j := j))
  · have ha : d ∈ A D := by
      rw [diskRange] at e
      by_contra hn
      exact h (by rw [hr]; exact ⟨hn,e⟩)
    obtain ⟨v,rfl⟩ := e
    rw [hin]
    apply Eq.symm
    apply p.a.outside
    rintro ⟨y,hy⟩
    have hb := sphere C i v ha
    rw [← hy] at hb
    have r : (B.radial ∘ lift C i) y ∈ Set.range (B.radial ∘ lift C i) := ⟨y,rfl⟩
    rw [hc] at r
    exact r.1 hb
  exact (hout _ e _).symm
end Change

open Comparison Comparison.Framing Change

theorem preserveClass : classSpec := by
  intro U M N _ _ _ hm hn C D B R i j hi hj e f he hf si sj _ hc _ hd z p q
  let := hm.1
  let := B.compact
  let := R.compact
  let := R.haus
  let := R.localCompact
  obtain ⟨H,hin,hout⟩ := hom p hi.continuous hj
  obtain ⟨l,P,hP,hQ⟩ := pathExists p q H hin hout hi.continuous hj
  obtain ⟨k,hk,hj',ho,hz⟩ := pulledClass R hn hf z p.a.G p.a.n p.a.class_eq
  have eq := initial p H hin hout R hc hd k hj' ho
  have hw := boundaryW p H hin hout
  have h0 : Set.MapsTo (k.comp (collapse (A D) R.closed)) (A D) p.a.W := by
    rw [eq]
    exact fun d h => hw d h 0
  have h1 : Set.MapsTo (H.comp (endpoint _ 1)) (A D) p.a.W := fun d h => hw d h 1
  let u := frameTriple p.a.frame (alongPull (pullId p.a.G k) (collapse (A D) R.closed)) h0
  let a : Identification (single (q.E.pullback (πd D))) (single p.a.G)
      (ContinuousMap.id _) (H.comp (endpoint _ 1)) :=
    ⟨l.e,fun b v h => l.cont b _ ((pull_cont q.E (πd D) b b.continuous _).mp h),
      fun b v h => (pull_cont q.E (πd D) b b.continuous _).mpr (l.back b _ h)⟩
  let v := frameTriple p.a.frame a h1
  have hu : R.t (RelativeKSpec.mk u) = R.e (f z) :=
    (R.descent _ _).mpr ⟨_,p.a.n,Framing.descends p.a.frame R.closed k
      (hk.symm ▸ p.a.infinity) h0,hz⟩
  have huv : Rel u v := Framing.homotopy p.a.frame _ h0 _ h1 H hw eq rfl
  let w : Seam D q.E (LocalTripleSpec.trivial N p.a.n) :=
    ⟨fun d => P.e (d,0),fun b t h => P.cont ((endpoint _ 0).comp b) t h,
      fun b t h => P.back ((endpoint _ 0).comp b) t h⟩
  have hv : SymbolSpec.Represents D q.E (LocalTripleSpec.trivial N p.a.n) v w := by
    refine ⟨pullId q.E (πd D),⟨fun _ => LinearEquiv.refl _ _,?_,?_⟩,fun d t => (hP d t).symm⟩
    · intro T _ b t h
      exact (trivialGood p.a.n _ ((πd D).comp b).continuous _).mpr
        ((trivialGood p.a.n b b.continuous _).mp h)
    · intro T _ b t h
      exact (trivialGood p.a.n b b.continuous _).mpr
        ((trivialGood p.a.n _ ((πd D).comp b).continuous _).mp h)
  let t := make (C' := A D) (πd D) q.seam
  have ht : SymbolSpec.Represents D q.E (LocalTripleSpec.trivial N p.a.n) t q.seam :=
    Support.SymbolTriples.realize D q.seam
  have hvt := Support.SymbolTriples.path D hv ht P ⟨fun _ => rfl,hQ⟩
  have e1 : RelativeKSpec.mk u = RelativeKSpec.mk v :=
    Quotient.sound (s := tripleSetoid (A D)) huv
  have e2 : RelativeKSpec.mk v = RelativeKSpec.mk t :=
    Quotient.sound (s := tripleSetoid (A D)) hvt
  exact ⟨t,ht,by rw [← e2,← e1,hu,AddEquiv.symm_apply_apply]⟩

end IndexGeometry.GEO12.Excision
