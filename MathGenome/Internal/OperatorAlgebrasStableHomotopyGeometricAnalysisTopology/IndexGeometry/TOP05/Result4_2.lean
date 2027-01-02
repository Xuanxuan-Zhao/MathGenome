import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.FramedCollapse
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open Filter Topology Asymptotics
noncomputable section
namespace IndexGeometry.TOP05.Result42

/-- Strict differentiability controls the difference quotient even as both the base point and direction vary. -/
lemma quotient_limit {Z E G : Type} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {z : Z} {x v : Z → E} {t : Z → ℝ} {w : Z → G}
    {g : E → G} {L : E →L[ℝ] G}
    (cx : ContinuousAt x z) (cv : ContinuousAt v z) (ct : ContinuousAt t z)
    (cw : ContinuousAt w z) (ht : t z = 0) (hw : w z = L (v z))
    (dg : HasStrictFDerivAt g L (x z)) :
    Tendsto (fun a => if t a = 0 then w a else
      (t a)⁻¹ • (g (x a + t a • v a) - g (x a))) (𝓝 z) (𝓝 (w z)) := by
  have tp : Tendsto (fun a => (x a + t a • v a, x a)) (𝓝 z) (𝓝 (x z,x z)) := by
    simpa [ht] using (cx.add (ct.smul cv)).tendsto.prodMk_nhds cx.tendsto
  have h := dg.isLittleO.comp_tendsto tp
  simp only [Function.comp_def,add_sub_cancel_left,map_smul] at h
  have hb : (fun a => t a • v a) =O[𝓝 z] t := by
    simpa using (isBigO_refl t (𝓝 z)).smul (cv.tendsto.isBigO_one ℝ)
  have hr := (h.trans_isBigO hb).tendsto_inv_smul_nhds_zero
  have ha := hr.add (L.continuous.continuousAt.comp cv).tendsto
  rw [zero_add,Function.comp_apply,← hw] at ha
  apply tendsto_def.mpr
  intro s hs
  filter_upwards [cw.eventually hs,ha.eventually hs] with a h1 h2
  simp only [Set.mem_preimage,Function.comp_apply] at h1 h2 ⊢
  split
  · exact h1
  · next ne =>
    rw [smul_sub,inv_smul_smul₀ ne,sub_add_cancel] at h2
    exact h2

open Set BordismSpec FramedCollapseSpec Result41Spec
open scoped OnePoint unitInterval
open FramedCollapse
variable {n d k : ℕ} {A : F n}

abbrev Rays (A : F n) := (I × A.M × V A.r) × ℝ

def rayPoint (A : F n) (z : Rays A) :=
  normalAdd A (z.1.2.1,z.2 • z.1.2.2)

/-- Along framed normal rays, division by the radius extends continuously with the prescribed first-order value. -/
def Normalized (A : F n) (f : Rep A.d A.r) : Prop :=
  (∀ x : V A.d, f.map ↑x = ↑(0 : V A.r) ↔ x ∈ range A.emb) ∧
  ∃ D : Rays A → V A.r, ∀ p : I × A.M × V A.r, ContinuousAt D (p,0) ∧
    D (p,0) = p.2.2 ∧ ∀ᶠ z in 𝓝 (p,(0:ℝ)), f.map ↑(rayPoint A z) = ↑((z.2 • D z) : V A.r)

lemma normalizedTube (a : Tube A) : Normalized A (collapseRep a) :=
  ⟨collapse_zero a,divided a⟩

lemma normalizedExtract (f : Rep A.d A.r)
    (hz : {x : V A.d | f.map ↑x = ↑(0 : V A.r)} = range A.emb)
    (hg : ∀ x, ∃ g : V A.d → V A.r,
      (∀ᶠ y : V A.d in 𝓝 (A.emb x), f.map ↑y = ↑(g y)) ∧
      SmoothNear g (A.emb x) ∧
      ∀ u : (A.data x).normal,
        fderiv ℝ g (A.emb x) u.val =
          resize (A.framedStage rfl) ((A.data x).iso u).val) :
    Normalized A f := by
  have zero (x : A.M) : f.map ↑(A.emb x) = ↑(0 : V A.r) :=
    show A.emb x ∈ {y : V A.d | f.map ↑y = ↑(0 : V A.r)} by rw [hz]; exact ⟨x,rfl⟩
  let b : Rays A → V A.d := fun z => A.emb z.1.2.1
  let v : Rays A → V A.d := fun z => (rays A z).2.1
  let D : Rays A → V A.r := fun z => if z.2 = 0 then z.1.2.2 else
    z.2⁻¹ • (values f (rayPoint A z) - values f (b z))
  refine ⟨fun x => Set.ext_iff.mp hz x,D,fun p => ?_⟩
  obtain ⟨g,hg,sm,der⟩ := hg p.2.1
  have eq : values f =ᶠ[𝓝 (A.emb p.2.1)] g :=
    hg.mono fun _ h => congrArg coord h
  obtain ⟨U,o,m,s⟩ := near_congr sm eq
  have cb : Continuous b := A.embedded.2.1.continuous.comp continuous_fst.snd.fst
  have cv : Continuous v := (rays_cont A).snd.fst
  have pt (z : Rays A) : rayPoint A z = b z + z.2 • v z := by
    simp [rayPoint,normalAdd,raw,b,v,rays]
  have wz : p.2.2 = fderiv ℝ (values f) (A.emb p.2.1) (v (p,0)) := by
    rw [eq.fderiv_eq]
    let e := coordIso (A.data p.2.1) (A.framedStage rfl)
    exact ((der (e.symm p.2.2)).trans ((coordIso_val _ _ _).symm.trans
      (e.apply_symm_apply _))).symm
  have lim := quotient_limit (z := (p,(0:ℝ))) cb.continuousAt cv.continuousAt
    continuous_snd.continuousAt (continuous_fst.snd.snd.continuousAt) rfl wz
    ((s.contDiffAt (o.mem_nhds m)).hasStrictFDerivAt (by simp))
  have val : D (p,0) = p.2.2 := ite_eq_left rfl
  refine ⟨?_,val,?_⟩
  · rw [ContinuousAt,val]
    simpa only [D,pt] using lim
  have cr : Tendsto (rayPoint A) (𝓝 (p,0)) (𝓝 (A.emb p.2.1)) := by
    rw [funext pt]
    simpa [b] using! (cb.add (continuous_snd.smul cv)).tendsto (p,(0:ℝ))
  filter_upwards [cr.eventually hg,cr.eventually eq] with z h e
  have zb : values f (b z) = 0 := congrArg coord (zero _)
  rw [h,← e,OnePoint.coe_eq_coe]
  by_cases ht : z.2 = 0
  · rw [pt,ht,zero_smul,add_zero,zb,zero_smul]
  simp [D,ht,zb,smul_inv_smul₀]

variable {f g : Rep A.d A.r}

def Compatible {d k : ℕ} (f g : Rep d k) (x : S d) : Prop :=
  x ≠ ∞ ∧ f.map x = ↑(coord (f.map x)) ∧ g.map x = ↑(coord (g.map x)) ∧
    ∀ t, f.map x ≠ ↑(0 : V k) → mix t (coord (f.map x)) (coord (g.map x)) ≠ 0

/-- Compactness of the parameter, core and unit directions gives one radius on which straightening creates no additional zeros. -/
lemma uniform_mix (hf : Normalized A f) (hg : Normalized A g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x v, ‖v‖ < ε → Compatible f g ↑(normalAdd A (x,v)) := by
  obtain ⟨zf,D,hd⟩ := hf
  obtain ⟨zg,E,he⟩ := hg
  let K := (univ : Set I) ×ˢ (univ : Set A.M) ×ˢ Metric.sphere (0 : V A.r) 1
  let := A.closed.1
  have ck : IsCompact K := isCompact_univ.prod (isCompact_univ.prod (isCompact_sphere _ _))
  let U := {z : Rays A | mix z.1.1 (D z) (E z) ≠ 0 ∧
    f.map ↑(rayPoint A z) = ↑((z.2 • D z) : V A.r) ∧
    g.map ↑(rayPoint A z) = ↑((z.2 • E z) : V A.r)}
  have sub : K ×ˢ ({0} : Set ℝ) ⊆ interior U := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    change t = 0 at ht
    subst t
    have c : ContinuousAt (fun z => mix z.1.1 (D z) (E z)) (p,0) := by
      have cd := (hd p).1
      have ce := (he p).1
      unfold mix
      fun_prop
    have m : mix p.1 (D (p,0)) (E (p,0)) ≠ 0 := by
      rw [(hd p).2.1,(he p).2.1,mix,← add_smul,sub_add_cancel,one_smul]
      have h : ‖p.2.2‖ = 1 := by simpa [Metric.mem_sphere] using hp.2.2
      exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
    exact mem_interior_iff_mem_nhds.mpr
      ((c.eventually (eventually_ne_nhds m)).and ((hd p).2.2.and (he p).2.2))
  obtain ⟨_,B,_,o,i,j,h⟩ := generalized_tube_lemma ck isCompact_singleton isOpen_interior sub
  obtain ⟨r,hr,bb⟩ := Metric.isOpen_iff.mp o _ (j (mem_singleton _))
  refine ⟨r,hr,fun x v hv => ⟨OnePoint.coe_ne_infty _,?_⟩⟩
  by_cases e : v = 0
  · subst v
    have m : normalAdd A (x,0) ∈ range A.emb := ⟨x,by simp [normalAdd,raw]⟩
    rw [(zf _).mpr m,(zg _).mpr m]
    exact ⟨rfl,rfl,fun _ ne => (ne rfl).elim⟩
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere (0 : V A.r) 1 := by
    simp [u,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have m (t : I) : ((t,x,u),‖v‖) ∈ U :=
    interior_subset (h ⟨i ⟨trivial,trivial,hu⟩,bb (by simpa using hv)⟩)
  have w : ‖v‖ • u = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr e) _
  have val (t : I) := (m t).2
  simp only [rayPoint,w] at val
  refine ⟨by rw [(val 0).1]; rfl,by rw [(val 0).2]; rfl,fun t _ => ?_⟩
  rw [(val t).1,(val t).2]
  change mix t (‖v‖ • D ((t,x,u),‖v‖)) (‖v‖ • E ((t,x,u),‖v‖)) ≠ 0
  unfold mix
  rw [smul_comm (1-t.val),smul_comm t.val,← smul_add]
  exact smul_ne_zero (norm_ne_zero_iff.mpr e) (m t).1

/-- Pinch off the images away from the core and interpolate in the finite chart. -/
theorem normalized_path (hf : Normalized A f) (hg : Normalized A g) :
    f.map.HomotopicRel g.map {∞} := by
  let Z := range (fun x => (↑(A.emb x) : S A.d))
  let := A.closed.1
  have cz : IsClosed Z := (isCompact_range
    (OnePoint.continuous_coe.comp A.embedded.2.1.continuous)).isClosed
  have sub : Z ⊆ interior {p | Compatible f g p} := by
    rintro _ ⟨x,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    obtain ⟨r,hr,h⟩ := uniform_mix hf hg
    obtain ⟨_,_,m,_,e⟩ := (local_cycle A x).near
    rw [← OnePoint.isOpenEmbedding_coe.map_nhds_eq,
      show A.emb x = normalAdd A (x,0) by simp [normalAdd,raw],← e _ m]
    exact eventually_map.mpr (eventually_map.mpr
      ((continuous_snd.norm.continuousAt.eventually (gt_mem_nhds
        (show ‖(0 : V A.r)‖ < r by simpa using hr))).mono fun z hz => h _ _ hz))
  obtain ⟨U,o,i,h⟩ := normal_exists_closure_subset cz isOpen_interior sub
  have good : ∀ p ∈ closure U, Compatible f g p := fun _ m =>
    (interior_subset (s := {p | Compatible f g p})) (h m)
  have off {a : Rep A.d A.r} (ha : Normalized A a) (x : S A.d)
      (hx : x ∉ interior (closure U)) : a.map x ≠ ↑(0 : V A.r) := by
    cases x with
    | none => exact a.based.trans_ne (OnePoint.coe_ne_infty _).symm
    | some x =>
      intro e
      obtain ⟨z,rfl⟩ := (ha.1 x).mp e
      exact hx (interior_maximal subset_closure o (i ⟨z,rfl⟩))
  have disk : IsCompact {x | (rad A.r).ρ x ≤ 1} := by
    change IsCompact {x : V A.r | ‖x‖ ≤ 1}
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : V A.r) 1
  have zz : OnePoint.some '' {x | (rad A.r).ρ x = 0} = ({↑(0 : V A.r)} : Set (S A.r)) := by
    change OnePoint.some '' {x : V A.r | ‖x‖ = 0} = _
    simp
  let L := fun z : I × S A.d => (↑(mix z.1 (coord (f.map z.2)) (coord (g.map z.2))) : S A.r)
  apply Collapse.local_comparison {↑(0 : V A.r)} ∞ (zz ▸ Collapse.radial_pinch (rad A.r) disk)
    ∞ _ _ f.based g.based (closure U) isClosed_closure (fun m => (good _ m).1 rfl)
    (off hf) (off hg) L
  · intro z hz
    obtain ⟨_,hu,hv,_⟩ := good z.2 hz
    have ca := (coord_cont _).comp_of_eq (f.map.continuous.comp continuous_snd).continuousAt
      (show (f.map ∘ Prod.snd) z = _ from hu)
    have cb := (coord_cont _).comp_of_eq (g.map.continuous.comp continuous_snd).continuousAt
      (show (g.map ∘ Prod.snd) z = _ from hv)
    apply ContinuousAt.continuousWithinAt
    exact OnePoint.continuous_coe.continuousAt.comp
      (((continuousAt_const.sub continuous_fst.subtype_val.continuousAt).smul ca).add
        (continuous_fst.subtype_val.continuousAt.smul cb))
  · intro p m
    simpa [L,mix] using (good p m).2.1.symm
  · intro p m
    simpa [L,mix] using (good p m).2.2.1.symm
  intro t p m
  unfold L
  rw [mem_singleton_iff,OnePoint.coe_eq_coe]
  exact (good p (closure_closure.subset m.1)).2.2.2 t (off hf p m.2)

def collapseClass (n : ℕ) := Classical.choose (FramedCollapse.collapseLaw n)
def zeroClass (n : ℕ) := Classical.choose (FramedCollapse.zeroLaw n)

lemma collapse_eq (a : Tube A) : collapseClass n (cls A) = stable A.size (collapseRep a) := by
  obtain ⟨u,h,hu,_⟩ := (Classical.choose_spec (FramedCollapse.collapseLaw n) A).2 a
  have hm : u.map = (collapseRep a).map := ContinuousMap.ext h
  have e : u = collapseRep a := by
    cases u
    cases he : collapseRep a
    rw [he] at hm
    congr
  exact hu.symm.trans (congrArg (stable A.size) e)

theorem recovery {u : Rep d k} (h : d = n+k) (ha : Extracts u A) :
    collapseClass n (cls A) = stable h u := by
  obtain ⟨hd,hr,hz,hg⟩ := ha
  subst hd hr
  let a := Classical.choice (tubes n A)
  rw [collapse_eq a]
  exact Quot.sound (.path h (normalized_path (normalizedTube a) (normalizedExtract u hz hg)))

lemma zero_eq {u : Rep d k} (h : d = n+k) (hu : Regular u) (ha : Extracts u A) :
    zeroClass n (stable h u) = cls A :=
  ((Classical.choose_spec (FramedCollapse.zeroLaw n) d k h u).2 hu).2 A ha

theorem collapse_zero_id : Function.RightInverse (zeroClass n) (collapseClass n) := by
  intro z
  refine Quot.inductionOn z ?_
  intro s
  obtain ⟨u,h,r⟩ := approximate _ _ s.rep
  obtain ⟨B,hb⟩ := extract n _ _ s.size u r
  change collapseClass n (zeroClass n (stable s.size s.rep)) = stable s.size s.rep
  have e : stable s.size s.rep = stable s.size u := Quot.sound (.path s.size h)
  rw [e,zero_eq s.size r hb,recovery s.size hb]

theorem collapse_surjective (n : ℕ) : Function.Surjective (collapseClass n) :=
  collapse_zero_id.surjective

end IndexGeometry.TOP05.Result42

namespace IndexGeometry.TOP05.Result42
open Set BordismSpec FramedCollapseSpec Result41Spec FramedCollapse
open scoped OnePoint unitInterval
variable {n m d k e l : ℕ}

def smashFun (f : Rep d k) (g : Rep e l) (z : S (d+e)) : S (k+l) :=
  z.elim ∞ fun v => pair (Prod.map f.map g.map (split (d := d) (l := e) v))

lemma smash_pair (f : Rep d k) (g : Rep e l) (p : S d × S e) :
    smashFun f g (pair p) = pair (Prod.map f.map g.map p) := by
  rcases p with ⟨x,y⟩
  cases x with
  | none =>
    change (∞ : S (k+l)) = pair (f.map ∞,g.map y)
    rw [f.based]
    rfl
  | some x =>
    cases y with
    | none =>
      change (∞ : S (k+l)) = pair (f.map ↑x,g.map ∞)
      rw [g.based]
      cases f.map ↑x <;> rfl
    | some y =>
      have h : split (d := d) (l := e) (Fin.appendHomeomorph d e (x,y)) = (↑x,↑y) := by
        unfold split
        rw [Homeomorph.symm_apply_apply]
      exact congrArg (pair ∘ Prod.map f.map g.map) h

def smashRep (f : Rep d k) (g : Rep e l) : Rep (d+e) (k+l) where
  map := ⟨smashFun f g,by
    apply (pair_quotient (d := d) (l := e)).continuous_iff.mpr
    exact (show smashFun f g ∘ pair = pair ∘ Prod.map f.map g.map from
      funext (smash_pair f g)).symm ▸
        pair_continuous.comp (f.map.continuous.prodMap g.map.continuous)⟩
  based := rfl

lemma smash_val (f : Rep d k) (g : Rep e l) (x : V d) (y : V e) :
    (smashRep f g).map ↑(join d e (x,y)) = pair (f.map ↑x,g.map ↑y) :=
  smash_pair f g (↑x,↑y)

lemma smash_zero (f : Rep d k) (g : Rep e l) (x : V d) (y : V e) :
    (smashRep f g).map ↑(join d e (x,y)) = ↑(0 : V (k+l)) ↔
      f.map ↑x = ↑(0 : V k) ∧ g.map ↑y = ↑(0 : V l) := by
  rw [smash_val,← map_zero (join k l)]
  cases f.map ↑x with
  | none => exact iff_of_false (OnePoint.infty_ne_coe _) (fun h => OnePoint.infty_ne_coe _ h.1)
  | some a =>
    cases g.map ↑y with
    | none => exact iff_of_false (OnePoint.infty_ne_coe _) (fun h => OnePoint.infty_ne_coe _ h.2)
    | some b =>
      change (↑(join k l (a,b)) : S (k+l)) = ↑(join k l 0) ↔ (↑a : S k) = ↑(0 : V k) ∧ (↑b : S l) = ↑(0 : V l)
      rw [OnePoint.coe_eq_coe,(join k l).injective.eq_iff]
      simp

open Result41

abbrev cart (A : F n) (B : F m) : F (n+m) :=
  relabel Result42Spec.forget (Rectangle.product A B)

lemma frame_sum {q p : ℕ} (a : Datum .framed k d q) (b : Datum .framed l e p)
    (hq : q = k) (hp : p = l) (v : V k) (w : V l) :
    frame (Blocks.sum a b) (congrArg₂ (·+·) hq hp) (join k l (v,w)) =
      join d e (frame a hq v,frame b hp w) := by
  subst q p
  let u := (coordIso a rfl).symm v
  let t := (coordIso b rfl).symm w
  obtain ⟨z,hz,hh⟩ := (Blocks.ordered_sum a b).2.1 u t
  have h : coordIso (Blocks.sum a b) rfl z = join k l (v,w) := by
    have hv : (a.iso u).val = v := (coordIso a rfl).apply_symm_apply _
    have hw : (b.iso t).val = w := (coordIso b rfl).apply_symm_apply _
    rw [hv,hw] at hh
    exact hh
  rw [← h]
  change ((coordIso (Blocks.sum a b) rfl).symm _).val = _
  rw [LinearEquiv.symm_apply_apply]
  exact hz

lemma normal_cart (A : F n) (B : F m) (x : A.M) (y : B.M) (v : V A.r) (w : V B.r) :
    normalAdd (cart A B) ((x,y),join A.r B.r (v,w)) =
      join A.d B.d (normalAdd A (x,v),normalAdd B (y,w)) := by
  change join A.d B.d (A.emb x,B.emb y) +
    frame (Blocks.sum (A.data x) (B.data y)) _ (join A.r B.r (v,w)) =
    join A.d B.d ((A.emb x,B.emb y) +
      (frame (A.data x) (A.framedStage rfl) v,frame (B.data y) (B.framedStage rfl) w))
  rw [frame_sum _ _ (A.framedStage rfl) (B.framedStage rfl),map_add]

/-- Use the product of the two divided normal maps in ambient block order. -/
lemma normalized_smash {A : F n} {B : F m} {f : Rep A.d A.r} {g : Rep B.d B.r}
    (hf : Normalized A f) (hg : Normalized B g) :
    Normalized (cart A B) (smashRep f g) := by
  constructor
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (join A.d B.d).surjective z
    erw [smash_zero,hf.1,hg.1]
    constructor
    · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      exact ⟨(a,b),rfl⟩
    rintro ⟨⟨a,b⟩,h⟩
    have hh : (A.emb a,B.emb b) = (x,y) := (join A.d B.d).injective h
    exact ⟨⟨a,congrArg Prod.fst hh⟩,⟨b,congrArg Prod.snd hh⟩⟩
  obtain ⟨D,hD⟩ := hf.2
  obtain ⟨E,hE⟩ := hg.2
  let j := join A.r B.r
  let u : Rays (cart A B) → Rays A := fun z =>
    ((z.1.1,z.1.2.1.1,(j.symm z.1.2.2).1),z.2)
  let v : Rays (cart A B) → Rays B := fun z =>
    ((z.1.1,z.1.2.1.2,(j.symm z.1.2.2).2),z.2)
  have cu : Continuous u := by
    have cp : Continuous (fun z : Rays (cart A B) => (show A.M × B.M from z.1.2.1)) :=
      (Rectangle.diffeo A.closed B.M).symm.continuous.comp continuous_fst.snd.fst
    exact (continuous_fst.fst.prodMk (cp.fst.prodMk
      (j.symm.continuous.comp continuous_fst.snd.snd).fst)).prodMk continuous_snd
  have cv : Continuous v := by
    have cp : Continuous (fun z : Rays (cart A B) => (show A.M × B.M from z.1.2.1)) :=
      (Rectangle.diffeo A.closed B.M).symm.continuous.comp continuous_fst.snd.fst
    exact (continuous_fst.fst.prodMk (cp.snd.prodMk
      (j.symm.continuous.comp continuous_fst.snd.snd).snd)).prodMk continuous_snd
  refine ⟨fun z => j (D (u z),E (v z)),fun p => ?_⟩
  obtain ⟨ca,ea,ha⟩ := hD (u (p,0)).1
  obtain ⟨cb,eb,hb⟩ := hE (v (p,0)).1
  refine ⟨j.continuous.continuousAt.comp
    ((ca.comp_of_eq cu.continuousAt rfl).prodMk_nhds (cb.comp_of_eq cv.continuousAt rfl)),?_,?_⟩
  · exact (congrArg j (Prod.ext ea eb)).trans (j.apply_symm_apply p.2.2)
  filter_upwards [cu.continuousAt.eventually ha,cv.continuousAt.eventually hb] with z h1 h2
  have ray : rayPoint (cart A B) z =
      join A.d B.d (rayPoint A (u z),rayPoint B (v z)) := by
    let a := j.symm z.1.2.2
    change normalAdd (cart A B) (z.1.2.1,z.2 • z.1.2.2) = _
    have eq : j (z.2 • a.1,z.2 • a.2) = z.2 • z.1.2.2 :=
      (map_smul j z.2 a).trans (congrArg (z.2 • ·) (j.apply_symm_apply _))
    rw [← eq]
    exact normal_cart A B _ _ _ _
  erw [ray,smash_val,h1,h2,← map_smul]
  rfl

end IndexGeometry.TOP05.Result42

namespace IndexGeometry.TOP05.Result42
open Set BordismSpec FramedCollapseSpec Result41Spec FramedCollapse Result41
open scoped OnePoint unitInterval
variable {n m d k e l : ℕ}

lemma normalized_class {A : F n} {f : Rep A.d A.r} (hf : Normalized A f) :
    collapseClass n (cls A) = stable A.size f := by
  let a := Classical.choice (tubes n A)
  rw [collapse_eq a]
  exact Quot.sound (.path A.size (normalized_path (normalizedTube a) hf))

lemma pair_join (x : S k) (y : S l) : pair (x,y) = Result42Spec.join x y := by
  cases x <;> cases y <;> rfl

theorem product_image (A : F n) (B : F m) (C : Cycle .framed (n+m) (Unit × Unit))
    (h : Product A B C) :
    Result42Spec.Smash (collapseClass n (cls A)) (collapseClass m (cls B))
      (collapseClass (n+m) (cls (relabel Result42Spec.forget C))) := by
  obtain ⟨P,Q,hp,hq,h⟩ := h
  let a := Classical.choice (tubes n P)
  let b := Classical.choice (tubes m Q)
  have he : cls (cart P Q) = cls (relabel Result42Spec.forget C) :=
    congrArg (push Result42Spec.forget) (Blocks.product_unique h)
  rw [← he,cls_stable (show Stable A P from ⟨.add hp⟩),
    cls_stable (show Stable B Q from ⟨.add hq⟩)]
  refine ⟨P.d,P.r,Q.d,Q.r,P.size,Q.size,collapseRep a,collapseRep b,
    smashRep (collapseRep a) (collapseRep b),h.1,h.2.1,(collapse_eq a).symm,
    (collapse_eq b).symm,(normalized_class
      (normalized_smash (normalizedTube a) (normalizedTube b))).symm,?_⟩
  intro x y
  exact (smash_val _ _ x y).trans (pair_join _ _)

end IndexGeometry.TOP05.Result42

namespace IndexGeometry.TOP05.Result42
open Set BordismSpec FramedCollapseSpec Result41Spec FramedCollapse Result41
open scoped OnePoint unitInterval
variable {n m d k e l : ℕ}

lemma smash_path {f f' : Rep d k} {g g' : Rep e l}
    (hf : f.map.HomotopicRel f'.map {∞}) (hg : g.map.HomotopicRel g'.map {∞}) :
    (smashRep f g).map.HomotopicRel (smashRep f' g').map {∞} := by
  obtain ⟨H⟩ := hf
  obtain ⟨G⟩ := hg
  let a : I → Rep d k := fun t =>
    ⟨⟨fun x => H (t,x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (H.eq_fst t (mem_singleton _)).trans f.based⟩
  let b : I → Rep e l := fun t =>
    ⟨⟨fun x => G (t,x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (G.eq_fst t (mem_singleton _)).trans g.based⟩
  let q : I × S d × S e → I × S (d+e) := Prod.map id pair
  have cq : Continuous q := continuous_id.prodMap pair_continuous
  have hq : IsQuotientMap q := cq.isClosedMap.isQuotientMap cq
    (Function.surjective_id.prodMap pair_quotient.surjective)
  let K : I × S (d+e) → S (k+l) := fun p => smashFun (a p.1) (b p.1) p.2
  have ck : Continuous K := by
    apply hq.continuous_iff.mpr
    have he : K ∘ q = fun p => pair (H (p.1,p.2.1),G (p.1,p.2.2)) :=
      funext fun p => smash_pair (a p.1) (b p.1) p.2
    rw [he]
    exact pair_continuous.comp
      ((H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
       (G.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))
  refine ⟨{ toFun := K, continuous_toFun := ck, map_zero_left := ?_,
            map_one_left := ?_, prop' := ?_ }⟩
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (pair_quotient (d := d) (l := e)).surjective z
    exact (smash_pair (a 0) (b 0) (x,y)).trans
      ((congrArg pair (Prod.ext (H.apply_zero x) (G.apply_zero y))).trans
        (smash_pair f g (x,y)).symm)
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (pair_quotient (d := d) (l := e)).surjective z
    exact (smash_pair (a 1) (b 1) (x,y)).trans
      ((congrArg pair (Prod.ext (H.apply_one x) (G.apply_one y))).trans
        (smash_pair f' g' (x,y)).symm)
  · rintro t x rfl
    rfl

lemma smash_eq {f : Rep d k} {g : Rep e l} {p : Rep (d+e) (k+l)}
    (hp : ∀ x : V d, ∀ y : V e, p.map ↑(Fin.append x y) =
      Result42Spec.join (f.map ↑x) (g.map ↑y)) : p = smashRep f g := by
  have hm : p.map = (smashRep f g).map := by
    ext z
    cases z with
    | none => exact p.based
    | some z =>
      obtain ⟨⟨x,y⟩,rfl⟩ := (join d e).surjective z
      exact (hp x y).trans ((pair_join _ _).symm.trans (smash_val f g x y).symm)
  cases p
  cases he : smashRep f g
  rw [he] at hm
  congr

lemma smash_geometry {x : Stem n} {y : Stem m} {z : Stem (n+m)}
    (h : Result42Spec.Smash x y z) :
    ∃ (A : F n) (B : F m), Even A.r ∧ Even B.r ∧
      zeroClass n x = cls A ∧ zeroClass m y = cls B ∧
      collapseClass (n+m) (cls (cart A B)) = z := by
  obtain ⟨d,k,e,l,hd,he,f,g,p,hk,hl,rfl,rfl,rfl,hp⟩ := h
  obtain ⟨u,hu,ru⟩ := approximate _ _ f
  obtain ⟨v,hv,rv⟩ := approximate _ _ g
  obtain ⟨A,ha⟩ := extract n d k hd u ru
  obtain ⟨B,hb⟩ := extract m e l he v rv
  have za : zeroClass n (stable hd f) = cls A :=
    (congrArg (zeroClass n) (show stable hd f = stable hd u from Quot.sound (.path hd hu))).trans
      (zero_eq hd ru ha)
  have zb : zeroClass m (stable he g) = cls B :=
    (congrArg (zeroClass m) (show stable he g = stable he v from Quot.sound (.path he hv))).trans
      (zero_eq he rv hb)
  obtain ⟨a,b,hz,hf⟩ := ha
  obtain ⟨c,t,hw,hg⟩ := hb
  subst a b c t
  refine ⟨A,B,hk,hl,za,zb,?_⟩
  rw [smash_eq hp,normalized_class (normalized_smash (normalizedExtract u hz hf)
    (normalizedExtract v hw hg))]
  exact Quot.sound (.path (cart A B).size (smash_path hu hv).symm)

theorem smash_unique (n m : ℕ) (x : Stem n) (y : Stem m) (z w : Stem (n+m))
    (hz : Result42Spec.Smash x y z) (hw : Result42Spec.Smash x y w) : z = w := by
  obtain ⟨A,B,ha,hb,ax,by',rfl⟩ := smash_geometry hz
  obtain ⟨C,D,hc,hd,cx,dy,rfl⟩ := smash_geometry hw
  have eq := (Result41.groupLaw .framed n Unit).1
  have eq' := (Result41.groupLaw .framed m Unit).1
  have h := Rectangle.compatible_of_growth Motion.growth ha hc hb hd
    ((eq A C).mp (ax.symm.trans cx)) ((eq' B D).mp (by'.symm.trans dy))
  exact congrArg (collapseClass (n+m)) (congrArg (push Result42Spec.forget) (Quot.sound h))

end IndexGeometry.TOP05.Result42

namespace IndexGeometry.TOP05.Result42.Smoothing
open Set Filter Topology BordismSpec FramedCollapse FramedCollapseSpec Result41Spec
open scoped Manifold ContDiff
open SmoothManifolds.EuclideanTubular.NormalFrames
open SmoothManifolds.EuclideanTubularData (dotOrthogonal)
variable {n : ℕ}

abbrev Mat (A : F n) := V A.r →L[ℝ] V A.d
def basisMap (A : F n) (x : A.M) : Mat A := frame (A.data x) (A.framedStage rfl)
lemma continuous_basis (A : F n) : Continuous (basisMap A) :=
  frame_cont _ A.regular

lemma pointInterior (A : F n) (x : A.M) : A.M.model.IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  change x ∉ A.M.model.boundary A.M
  simp [A.closed.2]

lemma chart_normal (A : F n) (x : A.M) :
    let e := extChartAt A.M.model x
    let D := fderiv ℝ (A.emb ∘ e.symm)
    ∀ᶠ y in 𝓝 x, (A.data y).normal =
      dotOrthogonal (LinearMap.range (D (e y)).toLinearMap) := by
  intro e D
  filter_upwards [(normal_chart A.embedded x (pointInterior A x)).2.2] with y hy
  rw [hy]
  apply SetLike.ext
  intro v
  rw [A.normal y]
  exact ⟨fun p _ ⟨u,hu⟩ => hu ▸ p u,fun p u => p _ ⟨u,rfl⟩⟩

def Lies (A : F n) (x : A.M) (L : Mat A) := ∀ v, L v ∈ (A.data x).normal

lemma local_section (A : F n) (x : A.M) :
    ∃ P : A.M → Mat A, P x = basisMap A x ∧
      ∀ᶠ y in 𝓝 x, ContMDiffAt A.M.model 𝓘(ℝ, Mat A) ∞ P y ∧ Lies A y (P y) := by
  let e := extChartAt A.M.model x
  let D := fderiv ℝ (A.emb ∘ e.symm)
  have hx := pointInterior A x
  obtain ⟨cg,hi,_⟩ := normal_chart A.embedded x hx
  have ht : e x ∈ interior e.target := ModelWithCorners.isInteriorPoint_iff.mp hx
  obtain ⟨U,o,_,m,B,K,cb,_,bk⟩ := exists_local_normal_frames isOpen_interior D
    (cg.fderiv_of_isOpen isOpen_interior (by simp)) _ ht hi
  let L := (K (e x)).comp (basisMap A x)
  refine ⟨fun y => (B (e y)).comp L,?_,?_⟩
  · ext v : 1
    apply (bk _ m).2.2
    rw [← (chart_normal A x).self_of_nhds]
    exact (frame_range _ _ _).mp ⟨v,rfl⟩
  have ce : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  filter_upwards [ce.eventually (o.eventually_mem m),chart_normal A x,
    extChartAt_source_mem_nhds (I := A.M.model) x] with y hy hn hs
  constructor
  · have c : ContMDiffAt A.M.model 𝓘(ℝ,V A.M.dim) ∞ e y :=
      (contMDiffOn_extChartAt (I := A.M.model) (x := x)).contMDiffAt ((chartAt _ x).open_source.mem_nhds (by rwa [← extChartAt_source A.M.model x]))
    exact (((cb.contDiffAt (o.mem_nhds hy)).contMDiffAt).comp y c).clm_comp contMDiffAt_const
  intro v
  rw [hn,← (bk _ hy).1]
  exact ⟨L v,rfl⟩

set_option maxHeartbeats 350000 in
/-- Local smooth normal sections can be glued within a convex ball about the continuous frame. The radius works uniformly on the compact core. -/
lemma smooth_section (A : F n) :
    ∃ P : A.M → Mat A, ContMDiff A.M.model 𝓘(ℝ,Mat A) ∞ P ∧
      (∀ x, Lies A x (P x)) ∧ ∀ (t : Time) (x : A.M),
        Function.Injective (basisMap A x + t.val • (P x - basisMap A x)) := by
  let := A.closed.1
  let U := {p : A.M × Mat A | Function.Injective (basisMap A p.1 + p.2)}
  have op : IsOpen U := ContinuousLinearMap.isOpen_injective.preimage
    (((continuous_basis A).comp continuous_fst).add continuous_snd)
  have sub : univ ×ˢ ({0} : Set (Mat A)) ⊆ U := by
    rintro ⟨x,z⟩ ⟨_,hz⟩
    change z = 0 at hz
    change Function.Injective (basisMap A x + z)
    rw [hz,add_zero]
    exact frame_inj _ _
  obtain ⟨_,W,_,o,i,j,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton op sub
  obtain ⟨r,hr,m⟩ := Metric.isOpen_iff.mp o _ (j (mem_singleton _))
  let T := fun x => {L | Lies A x L} ∩ Metric.ball (basisMap A x) r
  have cv (x) : Convex ℝ (T x) := by
    refine Convex.inter ?_ (convex_ball _ _)
    intro a ha b hb s t _ _ _ v
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (ha v)) (Submodule.smul_mem _ _ (hb v))
  have loc (x : A.M) : ∃ V ∈ 𝓝 x, ∃ P : A.M → Mat A,
      ContMDiffOn A.M.model 𝓘(ℝ,Mat A) ∞ P V ∧ ∀ y ∈ V, P y ∈ T y := by
    obtain ⟨P,hx,hp⟩ := local_section A x
    have c := hp.self_of_nhds.1.continuousAt.dist (continuous_basis A).continuousAt
    have hh := hp.and (c.eventually (gt_mem_nhds
      (show dist (P x) (basisMap A x) < r by simpa [hx] using hr)))
    exact ⟨{y | (ContMDiffAt A.M.model 𝓘(ℝ, Mat A) ∞ P y ∧ Lies A y (P y)) ∧ dist (P y) (basisMap A y) < r},hh,P,fun _ hy => hy.1.1.contMDiffWithinAt,fun _ hy => ⟨hy.1.2,hy.2⟩⟩
  obtain ⟨P,hP⟩ := exists_contMDiffMap_forall_mem_convex_of_local A.M.model cv loc
  refine ⟨P,P.contMDiff,fun x => (hP x).1,?_⟩
  intro t x
  change (x, t.val • (P x - basisMap A x)) ∈ U
  refine h ⟨i (mem_univ x),m ?_⟩
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2)
    (by simpa only [Metric.mem_ball,dist_eq_norm] using (hP x).2)

variable {r d q : ℕ}

def alter (a : Datum .framed r d q) (h : q = r) (R : V r ≃ₗ[ℝ] a.normal) :
    Datum .framed r d q :=
  { a with iso := R.symm.trans ((coordIso a h).symm.trans a.iso) }

lemma alter_start (a : Datum .framed r d q) (h : q = r) (R : V r ≃ₗ[ℝ] a.normal)
    (he : ∀ v, (R v).val = frame a h v) : alter a h R = a := by
  have eq : R = (coordIso a h).symm := LinearEquiv.ext fun v => Subtype.ext (he v)
  subst R
  have ee : ((coordIso a h).symm.symm.trans ((coordIso a h).symm.trans a.iso)) = a.iso := by
    ext v : 1
    simp
  unfold alter
  rw [ee]

lemma alter_frame (a : Datum .framed r d q) (h : q = r) (R : V r ≃ₗ[ℝ] a.normal)
    (v : V r) : frame (alter a h R) h v = (R v).val := by
  let e := coordIso (alter a h R) h
  have eq : e (R v) = v := by
    change coordIso a h ((coordIso a h).symm (R.symm (R v))) = v
    simp
  exact congrArg Subtype.val (e.symm_apply_eq.mpr eq.symm)

lemma alter_regular {X : Type} [TopologicalSpace X] {a : X → Datum .framed r d q}
    (h : q = r) (R : ∀ x, V r ≃ₗ[ℝ] (a x).normal)
    (c : ∀ v, Continuous fun x => (R x v).val) :
    Family fun x => alter (a x) h (R x) := by
  subst q
  intro x
  let b := Pi.basisFun ℝ (Fin r)
  refine ⟨univ,isOpen_univ,mem_univ _,fun y => b.map (R y.val),
    fun i => (c (b i)).comp continuous_subtype_val,?_,?_⟩
  · intro i
    apply (continuous_const (y := b i)).congr
    intro y
    change b i = coordIso (a y.val) rfl ((coordIso (a y.val) rfl).symm
      ((R y.val).symm (R y.val (b i))))
    simp
  intro y
  rw [Grass.unsigned _ (by intro h; cases h),Grass.unsigned _ (by intro h; cases h)]

/-- Transport the specified isomorphism through the entire straight-line family of frames. -/
lemma smooth_cycle (A : F n) :
    ∃ B : F n, cls A = cls B ∧ ContMDiff B.M.model 𝓘(ℝ,Mat B) ∞ (basisMap B) := by
  obtain ⟨P,cp,hp,hi⟩ := smooth_section A
  let G : Time × A.M → Mat A := fun z =>
    basisMap A z.2 + z.1.val • (P z.2 - basisMap A z.2)
  have cg : Continuous G := ((continuous_basis A).comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul
      ((cp.continuous.comp continuous_snd).sub ((continuous_basis A).comp continuous_snd)))
  have hn (z : Time × A.M) : Lies A z.2 (G z) := by
    intro v
    have m : basisMap A z.2 v ∈ (A.data z.2).normal := (frame_range _ _ _).mp ⟨v,rfl⟩
    exact Submodule.add_mem _ m (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hp _ _) m))
  let L := fun z => (G z).toLinearMap.codRestrict (A.data z.2).normal (hn z)
  have bij (z : Time × A.M) : Function.Bijective (L z) := by
    have inj : Function.Injective (L z) := fun _ _ e => hi z.1 z.2 (congrArg Subtype.val e)
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (coordIso (A.data z.2) (A.framedStage rfl)).symm.finrank_eq).mp inj⟩
  let R := fun z => LinearEquiv.ofBijective (L z) (bij z)
  let D := fun z : Time × A.M => alter (A.data z.2) (A.framedStage rfl) (R z)
  have reg : Family D := alter_regular (a := A.data ∘ Prod.snd) (A.framedStage rfl) R
    (fun _ => cg.clm_apply continuous_const)
  let B : F n := { A with
    data := fun x => D (1,x)
    normal := A.normal
    regular := DeformationTrace.family_comp reg (continuous_const.prodMk continuous_id) }
  have path : Deformation A B := { NormalTransport.stationary A with
    data := D
    regular := reg
    normal := fun _ => A.normal
    start := fun x => ⟨rfl,alter_start _ _ _ (fun v => by
      change G (0,x) v = basisMap A x v
      simp [G])⟩
    finish := fun x => ⟨rfl,DeformationTrace.carries_id _⟩ }
  refine ⟨B,Result41.cls_stable ⟨.deform path⟩,?_⟩
  have he : basisMap B = P := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    refine (alter_frame (A.data x) (A.framedStage rfl) (R (1,x)) v).trans ?_
    change G (1,x) v = P x v
    simp [G]
  rw [he]
  exact cp

lemma inverse_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : E → V d} {x : E} {L : E ≃L[ℝ] V d} {p : Rep d r} {s : E →L[ℝ] V r}
    (c : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ H z)
    (dh : HasFDerivAt H L.toContinuousLinearMap x)
    (h : ∀ᶠ z in 𝓝 x, p.map ↑(H z) = ↑(s z)) :
    SmoothNear (values p) (H x) ∧ ∀ᶠ y : V d in 𝓝 (H x), p.map ↑y = ↑(values p y) := by
  let e := c.self_of_nhds.toOpenPartialHomeomorph H dh (by simp)
  have m : x ∈ e.source := c.self_of_nhds.mem_toOpenPartialHomeomorph_source dh (by simp)
  have te : Tendsto e.symm (𝓝 (H x)) (𝓝 x) := by
    change Tendsto e.symm (𝓝 (e x)) (𝓝 x)
    simpa only [e.left_inv m] using (e.symm.continuousAt (e.map_source m)).tendsto
  have ht : e.target ∈ 𝓝 (H x) := e.open_target.mem_nhds (e.map_source m)
  have inv : ∀ᶠ z in 𝓝 x, (fderiv ℝ H z).IsInvertible := by
    have hi : (fderiv ℝ H x).IsInvertible := ⟨L,dh.fderiv.symm⟩
    exact (c.self_of_nhds.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds
  have hv : ∀ᶠ y : V d in 𝓝 (H x), p.map ↑y = ↑(s (e.symm y)) := by
    filter_upwards [ht,te.eventually h] with y hy hy'
    exact (congrArg (fun u : V d => p.map ↑u) (e.right_inv hy).symm).trans hy'
  have eq : values p =ᶠ[𝓝 (H x)] s ∘ e.symm := hv.mono fun _ hh => congrArg coord hh
  refine ⟨near_congr ?_ eq,?_⟩
  · have sm : ∀ᶠ y in 𝓝 (H x), ContDiffAt ℝ ∞ (s ∘ e.symm) y := by
      filter_upwards [ht,te.eventually c,te.eventually inv] with y hy cy iy
      obtain ⟨J,hj⟩ := iy
      have hJ := (cy.differentiableAt (by simp)).hasFDerivAt
      rw [← hj] at hJ
      exact s.contDiff.contDiffAt.comp y (e.contDiffAt_symm hy hJ cy)
    obtain ⟨U,i,o,m⟩ := mem_nhds_iff.mp sm
    exact ⟨U,o,m,fun y hy => (show ContDiffAt ℝ ∞ (s ∘ e.symm) y from i hy).contDiffWithinAt⟩
  filter_upwards [hv,eq] with y hy ey
  rw [ey]
  exact hy

lemma projection_smooth (A : F n) (c : ContMDiff A.M.model 𝓘(ℝ,Mat A) ∞ (basisMap A))
    (p : Rep A.d A.r) (x : A.M)
    (hp : ∀ᶠ z in 𝓝 (x,(0 : V A.r)), p.map ↑(normalAdd A z) = ↑z.2) :
    SmoothNear (values p) (A.emb x) ∧
    (∀ᶠ y : V A.d in 𝓝 (A.emb x), p.map ↑y = ↑(values p y)) ∧
    ∀ v, fderiv ℝ (values p) (A.emb x) (basisMap A x v) = v := by
  let e := extChartAt A.M.model x
  let g := A.emb ∘ e.symm
  let B := basisMap A ∘ e.symm
  let D := fderiv ℝ g (e x)
  let H := fun z : V A.M.dim × V A.r => g z.1 + B z.1 z.2
  have hx := pointInterior A x
  obtain ⟨cg,hi,_⟩ := normal_chart A.embedded x hx
  have ht : e x ∈ interior e.target := ModelWithCorners.isInteriorPoint_iff.mp hx
  have he : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have cb (u) (hu : u ∈ interior e.target) : ContDiffAt ℝ ∞ B u :=
    ((c _).comp _ ((contMDiffOn_extChartAt_symm (I := A.M.model) (n := ∞) x).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hu))).contDiffAt
  have sm : ∀ᶠ z in 𝓝 (e x,(0 : V A.r)), ContDiffAt ℝ ∞ H z := by
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_interior.eventually_mem ht)]
      with z hz
    exact ((cg.contDiffAt (isOpen_interior.mem_nhds hz)).comp z contDiffAt_fst).add
      (((cb _ hz).comp z contDiffAt_fst).clm_apply contDiffAt_snd)
  have be : B (e x) = basisMap A x := congrArg (basisMap A) he
  let E := (coordIso (A.data x) (A.framedStage rfl)).symm.trans
    (LinearEquiv.ofEq _ _ (chart_normal A x).self_of_nhds)
  have bij := SmoothManifolds.EuclideanTubular.normal_sum_bijective _ D hi rfl E
    (B (e x)) (fun v => by rw [be]; rfl)
  let L := (LinearEquiv.ofBijective (D.coprod (B (e x))).toLinearMap bij).toContinuousLinearEquiv
  have dc := ((cg.contDiffAt (isOpen_interior.mem_nhds ht)).differentiableAt
    (by simp)).hasFDerivAt.comp (e x,(0 : V A.r)) (hasFDerivAt_fst (𝕜 := ℝ))
  have dh : HasFDerivAt H L.toContinuousLinearMap (e x,0) := dc.add
    (SmoothManifolds.EuclideanTubular.NormalFrames.hasFDerivAt_varying_linear_zero
      ((cb _ ht).differentiableAt (by simp)))
  have ts : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have h := (continuousOn_extChartAt_symm x).continuousAt (mem_interior_iff_mem_nhds.mp ht)
    simpa only [he] using (show ContinuousAt e.symm (e x) from h).tendsto
  have tp : Tendsto (fun z : V A.M.dim × V A.r => (e.symm z.1,z.2))
      (𝓝 (e x,0)) (𝓝 (x,0)) :=
    (ts.comp (continuous_fst.tendsto (e x,(0 : V A.r)))).prodMk_nhds (continuous_snd.tendsto _)
  have hh := inverse_smooth (p := p) (s := ContinuousLinearMap.snd ℝ (V A.M.dim) (V A.r)) sm dh
    (tp.eventually hp)
  rw [show H (e x,0) = A.emb x by simp [H,g,he]] at hh
  refine ⟨hh.1,hh.2,?_⟩
  let u := fun v => A.emb x + basisMap A x v
  have eu : values p ∘ u =ᶠ[𝓝 (0 : V A.r)] id := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hp]
      with v hv
    exact congrArg coord hv
  have du : HasFDerivAt u (basisMap A x) 0 := (basisMap A x).hasFDerivAt.const_add _
  obtain ⟨U,o,m,s⟩ := hh.1
  have h := ((s.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  have hu : u 0 = A.emb x := by simp [u]
  have h' : HasFDerivAt (values p) (fderiv ℝ (values p) (A.emb x)) (u 0) := hu.symm ▸ h
  exact fun v => DFunLike.congr_fun ((h'.comp 0 du).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq eu)) v

def adjustChart (c : ℝ) (v : V r) := (1 + c * cut v * ‖v‖)⁻¹ • v

lemma adjustPos (c : ℝ) (hc : 0 ≤ c) (v : V r) : 0 < 1 + c * cut v * ‖v‖ :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hc (le_max_left _ _)) (norm_nonneg _))

lemma adjustCont {c : ℝ} (hc : 0 ≤ c) :
    Continuous (OnePoint.map (adjustChart (r := r) c)) := by
  have cv : Continuous (adjustChart (r := r) c) :=
    (continuous_const.add ((continuous_const.mul cut_cont).mul continuous_norm) |>.inv₀
      (fun v => (adjustPos c hc v).ne')).smul continuous_id
  apply continuous_iff_continuousAt.mpr
  intro y
  cases y with
  | coe v => exact OnePoint.continuousAt_coe.mpr (OnePoint.continuous_coe.comp cv).continuousAt
  | infty =>
    apply continuousAt_id.congr
    filter_upwards [far] with y hy
    cases y with
    | infty => rfl
    | coe v =>
      have hv : 2 ≤ ‖v‖ := hy.resolve_left (OnePoint.coe_ne_infty _)
      have e : cut v = 0 := max_eq_left (min_le_of_right_le (sub_nonpos.mpr hv))
      change (↑v : S r) = ↑(adjustChart c v)
      simp [adjustChart,e]

/-- Undo the radial compression near the core while leaving the pole fixed. The resulting map is smooth in a neighborhood of every zero. -/
lemma regular_model (A : F n) (sm : ContMDiff A.M.model 𝓘(ℝ,Mat A) ∞ (basisMap A)) :
    ∃ p : Rep A.d A.r, Regular p ∧ Extracts p A := by
  obtain ⟨c,he,hc⟩ := ((cycle_open A).and (eventually_ge_atTop (0:ℝ))).exists
  let a := canonical A c he
  let p : Rep A.d A.r := ⟨⟨_,(adjustCont hc).comp (collapseRep a).map.continuous⟩,rfl⟩
  have hz (x : V A.d) : p.map ↑x = ↑(0 : V A.r) ↔ x ∈ range A.emb := by
    rw [← collapse_zero a]
    change OnePoint.map (adjustChart c) ((collapseRep a).map ↑x) = _ ↔ _
    cases (collapseRep a).map ↑x with
    | none => rfl
    | some v =>
      change (↑(adjustChart c v) : S A.r) = ↑(0 : V A.r) ↔ (↑v : S A.r) = ↑(0 : V A.r)
      rw [OnePoint.coe_eq_coe,OnePoint.coe_eq_coe]
      simp [adjustChart,(adjustPos c hc v).ne']
  have proj (x : A.M) : ∀ᶠ z in 𝓝 (x,(0 : V A.r)), p.map ↑(normalAdd A z) = ↑z.2 := by
    have zero : squeeze c (0 : V A.r) = 0 := by simp [squeeze]
    have eo := (IsOpenEmbedding.id (X := A.M)).prodMap (squeeze_open (k := A.r) hc)
    have ee := eo.map_nhds_eq (x,0)
    rw [show Prod.map id (squeeze c) (x,(0 : V A.r)) = (x,0) by simp [zero]] at ee
    rw [← ee]
    apply eventually_map.mpr
    filter_upwards [continuous_snd.norm.continuousAt.eventually (gt_mem_nhds
      (show ‖(0 : V A.r)‖ < 1 by simp))] with z hv
    have e : cut z.2 = 1 := by
      unfold cut
      rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
    have eq : (collapseRep a).map ↑(a.e z) = ↑z.2 :=
      (project_iff a.embedding.injective _ _).mpr ⟨z.1,rfl⟩
    change OnePoint.map (adjustChart c) ((collapseRep a).map ↑(a.e z)) = ↑(squeeze c z.2)
    rw [eq]
    simp [adjustChart,e,squeeze]
  have h := fun x => projection_smooth A sm p x (proj x)
  refine ⟨p,?_,rfl,rfl,Set.ext hz,?_⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := (hz y).mp hy
    exact ⟨values p,(h x).2.1,(h x).1,fun v => ⟨_,(h x).2.2 v⟩⟩
  intro x
  refine ⟨values p,(h x).2.1,(h x).1,?_⟩
  intro u
  have e := (h x).2.2 (coordIso (A.data x) (A.framedStage rfl) u)
  have b : basisMap A x (coordIso (A.data x) (A.framedStage rfl) u) = u.val :=
    congrArg Subtype.val ((coordIso _ _).symm_apply_apply u)
  rw [b,coordIso_val] at e
  exact e

end IndexGeometry.TOP05.Result42.Smoothing

namespace IndexGeometry.TOP05.Result42
open Set Filter Topology BordismSpec FramedCollapse FramedCollapseSpec Result41Spec
open scoped OnePoint unitInterval
variable {n : ℕ}

theorem zero_collapse_id : Function.LeftInverse (zeroClass n) (collapseClass n) := by
  intro z
  refine Quot.inductionOn z ?_
  intro A
  obtain ⟨B,h,sm⟩ := Smoothing.smooth_cycle A
  obtain ⟨p,r,e⟩ := Smoothing.regular_model B sm
  change zeroClass n (collapseClass n (cls A)) = cls A
  rw [h,recovery B.size e,zero_eq B.size r e]

def pt (n : ℕ) : Result42Spec.Ωfr n ≃ Stem n :=
  ⟨collapseClass n,zeroClass n,zero_collapse_id,collapse_zero_id⟩

end IndexGeometry.TOP05.Result42

namespace IndexGeometry.TOP05.Result42
open Set Filter Topology BordismSpec FramedCollapse FramedCollapseSpec Result41Spec Result41
open scoped OnePoint unitInterval
variable {n d k : ℕ}

def Separate (f g p : Rep d k) : Prop :=
  ∀ x : V d, (p.map ↑x = f.map ↑x ∧ g.map ↑x = ∞) ∨
    (p.map ↑x = g.map ↑x ∧ f.map ↑x = ∞)

variable {f g p : Rep d k}

lemma Separate.flip (h : Separate f g p) : Separate g f p := fun x => (h x).symm

lemma Separate.germ (h : Separate f g p) {x : V d} (hx : f.map ↑x = ↑(0 : V k)) :
    ∀ᶠ y : V d in 𝓝 x, p.map ↑y = f.map ↑y := by
  have ne := hx.trans_ne (OnePoint.coe_ne_infty _)
  have c := (f.map.continuous.comp OnePoint.continuous_coe).continuousAt (x := x)
  filter_upwards [c.eventually (isClosed_singleton.isOpen_compl.mem_nhds ne)] with y hy
  exact ((h y).resolve_right (fun t => hy t.2)).1

lemma Separate.regular (h : Separate f g p) (hp : Regular p) : Regular f := by
  intro x hx
  have he := h.germ hx
  obtain ⟨u,hu,s,r⟩ := hp x (he.self_of_nhds.trans hx)
  exact ⟨u,(he.and hu).mono fun _ hy => hy.1.symm.trans hy.2,s,r⟩

def adjustRep (f : Rep d k) (a : V d → V k) (ca : Continuous a) : Rep d k :=
  ⟨⟨fun x => move f a (1,x),(move_cont f ca).comp (continuous_const.prodMk continuous_id)⟩,
    (move_far f a _ (.inl f.based)).trans f.based⟩

lemma adjust_stable (f : Rep d k) (a : V d → V k) (ca : Continuous a) (hd : d = n+k) :
    stable hd f = stable hd (adjustRep f a ca) := by
  apply Quot.sound
  apply Step.path
  refine ⟨{ toFun := move f a, continuous_toFun := move_cont f ca,
            map_zero_left := move_zero f a, map_one_left := fun _ => rfl, prop' := ?_ }⟩
  rintro t _ rfl
  exact move_far f a _ (.inl f.based)

lemma Separate.adjust (h : Separate f g p) (a : V d → V k) (ca : Continuous a) :
    Separate (adjustRep f a ca) (adjustRep g a ca) (adjustRep p a ca) := by
  intro x
  have eq (u : Rep d k) (he : p.map ↑x = u.map ↑x) :
      (adjustRep p a ca).map ↑x = (adjustRep u a ca).map ↑x := by
    change move p a (1,↑x) = move u a (1,↑x)
    simp only [move,he]
  rcases h x with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact .inl ⟨eq _ h1,(move_far g a (1,↑x) (.inl h2)).trans h2⟩
  · exact .inr ⟨eq _ h1,(move_far f a (1,↑x) (.inl h2)).trans h2⟩

/-- Choose a single perturbation of the combined map. Applying it to both pieces preserves the pole and their disjointness. -/
lemma regular_adjustment (p : Rep d k) :
    ∃ a : V d → V k, ∃ ca : Continuous a, Regular (adjustRep p a ca) := by
  obtain ⟨a,ca,ha,ra⟩ := regular_approx
    (trunc_cont.comp (p.map.continuous.comp OnePoint.continuous_coe))
  refine ⟨a,ca.continuous,?_⟩
  intro x hx
  change move p a (1,↑x) = ↑(0 : V k) at hx
  have he : p.map ↑x ≠ ∞ := fun e =>
    OnePoint.infty_ne_coe _ (((move_far p a (1,↑x) (.inl e)).trans e).symm.trans hx)
  obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp he
  have small : ‖coord (p.map ↑x)‖ < 1 := by
    have b := ha x
    simp only [Function.comp_apply,dist_eq_norm] at b
    unfold move at hx
    dsimp only at hx
    rw [← hv] at hx b ⊢
    change (↑((v + (1 * cut v) • (a x - trunc (↑v : S k))) : V k) : S k) = _ at hx
    rw [OnePoint.coe_eq_coe,one_mul] at hx
    change ‖v‖ < 1
    rw [eq_neg_of_add_eq_zero_left hx,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ cut v from le_max_left _ _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (show cut v ≤ 1 from max_le zero_le_one (min_le_left _ _))) b
  have ax := OnePoint.coe_injective ((move_near p a x small he).symm.trans hx)
  refine ⟨a,?_,⟨univ,isOpen_univ,mem_univ _,ca.contDiffOn⟩,ra x ax⟩
  have c := (p.map.continuous.comp OnePoint.continuous_coe).continuousAt (x := x)
  have cc := (coord_cont v).comp_of_eq c hv.symm
  filter_upwards [c.eventually (isClosed_singleton.isOpen_compl.mem_nhds he),
    cc.norm.eventually (gt_mem_nhds small)] with y hy h
  exact move_near p a y h hy

variable {A B C : F n}

lemma extract_range (hf : Extracts f A) (hd : A.d = d) (x : V d) :
    f.map ↑x = ↑(0 : V k) ↔ x ∈ range (resize hd ∘ A.emb) := by
  obtain ⟨_,_,e,_⟩ := hf
  exact Set.ext_iff.mp e x

lemma component_match (h : Separate f g p) (hf : Extracts f A)
    {i : A.M → C.M} (hi : Component A C i) (hd : C.d = d) (hr : C.r = k) (x : A.M) :
    let y := resize hd (C.emb (i x))
    p.map ↑y = ↑(0 : V k) ∧ ∃ u : V d → V k,
      (∀ᶠ z : V d in 𝓝 y, p.map ↑z = ↑(u z)) ∧ SmoothNear u y ∧
      ∀ w : (C.data (i x)).normal, fderiv ℝ u y (resize hd w.val) =
        resize ((C.framedStage rfl).trans hr) ((C.data (i x)).iso w).val := by
  obtain ⟨_,e,q,_,hi⟩ := hi
  have hx := (extract_range hf (e.trans hd) _).mpr ⟨x,rfl⟩
  obtain ⟨_,_,_,hf⟩ := hf
  obtain ⟨u,hu,s,du⟩ := hf x
  obtain ⟨eq,_,ca⟩ := hi x
  dsimp only
  rw [eq,resize_cancel]
  have ge := h.germ hx
  refine ⟨ge.self_of_nhds.trans hx,u,(ge.and hu).mono (fun _ m => m.1.trans m.2),s,?_⟩
  intro w
  let t : (A.data x).plane.space :=
    ⟨resize q.symm ((C.data (i x)).iso w).val,by rw [((A.data x).plane.standard rfl).2]; trivial⟩
  let v := (A.data x).iso.symm t
  obtain ⟨w',he,hi⟩ := ca.2.1 v
  have ew : w' = w := by
    apply (C.data (i x)).iso.injective
    apply Subtype.ext
    rw [hi,show (A.data x).iso v = t from (A.data x).iso.apply_symm_apply _]
    exact resize_cancel q.symm q _
  subst w'
  rw [he,hi,resize_cancel,resize_cancel]
  exact du v

lemma union_extract (h : Separate f g p) (hf : Extracts f A) (hg : Extracts g B) :
    ∃ C : F n, Union A B C ∧ Extracts p C := by
  obtain ⟨a,b,_⟩ := id hf
  obtain ⟨c,t,_⟩ := id hg
  have dis : Apart A B := by
    refine ⟨b.trans t.symm,(A.framedStage rfl).trans
      ((b.trans t.symm).trans (B.framedStage rfl).symm),a.trans c.symm,?_⟩
    intro x y eq
    have xx := (extract_range hf a _).mpr ⟨x,rfl⟩
    have yy := (extract_range hg c _).mpr ⟨y,rfl⟩
    rw [Function.comp_apply,← eq,resize_cancel] at yy
    rcases h (resize a (A.emb x)) with m|m
    · exact OnePoint.infty_ne_coe _ (m.2.symm.trans yy)
    · exact OnePoint.infty_ne_coe _ (m.2.symm.trans xx)
  obtain ⟨C,s,_⟩ := dis.split
  refine ⟨C,s.union,?_⟩
  obtain ⟨i,j,hi,hj,bij⟩ := s
  obtain ⟨_,e,_,r,_⟩ := id hi
  let hd := e.symm.trans a
  let hr := r.symm.trans b
  have left := component_match h hf hi hd hr
  have right := component_match h.flip hg hj hd hr
  refine ⟨hd,hr,?_,?_⟩
  · ext z
    constructor
    · intro hz
      change p.map ↑z = ↑(0 : V k) at hz
      rcases h z with m|m
      · obtain ⟨x,rfl⟩ := (extract_range hf a _).mp (m.1.symm.trans hz)
        obtain ⟨_,_,_,_,h'⟩ := hi
        exact ⟨i x,by rw [Function.comp_apply,(h' x).1,resize_cancel]; rfl⟩
      obtain ⟨y,rfl⟩ := (extract_range hg c _).mp (m.1.symm.trans hz)
      obtain ⟨_,_,_,_,h'⟩ := hj
      exact ⟨j y,by rw [Function.comp_apply,(h' y).1,resize_cancel]; rfl⟩
    rintro ⟨w,rfl⟩
    obtain ⟨x,rfl⟩ := bij.2 w
    cases x with
    | inl x => exact (left x).1
    | inr y => exact (right y).1
  intro w
  obtain ⟨x,rfl⟩ := bij.2 w
  cases x with
  | inl x => exact (left x).2
  | inr y => exact (right y).2

lemma pinch_sum {a : Result42Spec.Ωfr n → Result42Spec.Ωfr n → Result42Spec.Ωfr n}
    (ha : Adds a) {x y z : Stem n} (h : Result42Spec.Pinch x y z) :
    a (zeroClass n x) (zeroClass n y) = zeroClass n z := by
  obtain ⟨d,k,hd,i,f,g,p,rfl,rfl,rfl,h⟩ := h
  have sep : Separate f g p := by
    intro v
    obtain ⟨hf,hg,hp⟩ := h v
    split at hp
    · next h => exact Or.inl ⟨hp,hg h.le⟩
    · next h => exact Or.inr ⟨hp,hf (le_of_not_gt h)⟩
  obtain ⟨u,cu,rp⟩ := regular_adjustment p
  have s := sep.adjust u cu
  have rf := s.regular rp
  have rg := s.flip.regular rp
  obtain ⟨A,hA⟩ := extract n d k hd _ rf
  obtain ⟨B,hB⟩ := extract n d k hd _ rg
  obtain ⟨C,un,hC⟩ := union_extract s hA hB
  rw [adjust_stable f u cu hd,adjust_stable g u cu hd,adjust_stable p u cu hd,
    zero_eq hd rf hA,zero_eq hd rg hB,zero_eq hd rp hC,ha _ _ _ un]

/-- Shrink the whole chart and translate it by a based isotopy of collapse maps. -/
lemma ball_rep (f : Rep d k) (w : V d) :
    ∃ u : Rep d k, f.map.HomotopicRel u.map {∞} ∧
      ∀ x : V d, u.map ↑x ≠ ∞ → ‖x-w‖ < 1 := by
  let e := fun (t : I) (v : V d) => Collapse.shrink (rad d) 1 t v + t.val • w
  let moveBy : I × V d ≃ₜ I × V d :=
    { toFun := fun z => (z.1,z.2 + z.1.val • w)
      invFun := fun z => (z.1,z.2 - z.1.val • w)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have op : IsOpenEmbedding (fun z : I × V d => (z.1,e z.1 z.2)) :=
    moveBy.isOpenEmbedding.comp (Collapse.shrinking (rad d) zero_le_one)
  let q : C(S d,S d) := ⟨CollapseSpec.collapse (e 1),
    (Collapse.familyContinuous _ op).comp (continuous_const.prodMk continuous_id)⟩
  have id0 : ⇑(ContinuousMap.id (S d)) = CollapseSpec.collapse (e 0) := by
    rw [show e 0 = id by funext v; simp [e,Collapse.shrink]]
    funext x
    cases x with
    | none => rfl
    | some v => exact (Collapse.inside Function.injective_id v).symm
  obtain ⟨H⟩ := Collapse.isotopy _ op _ q id0 rfl
  refine ⟨⟨f.map.comp q,f.based⟩,⟨?_⟩,?_⟩
  · refine { toFun := fun z => f.map (H z)
             continuous_toFun := f.map.continuous.comp H.continuous
             map_zero_left := fun x => congrArg f.map (H.apply_zero x)
             map_one_left := fun x => congrArg f.map (H.apply_one x)
             prop' := ?_ }
    intro t x h
    exact congrArg f.map (H.eq_fst t h)
  intro x hx
  have mem : x ∈ range (e 1) := by
    by_contra ne
    exact hx ((congrArg f.map (Collapse.outside ne)).trans f.based)
  obtain ⟨v,rfl⟩ := mem
  have h := squeeze_small (k := d) (r := 1) (c := 1) one_pos (by simp) v
  simpa [e,Collapse.shrink,rad,squeeze] using h

open SequentialComparison in
lemma high_rep (x : Stem n) :
    ∃ b : ℕ, ∀ k ≥ b, ∃ f : Rep (n+k) k, stable rfl f = x := by
  refine Quot.inductionOn x ?_
  intro s
  refine ⟨s.k,fun k hk => ?_⟩
  have hd : s.d + (k-s.k) = n+k := by have := s.size; omega
  have he : s.k + (k-s.k) = k := by omega
  refine ⟨castRep hd he (suspend s.rep (k-s.k)),?_⟩
  exact (castRep_stable n hd he _ (by have := s.size; omega) rfl).trans
    (stable_suspend s.rep s.size _).symm

open Classical in
lemma glue_maps (f g : Rep d k) (i : Fin d)
    (hf : ∀ x : V d, 0 ≤ x i → f.map ↑x = ∞)
    (hg : ∀ x : V d, x i ≤ 0 → g.map ↑x = ∞) :
    ∃ p : Rep d k, ∀ x : V d, p.map ↑x = if x i < 0 then f.map ↑x else g.map ↑x := by
  let h := fun z => if f.map z = ∞ then g.map z else f.map z
  have dis (z : S d) : f.map z = ∞ ∨ g.map z = ∞ := by
    cases z with
    | none => exact .inl f.based
    | some x => exact (le_total 0 (x i)).imp (hf x) (hg x)
  have c : Continuous h := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases a : f.map z = ∞
    · by_cases b : g.map z = ∞
      · rw [ContinuousAt,show h z = ∞ by simp [h,a,b]]
        apply tendsto_def.mpr
        intro U hu
        filter_upwards [f.map.continuous.continuousAt.eventually (a.symm ▸ hu : U ∈ 𝓝 (f.map z)),
          g.map.continuous.continuousAt.eventually (b.symm ▸ hu : U ∈ 𝓝 (g.map z))] with w hw hw'
        change h w ∈ U
        unfold h
        split <;> assumption
      apply g.map.continuous.continuousAt.congr
      filter_upwards [g.map.continuous.continuousAt.eventually
        (isClosed_singleton.isOpen_compl.mem_nhds b)] with w hw
      exact (ite_eq_left ((dis w).resolve_right hw)).symm
    apply f.map.continuous.continuousAt.congr
    filter_upwards [f.map.continuous.continuousAt.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds a)] with w hw
    exact (ite_eq_right (show f.map w ≠ ∞ from hw)).symm
  refine ⟨⟨⟨h,c⟩,by change h ∞ = ∞; simp [h,f.based,g.based]⟩,?_⟩
  intro x
  change h ↑x = _
  unfold h
  split_ifs with a b b
  · rw [hg x b.le,a]
  · rfl
  · rfl
  · exact (a (hf x (le_of_not_gt b))).elim

lemma pinch_exists (x y : Stem n) : ∃ z, Result42Spec.Pinch x y z := by
  obtain ⟨a,ha⟩ := high_rep x
  obtain ⟨b,hb⟩ := high_rep y
  let k := a+b+1
  let i : Fin (n+k) := ⟨0,by unfold k; omega⟩
  obtain ⟨f,rfl⟩ := ha k (by unfold k; omega)
  obtain ⟨g,rfl⟩ := hb k (by unfold k; omega)
  obtain ⟨u,hu,h⟩ := ball_rep f (fun _ => -1)
  obtain ⟨v,hv,j⟩ := ball_rep g (fun _ => 1)
  have l (w : V (n+k)) (hw : 0 ≤ w i) : u.map ↑w = ∞ := by
    by_contra ne
    have t := lt_of_le_of_lt (norm_le_pi_norm (w - fun _ => -1) i) (h w ne)
    change ‖w i - -1‖ < 1 at t
    rw [Real.norm_eq_abs,abs_lt] at t
    linarith
  have r (w : V (n+k)) (hw : w i ≤ 0) : v.map ↑w = ∞ := by
    by_contra ne
    have t := lt_of_le_of_lt (norm_le_pi_norm (w - fun _ => 1) i) (j w ne)
    change ‖w i - 1‖ < 1 at t
    rw [Real.norm_eq_abs,abs_lt] at t
    linarith
  obtain ⟨p,hp⟩ := glue_maps u v i l r
  exact ⟨stable rfl p,n+k,k,rfl,i,u,v,p,Quot.sound (.path rfl hu.symm),
    Quot.sound (.path rfl hv.symm),rfl,fun w => ⟨l w,r w,hp w⟩⟩

theorem correspondence : Result42Spec.correspondence := by
  refine ⟨pt,?_,?_,?_,@product_image,?_,smash_unique⟩
  · intro n A
    exact ⟨tubes n A,fun a => ⟨collapseRep a,fun _ => rfl,collapse_eq a⟩⟩
  · intro n d k h u r
    exact ⟨extract n d k h u r,fun A ha => zero_eq h r ha⟩
  · intro n A B C un
    obtain ⟨G,ha,_⟩ := (Result41.groupLaw .framed n Unit).2.2.2
    obtain ⟨z,hz⟩ := pinch_exists (pt n (cls A)) (pt n (cls B))
    have h := pinch_sum ha hz
    let := G
    change zeroClass n (collapseClass n (cls A)) + zeroClass n (collapseClass n (cls B)) = zeroClass n z at h
    rw [zero_collapse_id _,zero_collapse_id _,show cls A + cls B = cls C from ha _ _ _ un] at h
    have eq : pt n (cls C) = z := (congrArg (collapseClass n) h).trans (collapse_zero_id _)
    rw [eq]
    exact hz
  intro n x y z w hz hw
  obtain ⟨G,ha,_⟩ := (Result41.groupLaw .framed n Unit).2.2.2
  exact (pt n).symm.injective ((pinch_sum ha hz).symm.trans (pinch_sum ha hw))

end IndexGeometry.TOP05.Result42
