import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTrackCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestLongitudeCore
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace IndexGeometry.TOP08.TestSphere.Longitude
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology unitInterval
universe u
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def circleEquiv : UnitAddCircle ≃ₜ HandleData.Sphere 2 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    (let e := Complex.orthonormalBasisOneI.repr
     { toFun := fun x => ⟨e x.val, by rw [e.norm_map]; exact Circle.norm_coe x⟩
       invFun := fun x => ⟨e.symm x.val, by
         change e.symm x.val ∈ Metric.sphere (0 : ℂ) 1
         rw [Metric.mem_sphere, dist_zero_right, e.symm.norm_map]; exact x.property⟩
       left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
       right_inv := fun x => Subtype.ext (e.apply_symm_apply _)
       continuous_toFun := by fun_prop
       continuous_invFun := by fun_prop })

def wrap {y : Y} (p : Path y y) : C(HandleData.Sphere 2,Y) :=
  ⟨AddCircle.liftIco 1 0 p.extend ∘ circleEquiv.symm,
   (AddCircle.liftIco_zero_continuous (p.extend_zero.trans p.extend_one.symm)
     p.extend.continuous.continuousOn).comp circleEquiv.symm.continuous⟩

theorem wrapNull {y : Y} {p : Path y y} (h : p.Homotopic (Path.refl y)) :
    (wrap p).Homotopic (ContinuousMap.const _ y) := by
  obtain ⟨K⟩ := h
  let G : Path (ContinuousMap.const I y) (ContinuousMap.const I y) :=
    { toFun := fun s => ⟨fun t => K (t,s), by fun_prop⟩
      continuous_toFun := by apply ContinuousMap.continuous_of_continuous_uncurry; exact K.continuous.comp continuous_swap
      source' := by ext t; exact K.source t
      target' := by ext t; exact K.target t }
  refine ⟨{ toFun := fun z => wrap G z.2 z.1
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    let s := AddCircle.equivIco 1 0 (circleEquiv.symm x)
    let t : I := ⟨s.val,s.property.1,by simpa using s.property.2.le⟩
    change G.extend t.val 0 = p.extend t.val
    rw [Path.extend_extends', Path.extend_extends']
    exact K.toHomotopy.apply_zero t
  · intro x
    let s := AddCircle.equivIco 1 0 (circleEquiv.symm x)
    let t : I := ⟨s.val,s.property.1,by simpa using s.property.2.le⟩
    change G.extend t.val 1 = y
    rw [Path.extend_extends']
    exact K.toHomotopy.apply_one t

open Path.Homotopic.Quotient in
theorem loopsOfNull (f : C(X,Y)) (y : Y) (h : f.Homotopic (ContinuousMap.const _ y))
    (x : X) (p : Path x x) :
    (p.map f.continuous).Homotopic (Path.refl (f x)) := by
  obtain ⟨K⟩ := h
  have he := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt K p)
  have hc : p.map (ContinuousMap.const X y).continuous = Path.refl ((ContinuousMap.const X y) x) := by ext; rfl
  rw [mk_trans, mk_trans, hc, mk_refl, trans_refl] at he
  have hh := congrArg (fun a => trans a (symm (mk (K.evalAt x)))) he
  rw [trans_assoc,trans_symm,trans_refl] at hh
  exact Path.Homotopic.Quotient.exact hh

/-- The returning arc can absorb the entire correction at its final endpoint. -/
theorem correctedReturn [PathConnectedSpace X] (u : C(X,Y)) (x z : X)
    (correct : ∀ p : Path (u x) (u x), ∃ q : Path x x,
      (p.trans (q.map u.continuous)).Homotopic (Path.refl (u x)))
    (a : Path (u x) (u z)) :
    ∃ b : Path z x, (a.trans (b.map u.continuous)).Homotopic (Path.refl (u x)) := by
  let b := PathConnectedSpace.somePath z x
  obtain ⟨q,hq⟩ := correct (a.trans (b.map u.continuous))
  refine ⟨b.trans q, ?_⟩
  rw [Path.map_trans]
  exact (Path.Homotopic.trans_assoc _ _ _).symm.trans hq

variable {d r : ℕ} {C : Region.{u} d} {H : Height C}

def exterior (W : Window H 1 (r+1)) : Set C.A.X :=
  {x | ∃ y, W.lower (C.lo x) y}

theorem joinInExterior (W : Window H 1 (r+1)) [PathConnectedSpace (exterior W)]
    (x z : exterior W) (u : C(exterior W,C.W.X))
    (hu : ∀ w, W.lower (C.lo w.val) (u w))
    (avoid : ∀ w, ∀ G ∈ W.faces, u w ∉ range G)
    (correct : ∀ p : Path (u x) (u x), ∃ q : Path x x,
      (p.trans (q.map u.continuous)).Homotopic (Path.refl (u x)))
    (a : Path (u x) (u z)) :
    ∃ b : Path z x, (∀ t, W.lower (C.lo (b t).val) (u (b t))) ∧
      (∀ t, ∀ G ∈ W.faces, u (b t) ∉ range G) ∧
      (wrap (a.trans (b.map u.continuous))).Homotopic (ContinuousMap.const _ (u x)) := by
  obtain ⟨b,h⟩ := correctedReturn u x z correct a
  exact ⟨b,fun t => hu _,fun t => avoid _,wrapNull h⟩

def sheet (f : HandleData.Sphere 2 → C.W.X) : Sheet C 2 (r+1) := fun p => f p.1

/-- A straight segment in the disk direction gives the required derivative. -/
theorem straightCross {F : Sheet C (r+2) 1}
    (v : HandleData.Sphere (r+2)) (e : Coordinates 1) (he : Chart e)
    (f : HandleData.Sphere 2 → C.W.X)
    (patch : ∀ᶠ u in 𝓝 (0 : V 1), f (e.symm u) = F (v,Crossing.disk u))
    (only : ∀ x, f x ∈ range (axis F) → x = e.symm 0) :
    Cross F (sheet f) := by
  refine ⟨e,he,fun x => ⟨only x,?_⟩,id,?_,?_⟩
  · rintro rfl
    exact ⟨v,patch.self_of_nhds.symm⟩
  · filter_upwards [patch, (continuous_norm.continuousAt
      (x := (0 : V 1))).eventually (gt_mem_nhds (show ‖(0 : V 1)‖ < 1 by simp))]
      with u hu h
    exact ⟨(v,Crossing.disk u),hu.symm,by simp [Crossing.disk,show ‖u‖ ≤ 1 from le_of_lt h]⟩
  · rw [fderiv_id]
    exact fun x => ⟨x,rfl⟩

theorem stableAvoid [CompactSpace X] (f : ℝ × X → Y) (hf : Continuous f)
    (K : Set X) (hK : IsClosed K) (B : Set Y) (hB : IsClosed B)
    (h : ∀ x ∈ K, f (0,x) ∉ B) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ K, f (a,x) ∉ B := by
  let D := Prod.snd ⁻¹' K ∩ f ⁻¹' B
  have closed : IsClosed (Prod.fst '' D) :=
    isClosedMap_fst_of_compactSpace _ ((hK.preimage continuous_snd).inter (hB.preimage hf))
  have out : (0 : ℝ) ∈ (Prod.fst '' D)ᶜ := by
    rintro ⟨⟨a,x⟩,⟨hx,hb⟩,ha⟩
    change a = 0 at ha
    subst a
    exact h x hx hb
  filter_upwards [closed.isOpen_compl.mem_nhds out] with a ha x hx hb
  exact ha ⟨(a,x),⟨hx,hb⟩,rfl⟩

local instance sphereCompact (k : ℕ) : CompactSpace (HandleData.Sphere k) :=
  isCompact_iff_compactSpace.mp (by
    have h : {x : V k | ‖x‖ = 1} = Metric.sphere (0 : V k) 1 := by
      ext x
      simp
    exact (congrArg IsCompact h.symm).mp (isCompact_sphere (0 : V k) 1))

theorem stableHit {F : Sheet C (r+2) 1} (hF : Continuous (axis F))
    (f : ℝ × HandleData.Sphere 2 → C.W.X) (hf : Continuous f)
    (x : HandleData.Sphere 2)
    (hit : ∀ t, f (0,t) ∈ range (axis F) → t = x)
    (fix : ∀ᶠ t in 𝓝 x, ∀ a, f (a,t) = f (0,t)) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ t, f (a,t) ∈ range (axis F) → t = x := by
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨U,hU,o,hx⟩ := mem_nhds_iff.mp fix
  have h := stableAvoid f hf Uᶜ o.isClosed_compl _ (isCompact_range hF).isClosed
    (fun t ht hb => ht ((hit t hb).symm ▸ hx))
  filter_upwards [h] with a ha t ht
  by_cases hu : t ∈ U
  · rw [hU hu a] at ht
    exact hit t ht
  · exact (ha t hu ht).elim

theorem onlyHit {F : Sheet C (r+2) 1} (inj : Function.Injective F)
    (v : HandleData.Sphere (r+2)) (e : Coordinates 1)
    (f : HandleData.Sphere 2 → C.W.X)
    (cover : ∀ t, f t ∉ range (axis F) ∨
      ∃ u : Disk 1, t = e.symm u.val ∧ f t = F (v,u)) :
    ∀ t, f t ∈ range (axis F) → t = e.symm 0 := by
  intro t ht
  obtain h|⟨u,hu,eq⟩ := cover t
  · exact (h ht).elim
  obtain ⟨w,hw⟩ := ht
  have hh : u = Crossing.disk (0 : V 1) :=
    congrArg Prod.snd (inj (eq.symm.trans hw.symm))
  simpa [hh,Crossing.disk] using hu

abbrev CircleMap (C : Region.{u} d) := C(HandleData.Sphere 2,C.W.X)

/-- Selection from a relative perturbation family. The starting circle may
self-intersect and meet upper attaching axes. -/
theorem select (W : Window H 1 (r+1)) (F : Sheet C (r+2) 1)
    (hF : Continuous (axis F))
    (v : HandleData.Sphere (r+2)) (e : Coordinates 1) (he : Chart e)
    (f : ℝ → CircleMap C) (hf : Continuous (Function.uncurry fun a x => f a x))
    (null : ∃ y, (f 0).Homotopic (ContinuousMap.const _ y))
    (patch : ∀ᶠ u in 𝓝 (0 : V 1), f 0 (e.symm u) = F (v,Crossing.disk u))
    (fix : ∀ᶠ t in 𝓝 (e.symm 0), ∀ a, f a t = f 0 t)
    (hit : ∀ t, f 0 t ∈ range (axis F) → t = e.symm 0)
    (B : Set C.W.X) (closed : IsClosed B)
    (belts : ∀ G ∈ W.faces, G ≠ F → range (axis G) ⊆ B)
    (avoid : ∀ t, f 0 t ∉ B)
    (general : ∃ᶠ a in 𝓝 (0 : ℝ), IsEmbedding (f a) ∧
      range (f a) ⊆ level H.h W.b ∧
      (∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) (f a) z) ∧
      ∀ G ∈ W.nextFeet, Disjoint (range (axis G)) (range (f a))) :
    ∃ S : Sheet C 2 (r+1), Cross F S ∧
      (∀ G ∈ W.faces, G ≠ F → Disjoint (range (axis G)) (range (axis S))) ∧
      (∀ G ∈ W.nextFeet, Disjoint (range (axis G)) (range (axis S))) ∧
      ∃ emb : IsEmbedding (axis S), range (axis S) ⊆ level H.h W.b ∧
        (∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) (axis S) z) ∧
        ∀ x, ∀ p : Path x x, (p.map emb.continuous).Homotopic (Path.refl (axis S x)) := by
  have h₁ := stableHit hF _ hf _ hit fix
  have h₂ := stableAvoid _ hf univ isClosed_univ B closed (fun t _ => avoid t)
  obtain ⟨a,⟨emb,lev,sm,miss⟩,ha,hb⟩ := (general.and_eventually (h₁.and h₂)).exists
  refine ⟨sheet (f a),straightCross v e he _ ?_ ha,?_,miss,emb,lev,sm,?_⟩
  · filter_upwards [patch,(e.symm.continuousAt he.1).eventually fix] with u hu h
    exact (h a).trans hu
  · intro G hG ne
    apply Set.disjoint_left.mpr
    rintro _ h ⟨t,rfl⟩
    exact hb t (mem_univ _) (belts G hG ne h)
  · obtain ⟨y,hy⟩ := null
    have hom : (f 0).Homotopic (f a) := by
      refine ⟨{ toFun := fun z => f (z.1.val*a) z.2
                continuous_toFun := hf.comp (show Continuous
                  (fun z : I × HandleData.Sphere 2 => (z.1.val*a,z.2)) by fun_prop)
                map_zero_left := by simp
                map_one_left := by simp }⟩
    exact loopsOfNull (f a) y (hom.symm.trans hy)


def radial (w : HandleData.Sphere 1) (s : I) : Disk 1 :=
  ⟨(2*s.val-1) • w.val, by
    rw [norm_smul,w.property,mul_one,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [s.property.1,s.property.2]⟩

theorem radialInj (w : HandleData.Sphere 1) : Function.Injective (radial w) := by
  have nz : w.val ≠ 0 := norm_ne_zero_iff.mp (by rw [w.property]; norm_num)
  intro s t h
  have hh : (2*s.val-1) • w.val = (2*t.val-1) • w.val := congrArg Subtype.val h
  have := smul_left_injective ℝ nz hh
  exact Subtype.ext (by linarith)

def diameter {F : Sheet C (r+2) 1} (hF : Continuous F)
    (v : HandleData.Sphere (r+2)) (w : HandleData.Sphere 1) :
    Path (F (v,radial w 0)) (F (v,radial w 1)) where
  toFun s := F (v,radial w s)
  continuous_toFun := hF.comp (show Continuous (fun s : I => (v,radial w s)) by unfold radial; fun_prop)
  source' := rfl
  target' := rfl

theorem diameterHit {F : Sheet C (r+2) 1} (hF : IsEmbedding F)
    (v : HandleData.Sphere (r+2)) (w : HandleData.Sphere 1) (s : I) :
    diameter hF.continuous v w s ∈ range (axis F) ↔ s.val = 1/2 := by
  have mid : radial w (⟨1/2,by constructor <;> norm_num⟩ : I) = Crossing.disk 0 := by
    ext
    norm_num [radial,Crossing.disk]
  constructor
  · rintro ⟨z,hz⟩
    have hw : Crossing.disk 0 = radial w s := congrArg Prod.snd (hF.injective hz)
    exact congrArg Subtype.val (radialInj w (mid.trans hw)).symm
  · intro hs
    have eq : radial w s = Crossing.disk 0 := by
      convert mid using 2
      exact Subtype.ext hs
    exact ⟨v,congrArg (fun z => F (v,z)) eq.symm⟩

end IndexGeometry.TOP08.TestSphere.Longitude

namespace IndexGeometry.TOP08.TestSphere.Longitude
open IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry JetSpec Set Filter Topology
open scoped Manifold ContDiff
open private IndexGeometry.TOP08.MultiJet.static_velocity from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet

/-- Static relative general position. In particular all the upper circles
may be included as strata even if the initial map meets them away from
the fixed patch. -/
theorem relativeFamily {n m : ℕ} {P : Fin n → Space} [∀ i, CompactSpace (P i)]
    {M : Space} (f : MapsAt P M false) (D : Fixed P false)
    (s : Fin m → PositionSpec.Stratum M)
    (hf : Admissible f) (hD : Relative D)
    (dim : ∀ i, 2 * (P i).dim < M.dim)
    (codim : ∀ i j, (P i).dim + (s j).domain.dim < M.dim)
    (imm : ∀ i x, (0,x) ∈ D i → Function.Injective (spatial f 0 i x))
    (inj : Set.InjOn (fun p : Σ i, P i => f p.1 (0,p.2)) {p | (0,p.2) ∈ D p.1})
    (apart : ∀ i x, (0,x) ∈ D i → ∀ j, f i (0,x) ∉ range (s j).incl) :
    ∃ H : ℝ → MapsAt P M false, H 0 = f ∧
      (∀ i, Continuous (fun p : ℝ × P i => H p.1 i (0,p.2))) ∧
      (∀ a, Stationary D f (H a)) ∧
      ∃ᶠ a in 𝓝 (0 : ℝ), ∀ i, Embedding (P i) M (fun x => H a i (0,x)) ∧
        ∀ j, Disjoint (range (fun x => H a i (0,x))) (range (s j).incl) := by
  obtain ⟨H,h0,sm,rel,gen⟩ := MultiJet.perturbation n P M false f D hf hD 2 m s
  have zero : (0 : Time false) ∈ cube false := ⟨le_rfl, fun i => Fin.elim0 i⟩
  refine ⟨H,h0,?_,fun a => (rel a).2,?_⟩
  · intro i
    exact (sm i).continuousOn.comp_continuous
      (show Continuous (fun p : ℝ × P i => (p.1, ((0 : Time false),p.2))) by fun_prop)
      (fun _ => ⟨trivial,zero,trivial⟩)
  refine (gen.filter_mono nhdsWithin_le_nhds).mono ?_
  rintro a ⟨hg,hs⟩
  obtain ⟨adm,stat⟩ := rel a
  have eq := fun i => (stat i).1
  have der := fun i => (stat i).2
  have emb := MultiJet.embedding n P M (H a) D adm hg dim
    (by
      intro i x hx
      rw [(der i 0 zero x hx).1]
      exact imm i x hx)
    (by
      intro x hx y hy he
      exact inj hx hy (((eq x.1 hx).symm.trans he).trans (eq y.1 hy)))
  intro i
  refine ⟨emb.1 i,fun j => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have free : (0,x) ∉ D i := fun h =>
    apart i x h j ⟨y,hy.trans (eq i h)⟩
  let B : E (s j).domain →ₗ[ℝ] E M :=
    (mfderiv (s j).domain.model M.model (s j).incl y).toLinearMap
  apply MultiJet.pair_obstruction (X := P i) (Y := (s j).domain) (M := M)
    (spatial (H a) 0 i x) (-B) (codim i j)
  intro w
  obtain ⟨u,v,z,hz⟩ := hs i 0 zero x free j y hy.symm w
  rw [IndexGeometry.TOP08.MultiJet.static_velocity] at hz
  exact ⟨v,z,by rw [LinearMap.neg_apply,sub_neg_eq_add]; exact hz⟩

end IndexGeometry.TOP08.TestSphere.Longitude

namespace IndexGeometry.TOP08.TestSphere.Longitude
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology unitInterval
open SideMorse.Simultaneous.Avoidance
open private IndexGeometry.TOP08.SideMorse.Piece.extendFree from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse
universe u
variable {d k j r n : ℕ} {C : Region.{u} d} {H : Height C} {a b : ℝ}
  {g : Rel C} {A : Set (Sheet C k j)} {B : Set (Sheet C j k)}

attribute [local instance] sphereCompact
local instance compactDisk (k : ℕ) : CompactSpace (HandleData.Disk k) :=
  Surgery.Radial.ballCompact

/-- A short path leaving a sheet immediately, while staying in the level. -/
def Escape {X : Type*} [TopologicalSpace X] (L U : Set X) (x : X) :=
  ∃ p : C(I,X), p 0 = x ∧ (∀ t, p t ∈ L) ∧ ∀ t, t ≠ 0 → p t ∉ U

theorem shorten {X : Type*} [TopologicalSpace X] (p : C(I,X))
    {Q : X → Prop} (h : ∀ᶠ x in 𝓝 (p 0), Q x) :
    ∃ q : C(I,X), q 0 = p 0 ∧ (∀ t, Q (q t)) ∧
      ∀ t, t ≠ 0 → ∃ s ≠ (0 : I), q t = p s := by
  obtain ⟨ε,he,hε⟩ := Metric.eventually_nhds_iff.mp (p.continuous.continuousAt.eventually h)
  obtain ⟨δ,hd,hδ⟩ := exists_between (lt_min he zero_lt_one)
  let v : I → I := fun t => ⟨δ*t.val,mul_nonneg hd.le t.property.1,
    (mul_le_of_le_one_right hd.le t.property.2).trans (lt_min_iff.mp hδ).2.le⟩
  refine ⟨p.comp ⟨v,by unfold v; fun_prop⟩,congrArg p (Subtype.ext (mul_zero δ)),?_,?_⟩
  · intro t
    apply hε (y := v t)
    rw [Subtype.dist_eq,Real.dist_eq,show (↑(0 : I) : ℝ) = 0 from rfl,sub_zero,abs_of_nonneg (v t).property.1]
    exact (mul_le_of_le_one_right hd.le t.property.2).trans_lt (lt_min_iff.mp hδ).1
  · intro t ht
    exact ⟨v t,fun e => ht (Subtype.ext ((mul_eq_zero.mp (congrArg Subtype.val e)).resolve_left hd.ne')),rfl⟩

theorem escapePiece (P : Piece H a b k j) (v : HandleData.Sphere j)
    (w : Disk k) (hw : ‖w.val‖ = 1) :
    Escape (level H.h b) (range P.free) (P.free (v,w)) := by
  obtain ⟨D⟩ := P.extendFree
  obtain ⟨δ,hδ,hd⟩ := exists_between (sub_pos.mpr D.large)
  let z : I → Tube j k D.radius := fun t =>
    (v,⟨(1+δ*t.val) • w.val,mem_ball_zero_iff.mpr (by
      rw [norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith [mul_nonneg hδ.le t.property.1])]
      linarith [mul_le_of_le_one_right hδ.le t.property.2])⟩)
  refine ⟨⟨fun t => (D.chart (z t)).val, continuous_subtype_val.comp
    (D.product.1.continuous.comp (show Continuous z by unfold z; fun_prop))⟩,?_,
    fun t => (D.chart (z t)).property,?_⟩
  · have e : z 0 = includeWall D.large (v,w) := Prod.ext rfl (Subtype.ext (by simp [z,includeWall]))
    exact (congrArg (fun q => (D.chart q).val) e).trans (D.onWall _)
  · rintro t ht ⟨p,hp⟩
    have e : includeWall D.large p = z t :=
      D.product.1.injective (Subtype.ext ((D.onWall p).trans hp))
    have eq : p.2.val = (1+δ*t.val) • w.val := congrArg (fun q => q.2.val) e
    have bound := p.2.property
    have pos : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => ht (Subtype.ext e.symm))
    rw [eq,norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)] at bound
    linarith [mul_pos hδ pos]

theorem escapeThrough {X : Type*} (L : Layer H k j a b n g A B)
    {F G : X → C.W.X} (h : Through g F G) (x : X)
    (out : Escape (level H.h a) (range F) (F x)) :
    Escape (level H.h b) (range G) (G x) := by
  induction L generalizing F G with
  | empty =>
    rwa [← show F = G from funext fun t => (h t).2]
  | @one a b P =>
    let := C.W.smooth.topologicalManifold.hausdorff
    obtain ⟨p,hp,lev,miss⟩ := out
    have near : ∀ᶠ y in 𝓝 (p 0), y ∉ range P.foot := by
      rw [hp]
      exact (isCompact_range P.left.1.continuous).isClosed.isOpen_compl.mem_nhds (h x).1
    obtain ⟨q,hq,hout,hsub⟩ := shorten p near
    have lq (t) : q t ∈ level H.h a := by
      by_cases e : t = 0
      · rw [e,hq]; exact lev _
      obtain ⟨s,_,hs⟩ := hsub t e
      rw [hs]; exact lev _
    let z : I → ↥(level H.h a \ P.foot '' {p | ‖p.2.val‖ < 1}) × Icc a b :=
      fun t => (⟨q t,lq t,fun ⟨u,_,hu⟩ => hout t ⟨u,hu⟩⟩,⟨b,P.interval.2.1.le,le_rfl⟩)
    refine ⟨⟨P.outer ∘ z,P.exterior.1.continuous.comp (by unfold z; fun_prop)⟩,?_,
      fun t => P.height (z t),?_⟩
    · obtain ⟨u,hu,ht,he⟩ := (h x).2.2
      exact (congrArg P.outer (show z 0 = u from
        Prod.ext (Subtype.ext (hq.trans (hp.trans hu.symm))) (Subtype.ext ht.symm))).trans he
    · rintro t ht ⟨y,hy⟩
      obtain ⟨u,hu,_,he⟩ := (h y).2.2
      obtain ⟨s,hs,eq⟩ := hsub t ht
      have e : u = z t := P.exterior.1.injective (he.trans hy)
      exact miss s hs ⟨y,hu.symm.trans ((congrArg (fun b => b.1.val) e).trans eq)⟩
  | join _ _ _ l m =>
    unfold Through at h
    choose U hU using h
    exact m (F := U) (fun t => (hU t).2) (l (G := U) (fun t => (hU t).1) out)

theorem escapeFace (L : Layer H k j a b n g A B)
    {F : Sheet C j k} (hf : F ∈ B) (v : HandleData.Sphere j) (w : Disk k)
    (hw : ‖w.val‖ = 1) : Escape (level H.h b) (range F) (F (v,w)) := by
  induction L generalizing F with
  | empty => contradiction
  | one P =>
    obtain rfl : F = P.free := hf
    exact escapePiece P v w hw
  | join _ R _ l m =>
    rcases hf with hf | ⟨U,hU,h⟩
    · exact m hf
    exact escapeThrough R h _ (l hU)

-- Local layer lemmas adapted from the supplied TestSphere draft.
-- These concern the frozen inductive Layer, including its empty case.
private theorem layerLevels (L : Layer H k j a b n g A B) :
    ∀ x y, g x y → x ∈ level H.h a ∧ y ∈ level H.h b := by
  induction L with
  | empty => rintro x y ⟨h,rfl⟩; exact ⟨h,h⟩
  | one P =>
    rintro _ _ ⟨_,_,p,rfl,e,rfl⟩
    exact ⟨p.1.property.1,(P.height p).trans e⟩
  | join _ _ _ l h =>
    rintro x y ⟨z,p,q⟩
    exact ⟨(l x z p).1,(h z y q).2⟩
private theorem layerUnique (L : Layer H k j a b n g A B) :
    (∀ x y z, g x y → g x z → y = z) ∧ (∀ x y z, g x z → g y z → x = y) := by
  induction L with
  | empty =>
    exact ⟨fun _ _ _ h t => h.2.symm.trans t.2,fun _ _ _ h t => h.2.trans t.2.symm⟩
  | one P =>
    constructor
    · rintro _ _ _ ⟨_,_,p,rfl,e,rfl⟩ ⟨_,_,q,h,t,rfl⟩
      exact congrArg P.outer (Prod.ext (Subtype.ext h.symm) (Subtype.ext (e.trans t.symm)))
    rintro _ _ _ ⟨_,_,p,rfl,_,rfl⟩ ⟨_,_,q,rfl,_,h⟩
    exact congrArg (fun z => z.1.val) (P.exterior.1.injective h.symm)
  | join _ _ _ l t =>
    constructor
    · rintro _ _ _ ⟨u,h,p⟩ ⟨v,h',p'⟩
      obtain rfl := l.1 _ _ _ h h'
      exact t.1 _ _ _ p p'
    rintro _ _ _ ⟨u,h,p⟩ ⟨v,h',p'⟩
    obtain rfl := t.2 _ _ _ p p'
    exact l.2 _ _ _ h h'

private theorem freeOutside (L : Layer H k j a b n g A B) :
    ∀ F ∈ B, ∀ p, F p ∈ level H.h b ∧ ¬ ∃ x, g x (F p) := by
  induction L with
  | empty => simp
  | one P =>
    rintro F (rfl : F = P.free) p
    exact ⟨P.right.2.1 (mem_range_self p),fun ⟨_,e⟩ => e.2.1 (mem_range_self p)⟩
  | join _ R _ l t =>
    rintro F (hf|⟨G,hG,h⟩) p
    · exact ⟨(t _ hf p).1, fun ⟨_,y,_,e⟩ => (t _ hf p).2 ⟨y,e⟩⟩
    refine ⟨(layerLevels R _ _ (h p)).2,?_⟩
    rintro ⟨x,y,u,v⟩
    have e := (layerUnique R).2 _ _ _ v (h p)
    exact (l _ hG p).2 ⟨x,e ▸ u⟩

private theorem freeSeparate (L : Layer H k j a b n g A B) :
    ∀ F ∈ B, ∀ G ∈ B, ∀ p q, F p = G q → F = G := by
  induction L with
  | empty => simp
  | one P =>
    rintro F (rfl : F = P.free) G (rfl : G = P.free) _ _ _
    rfl
  | join _ R _ l t =>
    rintro F (hf|⟨U,hu,f⟩) G (hg|⟨V,hv,h⟩) p q eq
    · exact t _ hf _ hg p q eq
    · exact ((freeOutside R F hf p).2 ⟨V q,eq.symm ▸ h q⟩).elim
    · exact ((freeOutside R G hg q).2 ⟨U p,eq ▸ f p⟩).elim
    have e := (layerUnique R).2 _ _ _ (f p) (show _ from eq.symm ▸ h q)
    obtain rfl := l _ hu _ hv p q e
    exact funext fun x => (layerUnique R).1 _ _ _ (f x) (h x)
private theorem freeCover (L : Layer H k j a b n g A B) :
    ∀ y ∈ level H.h b, (∃ x, g x y) ∨ (∃ F ∈ B, y ∈ range F) := by
  induction L with
  | empty => exact fun y hy => .inl ⟨y,hy,rfl⟩
  | one P =>
    intro y hy
    rw [P.codomain hy]
    by_cases mem : y ∈ range P.free
    · exact .inr ⟨_,rfl,mem⟩
    exact .inl mem
  | @join a b c n m g h A B D E L R apart l t =>
    intro y hy
    rcases t y hy with ⟨x,e⟩|⟨F,hF,v⟩
    · rcases l x (layerLevels R x y e).1 with ⟨w,s⟩|⟨F,hF,p,rfl⟩
      · exact .inl ⟨w,x,s,e⟩
      have pass (q) : ∃ z, h (F q) z :=
        (apart _ (freeOutside L F hF q).1).resolve_left (freeOutside L F hF q).2
      choose G hG using pass
      exact .inr ⟨G,.inr ⟨F,hF,hG⟩,p,(layerUnique R).1 _ _ _ (hG p) e⟩
    exact .inr ⟨F,.inl hF,v⟩

private theorem markedAlong {i l : ℕ} (L : Layer H k j a b n g A B)
    {F G : Sheet C i l} (h : Through g F G) : Marked H a F ↔ Marked H b G := by
  induction L generalizing F G with
  | empty => rw [show F = G from funext fun x => (h x).2]
  | @one a b P =>
    choose z hz ht he using fun x => (h x).2.2
    have eq : G = P.outer ∘ z := (funext he).symm
    have left : F = Subtype.val ∘ Prod.fst ∘ z := (funext hz).symm
    have emb : IsEmbedding F ↔ IsEmbedding G := by
      rw [eq,P.exterior.1.of_comp_iff,left,IsEmbedding.subtypeVal.of_comp_iff]
      refine ⟨fun e => ?_,fun e => ?_⟩
      · have same : z = (fun w => (w,Exchange.last P)) ∘ (Prod.fst ∘ z) :=
          funext fun x => Prod.ext rfl (Subtype.ext (ht x))
        exact same.symm ▸ (IsEmbedding.of_comp (g := Prod.fst)
          (continuous_id.prodMk continuous_const) continuous_fst IsEmbedding.id).comp e
      · apply IsEmbedding.of_comp (g := fun w => (w,Exchange.last P)) e.continuous.fst
          (continuous_id.prodMk continuous_const)
        have same : (fun w => (w,Exchange.last P)) ∘ (Prod.fst ∘ z) = z :=
          funext fun x => Prod.ext rfl (Subtype.ext (ht x).symm)
        exact (congrArg IsEmbedding same).mpr e
    have lf : range F ⊆ level H.h a := by
      rintro _ ⟨x,rfl⟩; exact (layerLevels (.one P) _ _ (h x)).1
    have lg : range G ⊆ level H.h b := by
      rintro _ ⟨x,rfl⟩; exact (layerLevels (.one P) _ _ (h x)).2
    simp only [Marked,lf,lg,true_and,emb]
    refine and_congr_right fun _ => forall_congr' fun x => ?_
    unfold matchesAt
    refine forall_congr' fun m => forall_congr' fun s => forall_congr' fun f =>
      forall_congr' fun t => forall_congr' fun _ => iff_congr Iff.rfl ?_
    rw [eq,left]
    refine Iff.trans ?_ (P.exterior.2 _ m s (z ∘ f) t rfl)
    exact ⟨fun p => ⟨p,univ,isOpen_univ,mem_univ _,fun _ => b,contDiffOn_const,
      Eventually.of_forall fun y => (ht (f y)).symm⟩,And.left⟩
  | join _ _ _ l m =>
    unfold Through at h
    choose U hU using h
    exact (l (G := U) (fun x => (hU x).1)).trans (m (F := U) (fun x => (hU x).2))

theorem markedWalls (L : Layer H k j a b n g A B) :
    (∀ F ∈ A, Marked H a F) ∧ (∀ G ∈ B, Marked H b G) := by
  induction L with
  | empty => simp
  | one P => simpa using
      (show Marked H _ P.foot ∧ Marked H _ P.free from ⟨P.left,P.right⟩)
  | join L R _ l m =>
    constructor
    · rintro _ (hf|⟨U,hU,h⟩)
      · exact l.1 _ hf
      exact (markedAlong L h).mpr (m.1 _ hU)
    · rintro _ (hf|⟨U,hU,h⟩)
      · exact m.2 _ hf
      exact (markedAlong R h).mp (l.2 _ hU)

theorem finiteWalls (L : Layer H k j a b n g A B) : A.Finite ∧ B.Finite := by
  induction L with
  | empty | one => simp
  | @join a b c n m g h A B D E L R _ l m =>
    constructor
    · apply l.1.union
      have fin := m.1.biUnion (t := fun e => {f | Through g f e})
        (fun e _ => Set.Subsingleton.finite (by
          intro x hx y hy
          exact funext fun p => (layerUnique L).2 _ _ _ (hx p) (hy p)))
      exact fin.subset (by rintro f ⟨e,he,hf⟩; exact mem_iUnion₂.mpr ⟨e,he,hf⟩)
    · apply m.2.union
      have fin := l.2.biUnion (t := fun e => {f | Through h e f})
        (fun e _ => Set.Subsingleton.finite (by
          intro x hx y hy
          exact funext fun p => (layerUnique R).1 _ _ _ (hx p) (hy p)))
      exact fin.subset (by rintro f ⟨e,he,hf⟩; exact mem_iUnion₂.mpr ⟨e,he,hf⟩)

def clear (W : Window H 1 (r+1)) (y : C.W.X) :=
  y ∈ level H.h W.b ∧ ∀ G ∈ W.faces, y ∉ range (axis G)

theorem rimPath (W : Window H 1 (r+1)) {F : Sheet C (r+2) 1}
    (hf : F ∈ W.faces) (v : HandleData.Sphere (r+2)) (w : Disk 1) (hw : ‖w.val‖ = 1) :
    ∃ x : exterior W, ∀ u : C(exterior W,C.W.X), (∀ z, W.lower (C.lo z.val) (u z)) →
      ∃ p : Path (F (v,w)) (u x), ∀ t, clear W (p t) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨p,hp,lev,away⟩ := escapeFace W.low hf v w hw
  have outside : ∀ᶠ y in 𝓝 (p 0), ∀ G ∈ W.faces, G ≠ F → y ∉ range G := by
    rw [hp,eventually_all_finite (finiteWalls W.low).2]
    intro G hG
    by_cases e : G = F
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    have out : F (v,w) ∉ range G := by
      rintro ⟨q,hq⟩
      exact e (freeSeparate W.low _ hG _ hf _ _ hq)
    have c := (isCompact_range ((markedWalls W.low).2 G hG).1.continuous).isClosed
    filter_upwards [c.isOpen_compl.mem_nhds out] with y hy _
    exact hy
  obtain ⟨q,hq,others,sub⟩ := shorten p outside
  have start := hq.trans hp
  have noface (t : I) (ht : t ≠ 0) : ∀ G ∈ W.faces, q t ∉ range G := by
    intro G hG
    by_cases e : G = F
    · obtain ⟨s,hs,eq⟩ := sub t ht
      rw [e,eq]
      exact away s hs
    exact others t G hG e
  have time (t : I) : q t ∈ level H.h W.b := by
    by_cases e : t = 0
    · rw [e,hq]; exact lev _
    obtain ⟨s,_,eq⟩ := sub t e
    rw [eq]; exact lev _
  obtain ⟨y,hy⟩ := (freeCover W.low _ (time 1)).resolve_right
    (fun ⟨G,hG,hm⟩ => noface _ one_ne_zero _ hG hm)
  obtain ⟨a,rfl⟩ : y ∈ range C.lo := H.bottom ▸ (layerLevels W.low _ _ hy).1
  refine ⟨⟨a,q 1,hy⟩,fun u hu => ?_⟩
  have target := (layerUnique W.low).1 _ _ _ hy (hu ⟨a,q 1,hy⟩)
  refine ⟨⟨q,start,target⟩,fun t => ⟨time t,?_⟩⟩
  rintro G hG ⟨z,(hz : G (z,Crossing.disk 0) = q t)⟩
  by_cases ht : t = 0
  · rw [ht,start] at hz
    obtain rfl := freeSeparate W.low G hG F hf _ _ hz
    have e := ((markedWalls W.low).2 _ hG).1.injective hz
    have ew : Crossing.disk (0 : V 1) = w := congrArg Prod.snd e
    simp [← ew,Crossing.disk] at hw
  exact noface t ht G hG ⟨_,hz⟩

def Correction (W : Window H 1 (r+1)) : Prop :=
  ∀ x : exterior W, ∃ u : C(exterior W,C.W.X), (∀ z, W.lower (C.lo z.val) (u z)) ∧
      (∀ z, ∀ G ∈ W.faces, u z ∉ range G) ∧
      ∀ p : Path (u x) (u x), ∃ q : Path x x,
        (p.trans (q.map u.continuous)).Homotopic (Path.refl (u x))

/-- Exact affine coordinates on the crossing part of the corrected circle. -/
structure Preliminary (W : Window H 1 (r+1)) (F : Sheet C (r+2) 1)
    (v : HandleData.Sphere (r+2)) (w : HandleData.Sphere 1) where
  base : C.W.X
  loop : Path base base
  contract : (wrap loop).Homotopic (ContinuousMap.const _ base)
  trace : ∀ t : I, (clear W (loop t) ∧ t.val ∉ Ioo (1/4 : ℝ) (3/8)) ∨
    ∃ s : I, s.val = 8*t.val-2 ∧ loop t = F (v,radial w s)

theorem preliminary (W : Window H 1 (r+1)) [PathConnectedSpace (exterior W)]
    (correct : Correction W) {F : Sheet C (r+2) 1} (hf : F ∈ W.faces)
    (v : HandleData.Sphere (r+2)) (w : HandleData.Sphere 1) :
    Nonempty (Preliminary W F v w) := by
  obtain ⟨x,left⟩ := rimPath W hf v (radial w 0) (by simp [radial,w.property])
  obtain ⟨z,right⟩ := rimPath W hf v (radial w 1) (by norm_num [radial,w.property])
  obtain ⟨u,hu,avoid,fix⟩ := correct x
  obtain ⟨p,hp⟩ := left u hu
  obtain ⟨q,hq⟩ := right u hu
  let D := diameter ((markedWalls W.low).2 _ hf).1.continuous v w
  let a := p.symm.trans (D.trans q)
  obtain ⟨b,hb,miss,contract⟩ := joinInExterior W x z u hu avoid fix a
  refine ⟨⟨u x,a.trans (b.map u.continuous),contract,?_⟩⟩
  intro t
  rw [Path.trans_apply]
  split
  · unfold a
    rw [Path.trans_apply]
    split
    · exact .inl ⟨hp _,fun h => by dsimp at *; linarith [h.1]⟩
    · rw [Path.trans_apply]
      split
      · exact .inr ⟨_,by dsimp; ring,rfl⟩
      · exact .inl ⟨hq _,fun h => by dsimp at *; linarith [h.2]⟩
  · left
    refine ⟨⟨(layerLevels W.low _ _ (hb _)).2,?_⟩,fun h => by linarith [h.2]⟩
    rintro G hG ⟨s,hs⟩
    exact miss _ G hG ⟨(s,Crossing.disk 0),hs⟩

open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10

/-- The two values at opposite points of a small sphere must coincide
somewhere, since their difference changes sign. -/
theorem noScalarChart {n : ℕ} (hn : 1 < n) {s : Set (V n)} (hs : s ∈ 𝓝 0)
    {f : V n → V 1} (hc : ContinuousOn f s) (hi : InjOn f s) : False := by
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hs
  let S := Metric.sphere (0 : V n) (ε/2)
  have rank : 1 < Module.rank ℝ (V n) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [V] using hn)
  have conn := isConnected_sphere rank (0 : V n) (half_pos he).le
  have sub : S ⊆ s := fun x hx => hb (Metric.mem_ball.mpr
    ((Metric.mem_sphere.mp hx).trans_lt (half_lt_self he)))
  have neg (x : V n) (hx : x ∈ S) : -x ∈ S := by simpa [S] using hx
  let g := fun x => f x 0
  have cg : ContinuousOn g S := (show Continuous (fun z : V 1 => z 0) by fun_prop).comp_continuousOn
    (hc.mono sub)
  have cn : ContinuousOn (fun x => g (-x)) S :=
    cg.comp continuous_neg.continuousOn (fun x hx => neg x hx)
  obtain ⟨x,hx⟩ := conn.nonempty
  have start : ∃ y ∈ S, g y ≤ g (-y) := by
    rcases le_total (g x) (g (-x)) with h|h
    · exact ⟨x,hx,h⟩
    exact ⟨-x,neg x hx,by simpa using h⟩
  obtain ⟨y,hy,le⟩ := start
  obtain ⟨z,hz,eq⟩ := conn.isPreconnected.intermediate_value₂ hy (neg y hy) cg cn le
    (by simpa using le)
  have same : z = -z := hi (sub hz) (sub (neg z hz)) (by
    ext i
    fin_cases i
    exact eq)
  have zero : z = 0 := by
    have h : (2 : ℝ) • z = 0 := by rw [two_smul,← sub_neg_eq_add,← same,sub_self]
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have h := Metric.mem_sphere.mp hz
  rw [zero,dist_self] at h
  linarith

theorem embeddedAxis {F : Sheet C k j} (hf : IsEmbedding F) : IsEmbedding (axis F) :=
  hf.comp (IsEmbedding.of_comp (g := Prod.fst)
    (continuous_id.prodMk continuous_const) continuous_fst IsEmbedding.id)

theorem beltInterior {n : ℕ} (hn : 1 < n)
    {F : Sheet C (n+1) k} {G : Sheet C 2 j}
    (hf : IsEmbedding F) (hg : IsEmbedding G) (x : HandleData.Sphere (n+1))
    (h : ∀ᶠ z in 𝓝 x, axis F z ∈ range (axis G)) : False := by
  obtain ⟨e,he,ex⟩ := JointTopology.Surgery.centered x
  have cf := embeddedAxis hf
  have cg := embeddedAxis hg
  obtain ⟨y,hy⟩ := h.self_of_nhds
  obtain ⟨c,hc,cy⟩ := JointTopology.Surgery.centered y
  let S := e.target ∩ {t | axis F (e.symm t) ∈ range (axis G)}
  have hs : S ∈ 𝓝 (0 : V n) :=
    inter_mem (e.open_target.mem_nhds he.1)
      ((e.symm.continuousAt he.1).eventually (show ∀ᶠ z in 𝓝 (e.symm 0), axis F z ∈ range (axis G) by rwa [ex]))
  have lift (t) : ∃ z, t ∈ S → axis G z = axis F (e.symm t) := by
    by_cases m : t ∈ S
    · obtain ⟨z,hz⟩ := m.2
      exact ⟨z,fun _ => hz⟩
    exact ⟨y,fun ht => (m ht).elim⟩
  choose g hg' using lift
  have cont : ContinuousOn g S := cg.isInducing.continuousOn_iff.mpr
    ((cf.continuous.comp_continuousOn (e.continuousOn_symm.mono inter_subset_left)).congr hg')
  have zero : g 0 = y := cg.injective ((hg' 0 (mem_of_mem_nhds hs)).trans (by rw [ex,hy]))
  have sub : S ∩ g ⁻¹' c.source ∈ 𝓝 (0 : V n) :=
    inter_mem hs ((cont.continuousAt hs) (c.open_source.mem_nhds (by
      rw [zero,← cy]; exact c.map_target hc.1)))
  apply noScalarChart hn sub (f := c ∘ g)
    (c.continuousOn.comp (cont.mono inter_subset_left) (fun _ ht => ht.2))
  intro a ha b hb eq
  have same := c.injOn ha.2 hb.2 eq
  exact e.symm.injOn ha.1.1 hb.1.1 (cf.injective
    ((hg' a ha.1).symm.trans ((congrArg (axis G) same).trans (hg' b hb.1))))

theorem beltPoint (W : Window H 1 (r+1)) (dim : 6 ≤ d+1)
    {F : Sheet C (r+2) 1} (hf : F ∈ W.faces) :
    ∃ v, ∀ G ∈ W.nextFeet, axis F v ∉ range (axis G) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  have dims {a b n g A B} (L : Layer H 1 (r+2) a b n g A B) :
      B.Nonempty → 1+(r+2) = d+1 := by
    induction L with
    | empty => simp
    | one P => exact fun _ => P.dim
    | join _ _ _ l m =>
      rintro ⟨G,hG|⟨U,hU,_⟩⟩
      · exact m ⟨G,hG⟩
      exact l ⟨U,hU⟩
  have size := dims W.low ⟨F,hf⟩
  have fin := (finiteWalls W.high).1
  suffices ∀ T : Set (Sheet C 2 (r+1)), T.Finite → T ⊆ W.nextFeet →
      ∃ v, ∀ G ∈ T, axis F v ∉ range (axis G) from this _ fin Subset.rfl
  intro T hT
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    obtain ⟨v,hv⟩ := exists_norm_eq (V (r+2)) zero_le_one
    exact fun _ => ⟨⟨v,hv⟩,by simp⟩
  | @insert G T _ fin ih =>
    intro sub
    obtain ⟨x,hx⟩ := ih ((subset_insert G T).trans sub)
    have near : ∀ᶠ v in 𝓝 x, ∀ U ∈ T, axis F v ∉ range (axis U) := by
      apply (eventually_all_finite fin).mpr
      intro U hu
      have em := embeddedAxis ((markedWalls W.high).1 U (sub (.inr hu))).1
      exact (embeddedAxis ((markedWalls W.low).2 F hf).1).continuous.continuousAt.eventually
        ((isCompact_range em.continuous).isClosed.isOpen_compl.mem_nhds (hx U hu))
    by_contra miss
    apply beltInterior (n := r+1) (by omega) ((markedWalls W.low).2 _ hf).1
      ((markedWalls W.high).1 G (sub (mem_insert _ _))).1 x
    filter_upwards [near] with v hv
    by_contra bad
    exact miss ⟨v,by simpa using And.intro bad hv⟩

def angle (t : ℝ) : HandleData.Sphere 2 := circleEquiv (t : UnitAddCircle)

theorem wrapValue {Y : Type*} [TopologicalSpace Y] {y : Y} (p : Path y y)
    (t : I) (ht : t.val < 1) : wrap p (angle t.val) = p t := by
  change AddCircle.liftIco 1 0 p.extend (circleEquiv.symm (circleEquiv _)) = _
  rw [Homeomorph.symm_apply_apply,AddCircle.liftIco_zero_coe_apply
    (show t.val ∈ Ico 0 1 from ⟨t.property.1,ht⟩),Path.extend_extends']

theorem angleSurjective (z : HandleData.Sphere 2) : ∃ t : I, t.val < 1 ∧ angle t.val = z := by
  let s := AddCircle.equivIco 1 0 (circleEquiv.symm z)
  have ht : s.val < 1 := by simpa using s.property.2
  refine ⟨⟨s.val,s.property.1,ht.le⟩,ht,?_⟩
  exact (congrArg circleEquiv (show (s.val : UnitAddCircle) = circleEquiv.symm z from
    AddCircle.coe_equivIco)).trans (circleEquiv.apply_symm_apply _)

open scoped ContDiff
open Real

def line : V 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
def direction : HandleData.Sphere 1 :=
  ⟨line.symm 1, by simp [EuclideanSpace.norm_eq,line]⟩

def clock : V 1 ≃ₜ ℝ := line.toHomeomorph.trans
  ((Homeomorph.addRight 5).trans (Homeomorph.mulRight₀ (1/16 : ℝ) (by norm_num)))

theorem clock_apply (z) : clock z = (line z + 5) * (1/16) := rfl

def phase (t : ℝ) := ((2 * π * t : ℝ) : ℂ) * Complex.I

theorem angleVal (t : ℝ) : (angle t).val =
    Complex.orthonormalBasisOneI.repr (Complex.exp (phase t)) := by
  change Complex.orthonormalBasisOneI.repr
    ((AddCircle.homeomorphCircle one_ne_zero (t : UnitAddCircle)).val) = _
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]
  rfl

def unwrap (z : V 2) : V 1 :=
  line.symm ((Complex.log (Complex.orthonormalBasisOneI.repr.symm z)).im /
    (2 * π) * 16 - 5)

def cut : Set (V 2) := Complex.orthonormalBasisOneI.repr.symm ⁻¹' Complex.slitPlane

theorem unwrapSmooth : ContDiffOn ℝ ∞ unwrap cut := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have h : ContDiffOn ℝ ∞ (fun z => Complex.log (e z)) cut := by
    intro z hz
    exact (((Complex.contDiffAt_log (show e z ∈ Complex.slitPlane from hz)).restrict_scalars ℝ).comp z
      e.contDiff.contDiffAt).contDiffWithinAt
  have hi := Complex.imCLM.contDiff.comp_contDiffOn h
  exact line.symm.contDiff.comp_contDiffOn
    (((hi.div_const _).mul contDiffOn_const).sub contDiffOn_const)

theorem unwrapAngle (z : V 1) (h : clock z ∈ Ioo (0 : ℝ) (1/2)) :
    (angle (clock z)).val ∈ cut ∧ unwrap (angle (clock z)).val = z := by
  have hphase : phase (clock z) ∈ Complex.expOpenPartialHomeomorph.source := by
    change (phase (clock z)).im ∈ Ioo (-π) π
    simp only [phase,Complex.mul_I_im,Complex.ofReal_re,mem_Ioo]
    constructor <;> nlinarith [Real.pi_pos,h.1,h.2]
  rw [angleVal]
  constructor
  · unfold cut
    rw [mem_preimage,LinearIsometryEquiv.symm_apply_apply]
    exact Complex.expOpenPartialHomeomorph.map_source hphase
  unfold unwrap
  rw [LinearIsometryEquiv.symm_apply_apply,
    show Complex.log (Complex.exp (phase (clock z))) = phase (clock z) from
      Complex.expOpenPartialHomeomorph.left_inv hphase]
  apply line.injective
  rw [line.apply_symm_apply]
  simp only [phase,Complex.mul_I_im,Complex.ofReal_re,clock_apply]
  field_simp
  ring

theorem chartOfAngle : ∃ e : Coordinates 1, Chart e ∧ ∀ u, e.symm u = angle (clock u) := by
  have loc : IsLocalHomeomorph (angle ∘ clock) :=
    (circleEquiv.isLocalHomeomorph.comp (AddCircle.isLocalHomeomorph_coe 1)).comp
      clock.isLocalHomeomorph
  obtain ⟨D,d0,ed⟩ := loc 0
  let E := D.restrOpen (clock ⁻¹' Ioo (0 : ℝ) (1/2)) (isOpen_Ioo.preimage clock.continuous)
  have val (u) : E u = angle (clock u) := congrFun ed.symm u
  have on (x) (hx : x ∈ E.target) : x.val ∈ cut ∧ unwrap x.val = E.symm x := by
    have h := unwrapAngle (E.symm x) (E.map_target hx).2
    rwa [← val,E.right_inv hx] at h
  refine ⟨E.symm,⟨⟨d0,by simp [clock_apply]; norm_num⟩,?_⟩,val⟩
  intro m s f x hf hx
  have near := hf.eventually (E.open_target.eventually_mem hx)
  constructor
  · intro h
    obtain ⟨U,o,hx',g,hg,eg⟩ := Surgery.Radial.ambient_comp h
      (Complex.isOpen_slitPlane.preimage Complex.orthonormalBasisOneI.repr.symm.continuous)
      (on _ hx).1 unwrapSmooth
    refine ⟨U,o,hx',g,hg,?_⟩
    filter_upwards [eg,near] with y hy hm
    exact hy.trans (on _ hm).2
  · intro h
    let A := fun u => Complex.orthonormalBasisOneI.repr (Complex.exp (phase (clock u)))
    have sm : ContDiff ℝ ∞ A := by
      have st : ContDiff ℝ ∞ (fun u => 2 * π * clock u) := by
        simp only [clock_apply]
        fun_prop
      exact Complex.orthonormalBasisOneI.repr.contDiff.comp
        (((Complex.ofRealCLM.contDiff.comp st).mul (contDiff_const (c := Complex.I))).cexp)
    obtain ⟨U,o,hx',g,hg,eg⟩ := Surgery.Radial.ambient_comp h isOpen_univ
      (mem_univ _) sm.contDiffOn
    refine ⟨U,o,hx',g,hg,?_⟩
    filter_upwards [eg,near] with y hy hm
    refine hy.trans ?_
    change A (E.symm (f y)) = (f y).val
    unfold A
    rw [← angleVal,← val,E.right_inv hm]

theorem initialCircle (W : Window H 1 (r+1)) (dim : 6 ≤ d+1)
    [PathConnectedSpace (exterior W)] (correct : Correction W)
    {F : Sheet C (r+2) 1} (hf : F ∈ W.faces) :
    ∃ (f : CircleMap C) (v : HandleData.Sphere (r+2)) (e : Coordinates 1),
      Chart e ∧ range f ⊆ level H.h W.b ∧
      (∃ y, f.Homotopic (ContinuousMap.const _ y)) ∧
      (∀ t, ∀ G ∈ W.faces, G ≠ F → f t ∉ range (axis G)) ∧
      (∀ t, f t ∈ range (axis F) → t = e.symm 0) ∧
      (∀ᶠ u in 𝓝 (0 : V 1), f (e.symm u) = F (v,Crossing.disk u)) ∧
      (∀ᶠ z in 𝓝 (e.symm 0), ∀ G ∈ W.nextFeet, f z ∉ range (axis G)) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨v,avoid⟩ := beltPoint W dim hf
  obtain ⟨P⟩ := preliminary W correct hf v direction
  obtain ⟨e,he,eq⟩ := chartOfAngle
  let f := wrap P.loop
  have patch : ∀ᶠ u in 𝓝 (0 : V 1), f (e.symm u) = F (v,Crossing.disk u) := by
    have time : clock 0 ∈ Ioo (1/4 : ℝ) (3/8) := by norm_num [clock_apply]
    filter_upwards [clock.continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem time),
      (continuous_norm.continuousAt (x := (0 : V 1))).eventually
        (gt_mem_nhds (show ‖(0 : V 1)‖ < 1 by simp))] with u hu hn
    have low := hu.1
    have high := hu.2
    let t : I := ⟨clock u,by constructor <;> linarith⟩
    have et : f (e.symm u) = P.loop t := by
      rw [eq]
      exact wrapValue _ t (show clock u < 1 by linarith)
    obtain ⟨s,hs,es⟩ := (P.trace t).resolve_left (fun h => h.2 hu)
    rw [et,es]
    apply congrArg (fun w => F (v,w))
    apply Subtype.ext
    have h : 2*s.val-1 = line u := by
      rw [show t.val = (line u + 5) * (1/16) from rfl] at hs
      linarith
    change (2*s.val-1) • line.symm 1 = (Crossing.disk u).val
    rw [h,← map_smul, smul_eq_mul,mul_one,line.symm_apply_apply]
    simp [Crossing.disk, show ‖u‖ ≤ 1 from le_of_lt hn]
  refine ⟨f,v,e,he,?_,⟨_,P.contract⟩,?_,?_,patch,?_⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨t,ht,rfl⟩ := angleSurjective z
    rw [show f (angle t.val) = _ from wrapValue P.loop t ht]
    rcases P.trace t with h|⟨s,_,hs⟩
    · exact h.1.1
    · rw [hs]; exact (freeOutside W.low _ hf _).1
  · intro z G hG ne
    obtain ⟨t,ht,rfl⟩ := angleSurjective z
    rw [show f (angle t.val) = _ from wrapValue P.loop t ht]
    rcases P.trace t with h|⟨s,_,hs⟩
    · exact h.1.2 G hG
    rintro ⟨u,hu⟩
    exact ne (freeSeparate W.low _ hG _ hf _ _ (hu.trans hs))
  · intro z hit
    obtain ⟨t,ht,rfl⟩ := angleSurjective z
    rw [show f (angle t.val) = _ from wrapValue P.loop t ht] at hit
    obtain ⟨s,hs,es⟩ := (P.trace t).resolve_left (fun h => h.1.2 _ hf hit)
    rw [es] at hit
    have mid := (diameterHit ((markedWalls W.low).2 _ hf).1 v direction s).mp hit
    rw [eq,clock_apply,map_zero]
    exact congrArg angle (by linarith)
  · apply (eventually_all_finite (finiteWalls W.high).1).mpr
    intro G hG
    have em := embeddedAxis ((markedWalls W.high).1 G hG).1
    have av : f (e.symm 0) ∉ range (axis G) := by
      rw [patch.self_of_nhds]
      exact avoid _ hG
    exact f.continuous.continuousAt.eventually
      ((isCompact_range em.continuous).isClosed.isOpen_compl.mem_nhds av)

section Approximation
open IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry JetSpec
open scoped Manifold

/-- Smooth a continuous circle relative to a prescribed local embedding,
then perturb it off a finite family of strata. The closed set B may contain
a hypersurface. Its entire inverse image stays confined to the marked point. -/
theorem approximate {P M : Space} [CompactSpace P]
    (pb : P.model.boundary P = ∅) (mb : M.model.boundary M = ∅)
    (dim : 2 * P.dim < M.dim) {m : ℕ} (s : Fin m → PositionSpec.Stratum M)
    (codim : ∀ j, P.dim + (s j).domain.dim < M.dim)
    (f : C(P,M)) (x : P) (B : Set M) (closed : IsClosed B)
    (hit : ∀ y, f y ∈ B → y = x)
    (U : Set P) (op : IsOpen U) (mem : x ∈ U)
    (sm : ContMDiffOn P.model M.model ∞ f U)
    (inj : InjOn f U)
    (imm : ∀ z ∈ U, Function.Injective (mfderiv P.model M.model f z))
    (avoid : ∀ z ∈ U, ∀ j, f z ∉ range (s j).incl) :
    ∃ g : C(P,M), Embedding P M g ∧ g.Homotopic f ∧ g =ᶠ[𝓝 x] f ∧
      (∀ y, g y ∈ B → y = x) ∧ ∀ j, Disjoint (range g) (range (s j).incl) := by
  obtain ⟨L,hL,cL,sub⟩ := exists_mem_nhds_isClosed_subset (op.mem_nhds mem)
  obtain ⟨K,hK,cK,subK⟩ := exists_mem_nhds_isClosed_subset (mem_interior_iff_mem_nhds.mpr hL
    |> isOpen_interior.mem_nhds)
  have ku : K ⊆ U := subK.trans (interior_subset.trans sub)
  let O : Set (P × M) := Prod.fst ⁻¹' interior K ∪ Prod.snd ⁻¹' Bᶜ
  have oo : IsOpen O := (isOpen_interior.preimage continuous_fst).union
    (closed.isOpen_compl.preimage continuous_snd)
  have graph (z : P) : (z,f z) ∈ O := by
    by_cases h : f z ∈ B
    · exact .inl (show z ∈ interior K by rw [hit _ h]; exact mem_interior_iff_mem_nhds.mpr hK)
    exact .inr h
  obtain ⟨H,⟨ch,h0,fixed,control⟩,smooth⟩ := Position.smoothing P M f L O
    f.continuous cL ⟨U,op,sub,sm⟩ oo graph
  let g : C(P,M) := ⟨fun z => H (1,z),ch.comp (continuous_const.prodMk continuous_id)⟩
  have hom : f.Homotopic g := ⟨⟨⟨H,ch⟩,h0,fun _ => rfl⟩⟩
  let R : Fin 1 → Space := fun _ => P
  let T : MapsAt R M false := fun _ z => g z.2
  let D : Fixed R false := fun _ => Prod.snd ⁻¹' K
  have ad : Admissible T := by
    intro i
    refine ⟨(ContMDiff.comp (show ContMDiff P.model M.model ∞ g from smooth)
      contMDiff_snd).contMDiffOn,fun t _ => ⟨smooth,?_⟩⟩
    intro z
    rw [← ModelWithCorners.compl_boundary,mb]
    simp
  have rd : Relative D := by
    have cube0 : cube false = univ := by
      ext t
      have eq : t = 0 := funext fun i => Fin.elim0 i
      rw [eq]
      exact iff_of_true ⟨le_rfl,fun i => Fin.elim0 i⟩ trivial
    intro i
    refine ⟨cK.preimage continuous_snd,?_⟩
    change ∀ t ∈ cube false, ∀ z : P, (z ∈ P.model.boundary P ∨ t ∈ frontier (cube false)) → _
    simp [pb,cube0]
  have im : ∀ i z, (0,z) ∈ D i → Function.Injective (spatial T 0 i z) := by
    intro i z hz
    have eq : (⇑g) =ᶠ[𝓝 z] f :=
      Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (subK hz) : L ∈ 𝓝 z) (fun t ht => fixed 1 t ht)
    change Function.Injective (mfderiv P.model M.model g z)
    rw [eq.mfderiv_eq]
    exact (tangentSpaceCast M.model (f z) (g z)).injective.comp (imm z (ku hz))
  have one : InjOn (fun p : Σ i, R i => T p.1 (0,p.2)) {p | (0,p.2) ∈ D p.1} := by
    rintro ⟨i,y⟩ hy ⟨j,z⟩ hz eq
    obtain rfl := Subsingleton.elim i j
    have same : y = z := inj (ku hy) (ku hz)
      ((fixed 1 y (interior_subset (subK hy))).symm.trans
        (eq.trans (fixed 1 z (interior_subset (subK hz)))))
    subst z
    rfl
  have av : ∀ i z, (0,z) ∈ D i → ∀ j, T i (0,z) ∉ range (s j).incl := by
    intro i z hz j
    change H (1,z) ∉ _
    rw [fixed 1 z (interior_subset (subK hz))]
    exact avoid z (ku hz) j
  obtain ⟨J,zero,cont,stat,good⟩ := relativeFamily T D s ad rd (fun _ => dim)
    (fun _ => codim) im one av
  let A : ℝ × P → M := fun z => J z.1 0 (0,z.2)
  have ca : Continuous A := cont 0
  have stay := stableAvoid A ca (interior K)ᶜ isOpen_interior.isClosed_compl B closed (by
    intro z hz
    have h : H (1,z) ∉ B := (control 1 z).resolve_left hz
    unfold A
    rw [zero]
    exact h)
  obtain ⟨a,ha,away⟩ := (good.and_eventually stay).exists
  let u : C(P,M) := ⟨fun z => A (a,z),ca.comp (continuous_const.prodMk continuous_id)⟩
  have same (z) (hz : z ∈ K) : u z = f z :=
    ((stat a 0).1 (show ((0 : Time false),z) ∈ D 0 from hz)).trans
      (fixed 1 z (interior_subset (subK hz)))
  have path : g.Homotopic u := by
    refine ⟨{ toFun := fun z => A (z.1.val*a,z.2)
              continuous_toFun := ca.comp (show Continuous
                (fun z : I × P => (z.1.val*a,z.2)) by fun_prop)
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro z; simp [A,zero,T]
    · intro z; simp [u]
  refine ⟨u,(ha 0).1,path.symm.trans hom.symm,?_,?_,(ha 0).2⟩
  · filter_upwards [hK] with z hz using same z hz
  intro y hy
  have h : y ∈ interior K := by_contra fun h => away y h hy
  exact hit y ((same y (interior_subset h)) ▸ hy)

end Approximation

section Models
open IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
open scoped Manifold

/-- The atlas comparison needed for using the ordinary manifold results
on an arbitrary-universe regular level. -/
structure Models (H : Height C) (b : ℝ) where
  P : Space
  M : Space
  circle : P ≃ₜ HandleData.Sphere 2
  dimP : P.dim = 1
  dimM : M.dim = d
  pb : P.model.boundary P = ∅
  mb : M.model.boundary M = ∅
  inc : C(M,C.W.X)
  emb : IsEmbedding inc
  image : range inc = level H.h b
  axes : ∀ {j} (G : Sheet C 2 j), Marked H b G →
    ∀ g : P → M, (∀ z, inc (g z) = axis G (circle z)) → Embedding P M g
  segment : ∀ {j} (F : Sheet C j 1), Marked H b F →
    ∀ (v : HandleData.Sphere j) (e : Coordinates 1), Chart e →
    ∀ f : C(P,M), (∀ᶠ u in 𝓝 (0 : V 1),
        inc (f (circle.symm (e.symm u))) = F (v,Crossing.disk u)) →
    ∃ U : Set P, IsOpen U ∧ circle.symm (e.symm 0) ∈ U ∧
      ContMDiffOn P.model M.model ∞ f U ∧ InjOn f U ∧
      ∀ z ∈ U, Function.Injective (mfderiv P.model M.model f z)
  plots : ∀ g : C(P,M), Embedding P M g → ∀ z,
    matchesAt (ambient Subtype.val) (charts C.W.smooth)
      (inc ∘ g ∘ circle.symm) z

theorem Models.lift (D : Models H b) (f : CircleMap C)
    (lev : range f ⊆ level H.h b) :
    ∃ g : C(D.P,D.M), ∀ t, D.inc (g t) = f (D.circle t) := by
  rw [← D.image] at lev
  choose g hg using fun t => lev (mem_range_self (f := f) (D.circle t))
  refine ⟨⟨g,D.emb.isInducing.continuous_iff.mpr ?_⟩,hg⟩
  rw [show D.inc ∘ g = f ∘ D.circle from funext hg]
  exact f.continuous.comp D.circle.continuous

theorem Models.strata (D : Models H b) (A : Set (Sheet C 2 j))
    (fin : A.Finite) (marks : ∀ G ∈ A, Marked H b G) :
    ∃ m, ∃ s : Fin m → PositionSpec.Stratum D.M,
      (∀ i, (s i).domain.dim = 1) ∧
      ∀ y : D.M, (∃ G ∈ A, D.inc y ∈ range (axis G)) ↔ ∃ i, y ∈ range (s i).incl := by
  letI := fin.fintype
  let e := (Fintype.equivFin A).symm
  have each (G : A) : ∃ g : D.P → D.M, Embedding D.P D.M g ∧
      ∀ t, D.inc (g t) = axis G.val (D.circle t) := by
    have h := marks G.val G.property
    obtain ⟨g,hg⟩ := D.lift ⟨axis G.val,(embeddedAxis h.1).continuous⟩
      (by rintro _ ⟨t,rfl⟩; exact h.2.1 (mem_range_self _))
    exact ⟨g,D.axes G.val h g hg,hg⟩
  choose g eg hg using each
  refine ⟨_,fun i => ⟨D.P,D.pb,g (e i),eg (e i)⟩,fun i => D.dimP,fun y => ?_⟩
  constructor
  · rintro ⟨G,hG,t,ht⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨G,hG⟩
    refine ⟨i,D.circle.symm t,D.emb.injective ?_⟩
    change D.inc (g (e i) (D.circle.symm t)) = _
    rw [hg,hi,D.circle.apply_symm_apply]
    exact ht
  · rintro ⟨i,t,rfl⟩
    exact ⟨_,(e i).property,D.circle t,(hg (e i) t).symm⟩

theorem ofModels
    (models : ∀ {d r : ℕ} {C : Region.{u} d} {H : Height C} (W : Window H 1 (r+1)),
      6 ≤ d+1 → W.faces.Nonempty → Nonempty (Models H W.b)) :
    longitudeCoreType.{u} := by
  intro d r C H W dim _ _ F hf O conn correct
  letI : PathConnectedSpace (exterior W) := conn
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨f,v,e,he,lev,⟨base,null⟩,miss,hit,patch,near⟩ :=
    initialCircle W dim correct hf
  obtain ⟨D⟩ := models W dim ⟨F,hf⟩
  letI : CompactSpace D.P := D.circle.symm.compactSpace
  obtain ⟨m,s,sdim,strata⟩ := D.strata W.nextFeet (finiteWalls W.high).1
    (markedWalls W.high).1
  obtain ⟨p,hp⟩ := D.lift f lev
  let x := D.circle.symm (e.symm 0)
  have cx : D.circle x = e.symm 0 := D.circle.apply_symm_apply _
  have mark := (markedWalls W.low).2 _ hf
  obtain ⟨U,op,mem,sm,inj,imm⟩ := D.segment F mark v e he p (by
    filter_upwards [patch] with u hu
    rw [hp,D.circle.apply_symm_apply,hu])
  obtain ⟨V,hV,oV,vx⟩ := mem_nhds_iff.mp near
  let T := U ∩ D.circle ⁻¹' V
  have ot : IsOpen T := op.inter (oV.preimage D.circle.continuous)
  have tx : x ∈ T := ⟨mem,show D.circle x ∈ V by rwa [cx]⟩
  have av (y) (hy : y ∈ T) (i) : p y ∉ range (s i).incl := by
    intro hi
    obtain ⟨G,hG,h⟩ := (strata _).mpr ⟨i,hi⟩
    rw [hp] at h
    exact hV hy.2 G hG h
  let B := ⋃ G ∈ W.faces, range (axis G)
  have closed : IsClosed B := (finiteWalls W.low).2.isClosed_biUnion fun G hG =>
    (isCompact_range (embeddedAxis ((markedWalls W.low).2 _ hG).1).continuous).isClosed
  have only (z) (hz : p z ∈ D.inc ⁻¹' B) : z = x := by
    change D.inc (p z) ∈ B at hz
    rw [hp] at hz
    obtain ⟨G,hG,h⟩ := mem_iUnion₂.mp hz
    by_cases eq : G = F
    · subst G
      exact D.circle.injective ((hit _ h).trans cx.symm)
    exact (miss _ _ hG eq h).elim
  obtain ⟨g,eg,hom,eq,one,apart⟩ := approximate D.pb D.mb (by rw [D.dimP,D.dimM]; omega)
    s (by intro i; rw [D.dimP,D.dimM,sdim]; omega) p x _ (closed.preimage D.inc.continuous)
    only T ot tx (sm.mono inter_subset_left) (inj.mono inter_subset_left)
    (fun z hz => imm z hz.1) av
  let inv : C(HandleData.Sphere 2,D.P) := ⟨D.circle.symm,D.circle.symm.continuous⟩
  let q : CircleMap C := D.inc.comp (g.comp inv)
  have same : (⇑q) =ᶠ[𝓝 (e.symm 0)] f := by
    filter_upwards [D.circle.symm.continuous.continuousAt.eventually eq] with z hz
    change D.inc (g (D.circle.symm z)) = _
    rw [hz,hp,D.circle.apply_symm_apply]
  have confined (z) (hz : q z ∈ B) : z = e.symm 0 :=
    D.circle.symm.injective (one (D.circle.symm z) hz)
  have eq0 : q (e.symm 0) = f (e.symm 0) := same.eq_of_nhds
  have qemb : IsEmbedding q := D.emb.comp (eg.2.comp D.circle.symm.isEmbedding)
  refine ⟨sheet q,straightCross v e he q ?_ ?_,?_,?_,qemb,?_,D.plots g eg,?_⟩
  · filter_upwards [patch,(e.symm.continuousAt he.1).eventually same] with u hu h
    exact h.trans hu
  · exact fun z hz => confined z (mem_iUnion₂.mpr ⟨F,hf,hz⟩)
  · intro G hG ne
    apply Set.disjoint_left.mpr
    rintro _ h ⟨t,rfl⟩
    change q t ∈ range (axis G) at h
    rw [confined t (mem_iUnion₂.mpr ⟨G,hG,h⟩),eq0] at h
    exact miss _ _ hG ne h
  · intro G hG
    apply Set.disjoint_left.mpr
    rintro _ h ⟨t,rfl⟩
    obtain ⟨i,hi⟩ := (strata (g (D.circle.symm t))).mp ⟨G,hG,h⟩
    exact disjoint_left.mp (apart i) (mem_range_self _) hi
  · rintro _ ⟨z,rfl⟩
    rw [← D.image]
    exact ⟨g (D.circle.symm z),rfl⟩
  · have move : q.Homotopic f := by
      have pEq : D.inc.comp (p.comp inv) = f := by
        ext z
        exact (hp _).trans (congrArg f (D.circle.apply_symm_apply z))
      exact pEq ▸ (ContinuousMap.Homotopic.refl D.inc).comp
        (hom.comp (ContinuousMap.Homotopic.refl inv))
    exact loopsOfNull q base (move.trans null)

end Models
end IndexGeometry.TOP08.TestSphere.Longitude

namespace IndexGeometry.TOP08.TestSphere.Longitude.Atlas
open JointTopology HandleData Set Filter Topology TopologicalSpace
open SmoothManifolds ModelData
open scoped ContDiff Manifold
universe u

/-- The manifold API uses carriers in Type. Transport the topology by
a bijection onto a set of codes, without assuming compactness. -/
theorem smallCopy (X : Type u) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] : ∃ Y : Type, ∃ _ : TopologicalSpace Y, Nonempty (Y ≃ₜ X) := by
  obtain ⟨b,hb⟩ := exists_seq_basis X
  let code : X → Set ℕ := fun x => {i | x ∈ b i}
  have inj : Function.Injective code := by
    intro x y e
    by_contra h
    obtain ⟨U,⟨i,rfl⟩,hx,sub⟩ := hb.mem_nhds_iff.mp
      (isOpen_compl_singleton.mem_nhds (show x ∈ ({y} : Set X)ᶜ from h))
    have hy : i ∈ code y := e ▸ (show i ∈ code x from hx)
    exact sub hy rfl
  let e := Equiv.ofInjective code inj
  letI : TopologicalSpace (range code) := TopologicalSpace.induced e.symm inferInstance
  refine ⟨range code,inferInstance,⟨⟨e.symm,continuous_induced_dom,?_⟩⟩⟩
  exact continuous_induced_rng.mpr (by simpa using (continuous_id : Continuous (id : X → X)))

def full (n : ℕ) : ModelWithCorners ℝ (ModelData.Euclidean n)
    (ModelData.ModelSpace n .euclidean) where
  toFun := Subtype.val
  invFun x := ⟨x,trivial⟩
  source := univ
  target := univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' _ _ := rfl
  right_inv' _ _ := rfl
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    rw [Subtype.range_val]
    exact convex_univ
  nonempty_interior' := by
    rw [Subtype.range_val]
    change (interior (univ : Set (ModelData.Euclidean n))).Nonempty
    rw [interior_univ]
    exact univ_nonempty
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

instance (n : ℕ) : (full n).Boundaryless :=
  ⟨eq_univ_of_forall (fun x => ⟨⟨x,trivial⟩,rfl⟩)⟩

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

abbrev ChartAt (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  ModelData.ModelChart n .euclidean X

def compatiblePlots (Q : Plots X) (c : ChartAt n X) : Prop :=
  ∀ {m} {s : Set (ModelData.Euclidean m)} (f : s → X) (x : s),
    ContinuousAt f x → f x ∈ c.source →
    (Q s f x ↔ ambient (fun y => (c y).val) s f x)

theorem transition {Q : Plots X} {c d : ChartAt n X}
    (hc : compatiblePlots Q c) (hd : compatiblePlots Q d) :
    AtlasData.ContDiffOnModel ⊤ (c.symm.trans d) (c.symm.trans d).source := by
  intro z hz
  have h := (hc c.symm z (c.symm.continuousAt hz.1) (c.map_target hz.1)).mpr
    ⟨univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
      (c.open_target.eventually_mem hz.1).mono fun _ hy =>
        congrArg Subtype.val (c.right_inv hy).symm⟩
  obtain ⟨U,o,m,g,sm,eq⟩ := (hd c.symm z (c.symm.continuousAt hz.1) hz.2).mp h
  obtain ⟨V,sub,hv,v⟩ := mem_nhds_iff.mp eq
  let j : ModelData.Euclidean n → ModelData.ModelSpace n .euclidean := fun x => ⟨x,trivial⟩
  refine ⟨U ∩ j ⁻¹' V,o.inter (hv.preimage (continuous_id.subtype_mk _)),⟨m,v⟩,g,
    sm.mono inter_subset_left,fun y _ hy => ?_⟩
  exact sub (show y ∈ V from hy.2)

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {A : Set (ChartAt n X)}

def space (h : AtlasData.IsContDiffAtlas ⊤ A) : GEO12.Manifold := by
  letI : ChartedSpace (ModelData.ModelSpace n .euclidean) X :=
    { atlas := A
      chartAt x := (h.1 x).choose
      mem_chart_source x := (h.1 x).choose_spec.2
      chart_mem_atlas x := (h.1 x).choose_spec.1 }
  refine { dim := n, kind := .euclidean, carrier := X,
           presentation := ⟨⟨inferInstance,inferInstance,A,h.1⟩,
             ⟨_,maximalExtension_isMaximal h⟩⟩
           model := full n
           inclusion := fun _ => rfl
           compatible := subset_maximalExtension h
           regular := ?_ }
  apply isManifold_of_contDiffOn
  intro c d hc hd z hz
  obtain ⟨U,o,m,g,sm,eq⟩ := (h.2 c hc d hd).1 _ hz.1
  exact (sm.contDiffAt (o.mem_nhds m)).contDiffWithinAt.congr_of_eventuallyEq
    (by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds m)]
          with y hy hu using (eq _ hy.1 hu).symm)
    (eq _ hz.1 m).symm


def plotAtlas (Q : Plots X) (n : ℕ) := {c : ChartAt n X | compatiblePlots Q c}

theorem atlasSmooth {Q : Plots X} (h : AtlasData.IsAtlas (plotAtlas Q n)) :
    AtlasData.IsContDiffAtlas ⊤ (plotAtlas Q n) :=
  ⟨h,fun _ hc _ hd => ⟨transition hc hd,transition hd hc⟩⟩

def flatten (n : ℕ) : V n ≃ₜ ModelData.ModelSpace n .euclidean :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toHomeomorph.trans
    (full n).toHomeomorph.symm

open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10

theorem sphereCover : AtlasData.IsAtlas
    (plotAtlas (ambient (Subtype.val : HandleData.Sphere 2 → V 2)) 1) := by
  intro x
  obtain ⟨e,he,hx⟩ := JointTopology.Surgery.centered x
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)
  refine ⟨e.trans (flatten 1).toOpenPartialHomeomorph,?_,⟨?_,trivial⟩⟩
  · intro m s f z cf hz
    refine (he.2 f z cf hz.1).trans ?_
    change ambient e s f z ↔ ambient (L ∘ e) s f z
    constructor
    · exact fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) L.contDiff.contDiffOn
    · intro h
      have h' := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) L.symm.contDiff.contDiffOn
      rwa [show (⇑L.symm ∘ ⇑L ∘ ⇑e) = e from funext fun y => L.symm_apply_apply _] at h'
  · rw [← hx]
    exact e.map_target he.1

def circleSpace : GEO12.Manifold := space (atlasSmooth sphereCover)

theorem circleBoundary : circleSpace.model.boundary circleSpace = ∅ := by
  let _ : circleSpace.model.Boundaryless := inferInstanceAs (full 1).Boundaryless
  exact ModelWithCorners.Boundaryless.boundary_eq_empty


theorem chartComparison {Q : Plots X} (cov : AtlasData.IsAtlas (plotAtlas Q n))
    {m : ℕ} {s : Set (ModelData.Euclidean m)} (f : s → X) (x : s)
    (hf : ContinuousAt f x) :
    charts (space (atlasSmooth cov)).presentation s f x ↔ Q s f x := by
  obtain ⟨c,hc,hx⟩ := cov (f x)
  have test := DGlue.testChart (space (atlasSmooth cov)).presentation
    (subset_maximalExtension (atlasSmooth cov) hc) s f x hx
  exact test.trans ((and_iff_right hf).trans (hc f x hf hx).symm)

theorem smallAtlas {Y : Type u} [TopologicalSpace Y] (h : X ≃ₜ Y)
    (Q : Plots Y)
    (cov : ∀ y : Y, ∃ c : ChartAt n Y, compatiblePlots Q c ∧ y ∈ c.source) :
    AtlasData.IsAtlas (plotAtlas (fun s f x => Q s (h ∘ f) x) n) := by
  intro x
  obtain ⟨c,hc,mem⟩ := cov (h x)
  refine ⟨h.toOpenPartialHomeomorph.trans c,?_,trivial,mem⟩
  intro m s f z cf hz
  exact hc (h ∘ f) z (h.continuous.continuousAt.comp cf) hz.2

open MorseData SideMorse

structure Slice {d : ℕ} {C : Region.{u} d} (H : Height C) (b : ℝ) where
  M : GEO12.Manifold
  dim : M.dim = d
  boundary : M.model.boundary M = ∅
  inc : C(M,C.W.X)
  emb : IsEmbedding inc
  image : range inc = level H.h b
  compare : ∀ z, matchesAt (charts M.presentation) (charts C.W.smooth) inc z

theorem sliceOfCover {d : ℕ} {C : Region.{u} d} {H : Height C} {b : ℝ}
    (cov : ∀ y : level H.h b, ∃ c : ChartAt d (level H.h b),
      compatiblePlots (plotsOn C _) c ∧ y ∈ c.source) :
    Nonempty (Slice H b) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := C.W.smooth.topologicalManifold.secondCountable
  obtain ⟨Y,t,⟨h⟩⟩ := smallCopy (level H.h b)
  let _ : T2Space Y := h.isEmbedding.t2Space
  let _ : SecondCountableTopology Y := h.isEmbedding.isInducing.secondCountableTopology
  have A := smallAtlas h (plotsOn C _) cov
  let M := space (atlasSmooth A)
  let _ : M.model.Boundaryless := inferInstanceAs (full d).Boundaryless
  let inc : C(M,C.W.X) := ⟨Subtype.val ∘ h,continuous_subtype_val.comp h.continuous⟩
  have emb : IsEmbedding inc := IsEmbedding.subtypeVal.comp h.isEmbedding
  refine ⟨⟨M,rfl,ModelWithCorners.Boundaryless.boundary_eq_empty,inc,emb,?_,?_⟩⟩
  · exact (range_comp Subtype.val h).trans (by rw [h.surjective.range_eq,image_univ,Subtype.range_val])
  intro z m s f x _
  constructor
  · intro k
    exact (chartComparison A f x k.1).mp k
  · intro k
    have cf : ContinuousAt f x := emb.isInducing.continuousAt_iff.mpr k.1
    exact (chartComparison A f x cf).mpr k

end IndexGeometry.TOP08.TestSphere.Longitude.Atlas

namespace IndexGeometry.TOP08.TestSphere.Longitude.Atlas
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology
open scoped ContDiff Manifold
universe u
variable {d : ℕ} {C : Region.{u} d} {H : Height C} {b : ℝ}

/-- Local criterion on a manifold without boundary. The plots are
continuous at the tested point even if there are other branches elsewhere. -/
def CurveComparison (M : GEO12.Manifold) : Prop :=
  ∀ (f : C(circleSpace,M)) (U : Set circleSpace), IsOpen U → InjOn f U →
    ((ContMDiffOn circleSpace.model M.model ∞ f U ∧
      ∀ z ∈ U, Function.Injective (mfderiv circleSpace.model M.model f z)) ↔
    ∀ {m} (s : Set (SmoothManifolds.ModelData.Euclidean m)) (p : s → HandleData.Sphere 2)
      (x : s), p x ∈ U → ContinuousAt p x →
        (ambient Subtype.val s p x ↔ charts M.presentation s (f ∘ p) x))

theorem ambientCont {m : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean m)}
    {p : s → HandleData.Sphere 2} {x : s} (h : ambient Subtype.val s p x) :
    ContinuousAt p x := by
  obtain ⟨U,o,m,g,hg,e⟩ := h
  exact IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
    (((hg.continuousOn.continuousAt (o.mem_nhds m)).comp continuousAt_subtype_val).congr e)

theorem wallLine {i j m : ℕ} (v : HandleData.Sphere i)
    {s : Set (SmoothManifolds.ModelData.Euclidean m)} (p : s → Disk j) (x : s) :
    wallPlots i j s (fun y => (v,p y)) x ↔ ambient Subtype.val s p x := by
  constructor
  · rintro ⟨U,o,h,g,hg,e⟩
    exact ⟨U,o,h,fun t => (g t).2,hg.snd,e.mono fun _ h => congrArg Prod.snd h⟩
  · rintro ⟨U,o,h,g,hg,e⟩
    exact ⟨U,o,h,fun t => (v.val,g t),contDiffOn_const.prodMk hg,
      e.mono fun _ h => Prod.ext rfl h⟩

theorem modelsOfComparison (D : Slice H b) (cmp : CurveComparison D.M) :
    Nonempty (Models H b) := by
  refine ⟨⟨circleSpace,D.M,Homeomorph.refl _,rfl,D.dim,circleBoundary,D.boundary,
    D.inc,D.emb,D.image,?_,?_,?_⟩⟩
  · intro j G hG g hg
    have eq : D.inc ∘ g = axis G := funext hg
    have emb : IsEmbedding g := D.emb.of_comp_iff.mp (eq.symm ▸ embeddedAxis hG.1)
    let f : C(circleSpace,D.M) := ⟨g,emb.continuous⟩
    have reg := (cmp f univ isOpen_univ emb.injective.injOn).mpr
    have h : ContMDiffOn circleSpace.model D.M.model ∞ g univ ∧
        ∀ z ∈ univ, Function.Injective (mfderiv circleSpace.model D.M.model g z) := by
      apply reg
      intro m s p x _ _
      refine Iff.trans ?_ (D.compare _ m s (f ∘ p) x rfl).symm
      change _ ↔ charts C.W.smooth s ((D.inc ∘ g) ∘ p) x
      rw [eq]
      refine Iff.trans ?_ (hG.2.2 _ m s (fun y => (p y,Crossing.disk 0)) x rfl)
      constructor
      · rintro ⟨U,o,m,g,hg,e⟩
        exact ⟨U,o,m,fun t => (g t,(Crossing.disk (0 : V j)).val),
          hg.prodMk contDiffOn_const,e.mono fun _ h => Prod.ext h rfl⟩
      · rintro ⟨U,o,m,g,hg,e⟩
        exact ⟨U,o,m,fun t => (g t).1,hg.fst,e.mono fun _ h => congrArg Prod.fst h⟩
    exact ⟨⟨contMDiffOn_univ.mp h.1,fun z => h.2 z trivial⟩,emb⟩
  · intro j F hF v e he f patch
    have near : ∀ᶠ u in 𝓝 (0 : V 1), D.inc (f (e.symm u)) = F (v,Crossing.disk u) ∧
        ‖u‖ ≤ 1 := by
      filter_upwards [patch,continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖(0 : V 1)‖ < 1 by simp))] with u hu h
      exact ⟨hu,le_of_lt h⟩
    obtain ⟨T,sub,op,mem⟩ := mem_nhds_iff.mp near
    let U := e.source ∩ e ⁻¹' T
    have o : IsOpen U := e.isOpen_inter_preimage op
    have hx : e.symm 0 ∈ U := ⟨e.map_target he.1,by rw [mem_preimage,e.right_inv he.1]; exact mem⟩
    have val (z) (hz : z ∈ U) : D.inc (f z) = F (v,Crossing.disk (e z)) := by
      have h := (sub hz.2).1
      rwa [e.left_inv hz.1] at h
    have read (z) (hz : z ∈ U) : (Crossing.disk (e z)).val = e z :=
      by simp [Crossing.disk,(sub hz.2).2]
    have inj : InjOn f U := by
      intro z hz y hy eq
      have h := hF.1.injective ((val z hz).symm.trans ((congrArg D.inc eq).trans (val y hy)))
      exact e.injOn hz.1 hy.1 ((read _ hz).symm.trans
        ((congrArg (fun p => p.2.val) h).trans (read _ hy)))
    suffices reg : ContMDiffOn circleSpace.model D.M.model ∞ f U ∧
        ∀ z ∈ U, Function.Injective (mfderiv circleSpace.model D.M.model f z) from
      ⟨U,o,hx,reg.1,inj,reg.2⟩
    apply (cmp f U o inj).mpr
    intro m s p x hm cp
    let q := fun y => Crossing.disk (e (p y))
    have hq := cp.eventually (o.eventually_mem hm)
    have localEq : D.inc ∘ f ∘ p =ᶠ[𝓝 x] F ∘ (fun y => (v,q y)) :=
      hq.mono fun y hy => val _ hy
    have chartsEq : charts C.W.smooth s (D.inc ∘ f ∘ p) x ↔
        charts C.W.smooth s (F ∘ (fun y => (v,q y))) x := by
      exact ⟨fun h => CollarComparison.charts_congr h localEq,
        fun h => CollarComparison.charts_congr h localEq.symm⟩
    refine (he.2 p x cp hm.1).trans ?_
    refine Iff.trans ?_ (D.compare _ m s (f ∘ p) x rfl).symm
    refine Iff.trans ?_ chartsEq.symm
    refine Iff.trans ?_ (hF.2.2 _ m s (fun y => (v,q y)) x rfl)
    refine Iff.trans ?_ (wallLine v q x).symm
    constructor
    · rintro ⟨U,o,m,g,hg,eg⟩
      exact ⟨U,o,m,g,hg,eg.trans (hq.mono fun y hy => (read _ hy).symm)⟩
    · rintro ⟨U,o,m,g,hg,eg⟩
      exact ⟨U,o,m,g,hg,eg.trans (hq.mono fun y hy => read _ hy)⟩
  · intro g eg z m s p x _
    have test := (cmp g univ isOpen_univ eg.2.injective.injOn).mp
      ⟨eg.1.1.contMDiffOn,fun y _ => eg.1.2 y⟩ s p x trivial
    refine Iff.trans ?_ (D.compare _ m s (g ∘ p) x rfl)
    exact ⟨fun h => (test (ambientCont h)).mp h,fun h =>
      (test (eg.2.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩


theorem reduceToCharts
    (cover : ∀ {d r : ℕ} {C : Region.{u} d} {H : Height C} (W : Window H 1 (r+1)),
      6 ≤ d+1 → W.faces.Nonempty →
      ∀ y : level H.h W.b, ∃ c : ChartAt d (level H.h W.b),
        compatiblePlots (plotsOn C _) c ∧ y ∈ c.source)
    (compare : ∀ M : GEO12.Manifold, M.model.boundary M = ∅ → CurveComparison M) :
    longitudeCoreType.{u} := by
  apply ofModels
  intro d r C H W dim h
  obtain ⟨D⟩ := sliceOfCover (H := H) (b := W.b) (cover W dim h)
  exact modelsOfComparison D (compare D.M D.boundary)

end IndexGeometry.TOP08.TestSphere.Longitude.Atlas

namespace IndexGeometry.TOP08.TestSphere.Longitude.Atlas
open JointTopology HandleData Set Filter Topology
open SmoothManifolds.ModelData
open scoped ContDiff Manifold
open private JointTopology.DTrackCharts.localRetraction from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTrackCharts

section Coordinates
variable {i j : ℕ} {F : Euclidean i → Euclidean j} {a : Euclidean i}

def TestsAt (F : Euclidean i → Euclidean j) (a : Euclidean i) : Prop :=
  ∀ {m} (s : Set (Euclidean m)) (p : s → Euclidean i) (x : s),
    p x = a → ContinuousAt p x → (ambient id s p x ↔ ambient id s (F ∘ p) x)

theorem readSmooth (test : TestsAt F a) : ContDiffAt ℝ ∞ F a := by
  let s : Set (Euclidean i) := univ
  let z : s := ⟨a,trivial⟩
  obtain ⟨U,o,h,g,hg,eg⟩ := (test s Subtype.val z rfl continuousAt_subtype_val).mp
    ⟨univ,isOpen_univ,trivial,id,contDiff_id.contDiffOn,EventuallyEq.rfl⟩
  have ct : Tendsto (fun t => (⟨t,trivial⟩ : s)) (𝓝 a) (𝓝 z) :=
    (continuous_id.subtype_mk _).continuousAt
  exact (hg.contDiffAt (o.mem_nhds h)).congr_of_eventuallyEq (eg.symm.comp_tendsto ct)

/-- Test the inverse on the image of a compact patch. Its continuous
inverse is a permissible plot, even though its domain need not be open. -/
theorem readInjective (test : TestsAt F a) {U : Set (Euclidean i)}
    (o : IsOpen U) (m : a ∈ U) (c : ContinuousOn F U) (h : InjOn F U) :
    Function.Injective (fderiv ℝ F a) := by
  obtain ⟨K,ck,ak,sub⟩ := exists_compact_subset o m
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let k := K.restrict F
  have ek : IsEmbedding k := ((continuousOn_iff_continuous_restrict.mp (c.mono sub)).isClosedEmbedding
    (fun x y e => Subtype.ext (h (sub x.property) (sub y.property) e))).toIsEmbedding
  let z : K := ⟨a,interior_subset ak⟩
  let p : range k → Euclidean i := Subtype.val ∘ ek.toHomeomorph.symm
  have ep (t : K) : p (ek.toHomeomorph t) = t.val :=
    congrArg Subtype.val (ek.toHomeomorph.symm_apply_apply t)
  obtain ⟨V,v,hv,G,dG,eq⟩ := (test _ p (ek.toHomeomorph z) (ep z)
    (continuous_subtype_val.comp ek.toHomeomorph.symm.continuous).continuousAt).mpr
    ⟨univ,isOpen_univ,trivial,id,contDiff_id.contDiffOn,Eventually.of_forall fun y =>
      congrArg Subtype.val (ek.toHomeomorph.apply_symm_apply y).symm⟩
  have back : G ∘ F =ᶠ[𝓝 a] id := by
    have near : ∀ᶠ t in 𝓝 z, G (F t.val) = t.val := by
      filter_upwards [ek.toHomeomorph.continuous.continuousAt.eventually eq] with t ht
      exact ht.trans (ep t)
    rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp ak)]
    rw [show 𝓝[K] a = map (Subtype.val : K → Euclidean i) (𝓝 z) from
      (map_nhds_subtype_val z).symm]
    exact eventually_map.mpr near
  have dg : DifferentiableAt ℝ G (F a) :=
    (dG.contDiffAt (v.mem_nhds hv)).differentiableAt (by simp)
  have df := (readSmooth test).differentiableAt (by simp)
  have e := back.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp a dg df,fderiv_id] at e
  exact Function.Injective.of_comp (f := fderiv ℝ G (F a))
    (show Function.Injective (fderiv ℝ G (F a) ∘ fderiv ℝ F a) by
      change Function.Injective ((fderiv ℝ G (F a)).comp (fderiv ℝ F a))
      rw [e]; exact Function.injective_id)

theorem writeTests (sm : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ F t)
    (inj : Function.Injective (fderiv ℝ F a)) : TestsAt F a := by
  obtain ⟨G,back,hg⟩ := JointTopology.DTrackCharts.localRetraction sm inj
  obtain ⟨U,su,ou,au⟩ := mem_nhds_iff.mp sm
  obtain ⟨V,sv,ov,av⟩ := mem_nhds_iff.mp hg
  intro m s p x hx cp
  constructor
  · exact fun h => Surgery.Radial.ambient_comp h ou (show id (p x) ∈ U by simpa [hx] using au)
      (show ContDiffOn ℝ ∞ F U by intro t ht; apply ContDiffAt.contDiffWithinAt; exact su ht)
  intro h
  obtain ⟨W,o,hw,g,dg,eg⟩ := Surgery.Radial.ambient_comp h ov
    (show id ((F ∘ p) x) ∈ V by simpa [hx] using av)
    (show ContDiffOn ℝ ∞ G V by intro t ht; apply ContDiffAt.contDiffWithinAt; exact sv ht)
  exact ⟨W,o,hw,g,dg,eg.trans (cp.eventually (by rw [hx]; exact back : ∀ᶠ y in 𝓝 (p x), G (F y) = y))⟩

end Coordinates

section Transfer
variable {P M : GEO12.Manifold} {m : ℕ} {s : Set (Euclidean m)} {t : s}

theorem ambientEq {i : ℕ} {p q : s → Euclidean i} (e : p =ᶠ[𝓝 t] q) :
    ambient id s p t ↔ ambient id s q t := by
  constructor
  · rintro ⟨U,o,h,g,d,k⟩
    exact ⟨U,o,h,g,d,k.trans e⟩
  · rintro ⟨U,o,h,g,d,k⟩
    exact ⟨U,o,h,g,d,k.trans e.symm⟩

theorem atCenter (P : GEO12.Manifold) {p : s → P} {x : P} (e : p t = x)
    (c : ContinuousAt p t) :
    charts P.presentation s p t ↔ ambient id s (extChartAt P.model x ∘ p) t := by
  subst x
  have h := DGlue.testChart P.presentation (P.compatible (chart_mem_atlas _ (p t)))
    s p t (mem_chart_source _ (p t))
  refine h.trans ((and_iff_right c).trans ?_)
  have eq : (extChartAt P.model (p t) ∘ p) =
      fun y => (GEO12.Atlas.chart P (p t) (p y)).val := funext fun _ => P.inclusion _
  rw [eq]
  rfl

variable [P.model.Boundaryless] (f : C(P,M)) (x : P)

def readsPlots : Prop :=
  ∀ {m} (s : Set (Euclidean m)) (p : s → P) (t : s), p t = x → ContinuousAt p t →
    (charts P.presentation s p t ↔ charts M.presentation s (f ∘ p) t)

theorem transfer :
    readsPlots f x ↔ TestsAt (writtenInExtChartAt P.model M.model x f)
      (extChartAt P.model x x) := by
  let c := extChartAt P.model x
  let d := extChartAt M.model (f x)
  constructor
  · intro h n S p z e cp
    have cs : ContinuousAt c.symm (p z) := by rw [e]; exact continuousAt_extChartAt_symm x
    have ex : (c.symm ∘ p) z = x := by simp only [Function.comp_apply,e]; exact extChartAt_to_inv x
    have eq : c ∘ (c.symm ∘ p) =ᶠ[𝓝 z] p := by
      have ht : c.target ∈ 𝓝 (p z) := by rw [e]; exact extChartAt_target_mem_nhds x
      filter_upwards [cp.preimage_mem_nhds ht] with y hy using c.right_inv hy
    exact (ambientEq eq).symm.trans ((atCenter P ex (cs.comp cp)).symm.trans
      ((h S _ z ex (cs.comp cp)).trans (atCenter M (congrArg f ex)
        (f.continuous.continuousAt.comp (cs.comp cp)))))
  intro h n S p z e cp
  have cc : ContinuousAt c (p z) := by rw [e]; exact continuousAt_extChartAt x
  have eq : d ∘ f ∘ c.symm ∘ c ∘ p =ᶠ[𝓝 z] d ∘ f ∘ p := by
    have ht : c.source ∈ 𝓝 (p z) := by rw [e]; exact extChartAt_source_mem_nhds x
    filter_upwards [cp.preimage_mem_nhds ht] with y hy using congrArg (d ∘ f) (c.left_inv hy)
  exact (atCenter P e cp).trans ((h S (c ∘ p) z (congrArg c e) (cc.comp cp)).trans
    ((ambientEq eq).trans (atCenter M (congrArg f e) (f.continuous.continuousAt.comp cp)).symm))

theorem derivCompare (sm : ContMDiffAt P.model M.model ∞ f x) :
    Function.Injective (mfderiv P.model M.model f x) ↔ Function.Injective
      (fderiv ℝ (writtenInExtChartAt P.model M.model x f) (extChartAt P.model x x)) := by
  rw [mfderiv, if_pos (sm.mdifferentiableAt (by simp)), P.model.range_eq_univ,
    fderivWithin_univ]
  rfl

theorem patch {U : Set P} (o : IsOpen U) (hx : x ∈ U) (i : InjOn f U)
    (sm : ContMDiffOn P.model M.model ∞ f U) :
    let F := writtenInExtChartAt P.model M.model x f
    ∃ V, IsOpen V ∧ extChartAt P.model x x ∈ V ∧ ContDiffOn ℝ ∞ F V ∧ InjOn F V := by
  let c := extChartAt P.model x
  let d := extChartAt M.model (f x)
  let S := (U ∩ c.source) ∩ f ⁻¹' d.source
  have ns : S ∈ 𝓝 x := inter_mem (inter_mem (o.mem_nhds hx) (extChartAt_source_mem_nhds x))
    (f.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x)))
  have nh : c '' S ∈ 𝓝 (extChartAt P.model x x) := by
    rw [← map_extChartAt_nhds_of_boundaryless]
    exact image_mem_map ns
  have ds := (contMDiffOn_iff_of_subset_source' (I := P.model) (I' := M.model)
    (x := x) (y := f x) (f := f) (s := S) (fun _ h => h.1.2) (fun _ h => h.2)).mp
      (sm.mono fun _ h => h.1.1)
  refine ⟨interior (c '' S),isOpen_interior,mem_interior_iff_mem_nhds.mpr nh,
    ds.mono interior_subset, InjOn.mono interior_subset ?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ e
  change d (f (c.symm (c u))) = d (f (c.symm (c v))) at e
  rw [c.left_inv hu.1.2,c.left_inv hv.1.2] at e
  exact congrArg c (i hu.1.1 hv.1.1 (d.injOn hu.2 hv.2 e))

theorem regularPlots {U : Set P} (o : IsOpen U) (i : InjOn f U) :
    (ContMDiffOn P.model M.model ∞ f U ∧
      ∀ z ∈ U, Function.Injective (mfderiv P.model M.model f z)) ↔
        ∀ z ∈ U, readsPlots f z := by
  constructor
  · rintro ⟨sm,inj⟩ z hz
    obtain ⟨V,v,m,d,_⟩ := patch f z o hz i sm
    apply (transfer f z).mpr
    refine writeTests ?_ ((derivCompare f z (sm.contMDiffAt (o.mem_nhds hz))).mp (inj z hz))
    filter_upwards [v.mem_nhds m] with y hy using d.contDiffAt (v.mem_nhds hy)
  intro h
  have sm : ContMDiffOn P.model M.model ∞ f U := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    exact contMDiffAt_iff.mpr ⟨f.continuous.continuousAt,
      (readSmooth ((transfer f z).mp (h z hz))).contDiffWithinAt⟩
  refine ⟨sm, fun z hz => ?_⟩
  obtain ⟨V,v,m,d,j⟩ := patch f z o hz i sm
  exact (derivCompare f z (sm.contMDiffAt (o.mem_nhds hz))).mpr
    (readInjective ((transfer f z).mp (h z hz)) v m d.continuousOn j)

end Transfer

theorem compareCurve (M : GEO12.Manifold) : CurveComparison M := by
  let _ : circleSpace.model.Boundaryless := inferInstanceAs (full 1).Boundaryless
  intro f U o i
  rw [regularPlots f o i]
  constructor
  · intro h m s p x hx cp
    exact (chartComparison sphereCover p x cp).symm.trans (h _ hx s p x rfl cp)
  intro h z hz m s p x e cp
  exact (chartComparison sphereCover p x cp).trans (h s p x (e.symm ▸ hz) cp)

end IndexGeometry.TOP08.TestSphere.Longitude.Atlas

namespace IndexGeometry.TOP08.TestSphere.Longitude.Atlas
open JointTopology HandleData MorseData SideMorse Set Filter Topology
open SmoothManifolds SmoothManifolds.ModelData
open SideMorse.Simultaneous.Avoidance
open scoped ContDiff
universe u
variable {d n r : ℕ} {C : Region.{u} d} {H : Height C} {a b : ℝ}

def Covered {X : Type*} [TopologicalSpace X] (d : ℕ) (Q : Plots X) (x : X) :=
  ∃ c : ChartAt d X, compatiblePlots Q c ∧ x ∈ c.source

theorem pushChart {X : Type*} [TopologicalSpace X] {Q : Plots X}
    {S : Set C.W.X} {j : X → S} (hj : openProduct Q (plotsOn C S) j)
    {x : X} (h : Covered d Q x) : Covered d (plotsOn C S) (j x) := by
  let _ : Nonempty X := ⟨x⟩
  let e := hj.1.toOpenPartialHomeomorph j
  obtain ⟨c,hc,m⟩ := h
  refine ⟨e.symm.trans c,?_,e.map_source (show x ∈ e.source from trivial),?_⟩
  · intro n s f t cf ht
    have k := (hj.2 _ n s (e.symm ∘ f) t rfl).symm.trans
      (hc _ t ((e.symm.continuousAt ht.1).comp cf) ht.2)
    have eq : Subtype.val ∘ j ∘ e.symm ∘ f =ᶠ[𝓝 t] Subtype.val ∘ f := by
      filter_upwards [cf.preimage_mem_nhds (e.open_target.mem_nhds ht.1)] with z hz
      exact congrArg Subtype.val (e.right_inv hz)
    exact Iff.trans ⟨fun p => CollarComparison.charts_congr p eq.symm,
      fun p => CollarComparison.charts_congr p eq⟩ k
  · change e.symm (e x) ∈ c.source
    rwa [e.left_inv (show x ∈ e.source from trivial)]

theorem bottomCover (H : Height C) (y : level H.h 0) : Covered d (plotsOn C _) y := by
  let j : C.A.X → level H.h 0 := fun x => ⟨C.lo x,by rw [H.bottom]; exact mem_range_self _⟩
  let z : Ico (0:ℝ) C.left.width := ⟨0,le_rfl,C.left.pos⟩
  have eq : C.lo = C.left.j ∘ (fun x => (x,z)) := funext fun x => (C.left.base x).symm
  have hj : openProduct (charts C.A.smooth) (plotsOn C _) j := by
    constructor
    · constructor
      · apply IsEmbedding.subtypeVal.of_comp_iff.mp
        change IsEmbedding C.lo
        rw [eq]
        exact C.left.product.1.isEmbedding.comp (isEmbedding_graph continuous_const)
      · have e : range j = univ := by
          apply eq_univ_of_forall
          intro p
          obtain ⟨x,h⟩ := (show p.val ∈ range C.lo by rw [← H.bottom]; exact p.property)
          exact ⟨x,Subtype.ext h⟩
        rw [e]; exact isOpen_univ
    intro x n s f t _
    change charts C.A.smooth s f t ↔ charts C.W.smooth s (C.lo ∘ f) t
    rw [eq]
    refine Iff.trans ?_ (C.left.product.2 _ n s (fun w => (f w,z)) t rfl)
    exact ⟨fun h => ⟨h,univ,isOpen_univ,trivial,fun _ => (0:ℝ),contDiffOn_const,
      EventuallyEq.rfl⟩,And.left⟩
  obtain ⟨x,h⟩ := (show y.val ∈ range C.lo by rw [← H.bottom]; exact y.property)
  rw [← show j x = y from Subtype.ext h]
  apply pushChart hj
  obtain ⟨c,hc,m⟩ := C.A.smooth.smoothStructure.property.1.1 x
  let e := InteriorInverse.ambientChart c
  refine ⟨e.trans (full d).toHomeomorph.symm.toOpenPartialHomeomorph,?_,⟨?_,trivial⟩⟩
  · intro n s f t cf ht
    exact (DGlue.testChart C.A.smooth hc s f t ht.1.1).trans (and_iff_right cf)
  refine ⟨m,?_⟩
  change (c x).val ∈ interior (ModelData.modelSet d C.A.kind)
  by_contra hn
  have hh : x ∈ boundary C.A.smooth := ⟨_,hc,m,(mem_modelFace_iff_not_mem_interior _).mpr hn⟩
  rw [C.leftClosed] at hh
  exact hh

open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
theorem tubeCover {R : ℝ} (x : Tube (r+2) 1 R) (dim : 1 + (r+2) = d+1) :
    Covered d (tubePlots _ _ _) x := by
  obtain ⟨e,he,hx⟩ := JointTopology.Surgery.centered x.1
  let _ : Nonempty (Metric.ball (0 : V 1) R) := ⟨x.2⟩
  let b : OpenPartialHomeomorph (Metric.ball (0 : V 1) R) (V 1) :=
    IsOpenEmbedding.toOpenPartialHomeomorph _ Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  let L : (V (r+1) × V 1) ≃L[ℝ] ModelData.Euclidean d :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,V,ModelData.Euclidean]; omega)
  let l := L.toHomeomorph.trans (full d).toHomeomorph.symm
  refine ⟨(e.prod b).trans l.toOpenPartialHomeomorph,?_,⟨⟨?_,trivial⟩,trivial⟩⟩
  · intro m s p t cp ht
    let E : Tube (r+2) 1 R → V (r+1) × V 1 := fun u => (e u.1,u.2.val)
    have h := he.2 (Prod.fst ∘ p) t cp.fst ht.1.1
    change tubePlots _ _ _ s p t ↔ ambient (L ∘ E) s p t
    constructor
    · rintro ⟨h₁,h₂⟩
      have a : ambient E s p t := by
        obtain ⟨U,o,u,f,df,ef⟩ := h.mp h₁
        obtain ⟨W,w,v,g,dg,eg⟩ := h₂
        refine ⟨U ∩ W,o.inter w,⟨u,v⟩,fun y => (f y,g y),
          (df.mono inter_subset_left).prodMk (dg.mono inter_subset_right),?_⟩
        filter_upwards [ef,eg] with y hy hz using Prod.ext hy hz
      exact Surgery.Radial.ambient_comp a isOpen_univ (mem_univ _) L.contDiff.contDiffOn
    intro k
    have a := Surgery.Radial.ambient_comp k isOpen_univ (mem_univ _) L.symm.contDiff.contDiffOn
    rw [show (⇑L.symm ∘ ⇑L ∘ E) = E from funext fun _ => L.symm_apply_apply _] at a
    obtain ⟨U,o,u,g,dg,eg⟩ := a
    exact ⟨h.mpr ⟨U,o,u,Prod.fst ∘ g,dg.fst,eg.mono fun _ hy => congrArg Prod.fst hy⟩,
      U,o,u,Prod.snd ∘ g,dg.snd,eg.mono fun _ hy => congrArg Prod.snd hy⟩
  · rw [← hx]
    exact e.map_target he.1

attribute [local instance] sphereCompact compactDisk

theorem exteriorCover (P : Piece H a b 1 (r+2))
    (cov : ∀ x : level H.h a, Covered d (plotsOn C _) x)
    (y : level H.h b) (miss : y.val ∉ range P.free) :
    Covered d (plotsOn C _) y := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let X : Set (level H.h a) := Subtype.val ⁻¹' (range P.foot)ᶜ
  have o : IsOpen X := (isCompact_range P.left.1.continuous).isClosed.isOpen_compl.preimage
    continuous_subtype_val
  let z : X → ↥(level H.h a \ P.foot '' {p | ‖p.2.val‖ < 1}) × Icc a b :=
    fun t => (⟨t.val.val,t.val.property,fun ⟨u,_,hu⟩ => t.property ⟨u,hu⟩⟩,
      ⟨b,P.interval.2.1.le,le_rfl⟩)
  let j : X → level H.h b := fun t => ⟨P.outer (z t),P.height _⟩
  have graph (t : X) : P.graph t.val.val (j t).val := by
    obtain ⟨w,hw⟩ := (P.domain t.val.property).mpr t.property
    obtain ⟨q,hq,ht,eq⟩ := hw.2.2
    have e : q = z t := Prod.ext (Subtype.ext hq) (Subtype.ext ht)
    exact (show w = (j t).val from eq.symm.trans (congrArg P.outer e)) ▸ hw
  have im : range j = Subtype.val ⁻¹' (range P.free)ᶜ := by
    ext w
    constructor
    · rintro ⟨t,rfl⟩; exact (graph t).2.1
    intro hw
    obtain ⟨v,hv⟩ := (P.codomain w.property).mpr hw
    let t : X := ⟨⟨v,(layerLevels (.one P) _ _ hv).1⟩,hv.1⟩
    exact ⟨t,Subtype.ext ((layerUnique (.one P)).1 _ _ _ (graph t) hv)⟩
  let Q : Plots X := fun s f x => plotsOn C (level H.h a) s (Subtype.val ∘ f) x
  have prod : openProduct Q (plotsOn C _) j := by
    constructor
    · constructor
      · apply IsEmbedding.subtypeVal.of_comp_iff.mp
        apply P.exterior.1.comp
        have h : IsEmbedding (Prod.fst ∘ z) :=
          IsEmbedding.subtypeVal.of_comp_iff.mp (show IsEmbedding ((Subtype.val : level H.h a → C.W.X) ∘ (Subtype.val : X → level H.h a)) from
            IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
        exact IsEmbedding.of_comp (g := Prod.fst) (h.continuous.prodMk continuous_const)
          continuous_fst h
      · rw [im]
        exact (isCompact_range P.right.1.continuous).isClosed.isOpen_compl.preimage
          continuous_subtype_val
    intro t m s f u _
    refine Iff.trans ?_ (P.exterior.2 _ m s (z ∘ f) u rfl)
    exact ⟨fun p => ⟨p,univ,isOpen_univ,trivial,fun _ => b,contDiffOn_const,
      EventuallyEq.rfl⟩,And.left⟩
  obtain ⟨x,rfl⟩ := (show y ∈ range j by rw [im]; exact miss)
  apply pushChart prod
  obtain ⟨c,hc,hx⟩ := cov x.val
  let _ : Nonempty X := ⟨x⟩
  refine ⟨(o.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans c,?_,trivial,hx⟩
  intro m s f t cf ht
  exact hc _ t (continuousAt_subtype_val.comp cf) ht.2

open private IndexGeometry.TOP08.SideMorse.Piece.extendFree from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse

theorem levelCover {g : Rel C} {A : Set (Sheet C 1 (r+2))} {B : Set (Sheet C (r+2) 1)}
    (L : Layer H 1 (r+2) a b n g A B) :
    (∀ x : level H.h a, Covered d (plotsOn C _) x) →
    ∀ y : level H.h b, Covered d (plotsOn C _) y := by
  induction L with
  | empty => exact id
  | one P =>
    intro cov y
    by_cases h : y.val ∈ range P.free
    · obtain ⟨x,hx⟩ := h
      obtain ⟨D⟩ := P.extendFree
      rw [← show D.chart (includeWall D.large x) = y from Subtype.ext ((D.onWall x).trans hx)]
      exact pushChart D.product (tubeCover _ P.dim)
    exact exteriorCover P cov y h
  | join _ _ _ l m => exact fun h => m (l h)

end IndexGeometry.TOP08.TestSphere.Longitude.Atlas

namespace IndexGeometry.TOP08.TestSphere
open Longitude.Atlas
universe u

theorem longitudeCore : longitudeCoreType.{u} := by
  apply reduceToCharts
  · intro d r C H W _ _
    exact levelCover W.low (bottomCover H)
  exact fun M _ => compareCurve M

end IndexGeometry.TOP08.TestSphere
