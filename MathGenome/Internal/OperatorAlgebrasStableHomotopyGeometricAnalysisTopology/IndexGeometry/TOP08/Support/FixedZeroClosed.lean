import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FixedZeroFundamental
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedZeroClosed

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped Classical ContDiff Manifold Topology
namespace IndexGeometry.TOP08.FixedZeroClosed
open NormalSpec NormalMapSpec FixedZeroSpec
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{0}} {A : Oriented X} {n : ℕ} {D : Stage n A}

lemma hit_zero (L : Model D (V (dim D))) (x : V (dim D)) (y : Y D)
    (h : Presents L x y) : Hit D y ↔ x ∈ L.U ∧ L.s x = 0 := by
  constructor
  · intro hy
    have hx := h.1 hy
    refine ⟨hx,?_⟩
    obtain ⟨p,_,hp,rfl⟩ := h.2 hx
    let q : Y D → ℝ := Quot.lift
      (Sum.elim (fun z : Thom.Disk (B D) D.g => Thom.normSq (B D) D.g z.val)
        (fun _ => (1 : ℝ))) (by
          rintro (a|a) (b|b) hab
          · exact Eq.trans (show Thom.normSq (B D) D.g a.val = 1 from hab.1)
              (show Thom.normSq (B D) D.g b.val = 1 from hab.2).symm
          · exact hab.1
          · exact (show Thom.normSq (B D) D.g b.val = 1 from hab.2).symm
          · rfl)
    obtain ⟨z,b,hb,he⟩ := hy
    have e := congrArg q he
    change Thom.normSq (B D) D.g b.val = Thom.normSq (B D) D.g p.val at e
    rw [hp,hb] at e
    have hz := (D.g ((B D).rank z)).smul ⟨z,rfl⟩ 0 0 0
    simp only [zero_smul,zero_mul] at hz
    have hv : L.decode ⟨x,hx⟩ (L.s x) = 0 := by
      by_contra hn
      exact ((D.g _).pos ⟨_,rfl⟩ _ hn).ne' (e.symm.trans hz)
    rwa [L.kernel, L.section_mem x hx] at hv
  · rintro ⟨hx,hs⟩
    obtain ⟨p,_,hp,rfl⟩ := h.2 hx
    exact ⟨_,p,by rw [hp,hs,map_zero],rfl⟩

section Derivative
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Model D E) (x : L.U)

/-- Vertical derivative at a zero, expressed in the continuous target bundle. -/
def vertical : E →ₗ[ℝ] (B D).Fiber (L.base x) :=
  (L.decode x).comp (fderiv ℝ L.s x.val).toLinearMap

theorem vertical_onto (hx : L.s x.val = 0) : Function.Surjective (vertical L x) := by
  intro v
  obtain ⟨u,rfl⟩ := L.onto x v
  have h : L.P x.val u ∈ Set.range (fderiv ℝ L.s x.val) := by
    rw [L.transverse x.val x.property hx]
    exact ⟨u,rfl⟩
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  change L.decode x (fderiv ℝ L.s x.val a) = L.decode x u
  rw [ha,← sub_eq_zero,← map_sub,L.kernel,map_sub,L.idem _ x.property,sub_self]

theorem vertical_kernel (hx : L.s x.val = 0) :
    LinearMap.ker (vertical L x) = LinearMap.ker (fderiv ℝ L.s x.val).toLinearMap := by
  ext v
  have h : fderiv ℝ L.s x.val v ∈ Set.range (L.P x.val) := by
    rw [← L.transverse x.val x.property hx]
    exact ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := h
  change L.decode x (fderiv ℝ L.s x.val v) = 0 ↔ fderiv ℝ L.s x.val v = 0
  rw [L.kernel,← hw,L.idem _ x.property]

theorem normal_derivative (hx : L.s x.val = 0) (N : Submodule ℝ E)
    (hn : IsCompl (LinearMap.ker (fderiv ℝ L.s x.val).toLinearMap) N) :
    ∃ e : N ≃ₗ[ℝ] (B D).Fiber (L.base x), ∀ v, e v = vertical L x v.val := by
  rw [← vertical_kernel L x hx] at hn
  let T := (vertical L x).comp N.subtype
  have hi : Function.Injective T := by
    intro a b he
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact (Submodule.disjoint_def.mp hn.disjoint) (a.val - b.val)
      (LinearMap.mem_ker.mpr ((map_sub (vertical L x) a.val b.val).trans (sub_eq_zero.mpr he)))
      (N.sub_mem a.property b.property)
  have hs : Function.Surjective T := by
    intro y
    obtain ⟨u,rfl⟩ := vertical_onto L x hx y
    have hu : u ∈ LinearMap.ker (vertical L x) ⊔ N := by rw [hn.sup_eq_top]; trivial
    obtain ⟨t,ht,v,hv,rfl⟩ := Submodule.mem_sup.mp hu
    refine ⟨⟨v,hv⟩,?_⟩
    rw [map_add,LinearMap.mem_ker.mp ht,zero_add]
    rfl
  exact ⟨LinearEquiv.ofBijective T ⟨hi,hs⟩,fun _ => rfl⟩

end Derivative

theorem stage_rank (D : Stage n A) (x : X) :
    (A.bundle.part (A.bundle.rank x)).rank + D.j = D.r + D.suspension := by
  rw [A.bundle.dimension, D.rank x]
  simp [Stage.j, stageExtra, show Nonempty X from ⟨x⟩]

/-- Freeze the decoder at a zero. Nearby it is still injective on the
moving image, since the two projections differ by less than one. -/
theorem local_equations (L : Model D (V (dim D))) (x : L.U) (hx : L.s x.val = 0) :
    ∃ f : V (dim D) → V (D.r + D.suspension),
      ContDiffOn ℝ ∞ f L.U ∧ Function.Surjective (fderiv ℝ f x.val) ∧
      LinearMap.ker (fderiv ℝ f x.val).toLinearMap =
        LinearMap.ker (fderiv ℝ L.s x.val).toLinearMap ∧
      ∀ᶠ y in 𝓝 x.val, (f y = 0 ↔ y ∈ L.U ∧ L.s y = 0) := by
  let b := (blockFrame A D.j (L.base x)).reindex
    (finSumFinEquiv.trans (finCongr (stage_rank D (L.base x))))
  let e := b.equivFun
  let c := (e.toLinearMap.comp (L.decode x)).toContinuousLinearMap
  let f := c ∘ L.s
  have hd := (L.smooth.contDiffAt (L.op.mem_nhds x.property)).differentiableAt (by simp)
  have he : fderiv ℝ f x.val = c.comp (fderiv ℝ L.s x.val) :=
    (c.hasFDerivAt.comp x.val hd.hasFDerivAt).fderiv
  refine ⟨f,c.contDiff.comp_contDiffOn L.smooth,?_,?_,?_⟩
  · rw [he]
    exact e.surjective.comp (vertical_onto L x hx)
  · rw [he,← vertical_kernel L x hx]
    ext v
    change e (vertical L x v) = 0 ↔ vertical L x v = 0
    exact map_eq_zero_iff e e.injective
  · have hc := L.smoothP.continuousOn.continuousAt (L.op.mem_nhds x.property)
    have ht : ∀ᶠ y in 𝓝 x.val, ‖L.P y - L.P x.val‖ < 1 :=
      (hc.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by simp))
    filter_upwards [ht,L.op.mem_nhds x.property] with y hy hu
    change e (L.decode x (L.s y)) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective,L.kernel,and_iff_right hu]
    refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
    by_contra ne
    have hle := (L.P y - L.P x.val).le_opNorm (L.s y)
    rw [sub_apply,L.section_mem y hu,h,sub_zero] at hle
    exact (not_lt_of_ge hle) (mul_lt_of_lt_one_left (norm_pos_iff.mpr ne) hy)

theorem kernel_dimension (L : Model D (V (dim D))) (x : L.U) (hx : L.s x.val = 0) :
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ L.s x.val).toLinearMap) = n := by
  obtain ⟨f,_,hs,hk,_⟩ := local_equations L x hx
  rw [← hk]
  have h := (fderiv ℝ f x.val).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
  simp only [V, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact Nat.add_left_cancel (h.trans (Nat.add_comm n _))

open Filter Set

lemma inverse_near {d k : ℕ} {U : Set (V d)} (ho : IsOpen U) {x : V d} (hx : x ∈ U)
    (f : V d → V k) (hf : ContDiffOn ℝ ∞ f U)
    (hs : Function.Surjective (fderiv ℝ f x))
    (hn : Module.finrank ℝ (LinearMap.ker (fderiv ℝ f x).toLinearMap) = n) :
    ∃ (p : V d →L[ℝ] V n) (e : OpenPartialHomeomorph (V d) (V k × V n)),
      x ∈ e.source ∧ (∀ y, e y = (f y,p y)) ∧
      ∀ᶠ z in 𝓝 (e x), ContDiffAt ℝ ∞ e.symm z := by
  let T := (fderiv ℝ f x).toLinearMap
  obtain ⟨N,hN⟩ := T.ker.exists_isCompl
  let b := (Module.finBasisOfFinrankEq ℝ T.ker hn).equivFun
  let p := (b.toLinearMap.comp (T.ker.projectionOnto N hN)).toContinuousLinearMap
  have hp : Function.Surjective p := b.surjective.comp
    (LinearMap.range_eq_top.mp (Submodule.range_projectionOnto hN))
  have hc : IsCompl T.ker p.toLinearMap.ker := by
    change IsCompl T.ker (b.toLinearMap.comp _).ker
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr b.injective), Submodule.ker_projectionOnto]
    exact hN
  let A := (LinearMap.equivProdOfSurjectiveOfIsCompl T p.toLinearMap
    (LinearMap.range_eq_top.mpr hs) (LinearMap.range_eq_top.mpr hp) hc).toContinuousLinearEquiv
  let F := fun y => (f y,p y)
  have H : ContDiffOn ℝ ∞ F U := hf.prodMk p.contDiff.contDiffOn
  have ha := H.contDiffAt (ho.mem_nhds hx)
  have hd : HasFDerivAt F (A : V d →L[ℝ] V k × V n) x :=
    ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.prodMk p.hasFDerivAt
  let e := ha.toOpenPartialHomeomorph F hd (by simp)
  have hxe : x ∈ e.source := ha.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨p,e,hxe,fun _ => rfl,?_⟩
  have hI : (fderiv ℝ F x).IsInvertible := ⟨A,hd.fderiv.symm⟩
  have hcd := (H.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds hx)
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hxe] using (e.symm.continuousAt (e.map_source hxe)).tendsto
  filter_upwards [e.open_target.mem_nhds (e.map_source hxe),
    ht (ho.mem_nhds hx),ht.eventually (hcd.eventually hI.eventually_nhds)] with z hz hu hi
  obtain ⟨a,he⟩ := hi
  have h := H.contDiffAt (ho.mem_nhds hu)
  exact e.contDiffAt_symm hz (he.symm ▸ (h.differentiableAt (by simp)).hasFDerivAt :
    HasFDerivAt F (a : V d →L[ℝ] V k × V n) (e.symm z)) h

def GraphAt {d : ℕ} (Z : Set (V d)) (n : ℕ) (x : V d) : Prop :=
  ∃ (p : V d →L[ℝ] V n) (g : V n → V d) (O : Set (V d)) (U : Set (V n)),
    IsOpen O ∧ x ∈ O ∧ IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧
    (∀ y ∈ Z ∩ O, p y ∈ U ∧ g (p y) = y) ∧
    (∀ z ∈ U, g z ∈ Z ∩ O ∧ p (g z) = z)

def zeros (L : Model D (V (dim D))) := {y ∈ L.U | L.s y = 0}

theorem graph (L : Model D (V (dim D))) (x : V (dim D)) (hx : x ∈ zeros L) :
    GraphAt (zeros L) n x := by
  obtain ⟨f,hf,hs,hk,hl⟩ := local_equations L ⟨x,hx.1⟩ hx.2
  have hn := kernel_dimension L ⟨x,hx.1⟩ hx.2
  rw [← hk] at hn
  obtain ⟨p,e,he,eq,hi⟩ := inverse_near L.op hx.1 f hf hs hn
  have hzero : f x = 0 := hl.self_of_nhds.mpr hx
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds he) hl)
  obtain ⟨T,hT,ht,heT⟩ := mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds (e.map_source he)) hi)
  let j := fun z : V n => ((0 : V (D.r + D.suspension)),z)
  let g := e.symm ∘ j
  let O := W ∩ e ⁻¹' T
  let U := j ⁻¹' T ∩ g ⁻¹' W
  have cj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have hO : IsOpen O := by
    have h : O = W ∩ (e.source ∩ e ⁻¹' T) := by
      ext y
      exact ⟨fun h => ⟨h.1,(hW h.1).1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [h]
    exact ho.inter (e.isOpen_inter_preimage ht)
  have hU : IsOpen U := by
    have h : U = j ⁻¹' (T ∩ (e.target ∩ e.symm ⁻¹' W)) := by
      ext z
      exact ⟨fun h => ⟨h.1,(hT h.1).1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [h]
    exact (ht.inter (e.symm.isOpen_inter_preimage ho)).preimage cj.continuous
  refine ⟨p,g,O,U,hO,⟨hw,heT⟩,hU,?_,?_,?_⟩
  · intro z hz
    have hd : ContDiffAt ℝ ∞ e.symm (j z) := (hT hz.1).2
    exact (hd.comp z cj.contDiffAt).contDiffWithinAt
  · rintro y ⟨hy,hyW,hyT⟩
    have h : e y = j (p y) := by rw [eq,(show f y = 0 from (hW hyW).2.mpr hy)]
    have hg : g (p y) = y := by unfold g; rw [Function.comp_apply,← h,e.left_inv (hW hyW).1]
    exact ⟨⟨show j (p y) ∈ T from h ▸ (show e y ∈ T from hyT),show g (p y) ∈ W by rwa [hg]⟩,hg⟩
  · rintro z ⟨hz,hwz⟩
    have h : e (g z) = j z := e.right_inv (hT hz).1
    have heq := (eq (g z)).symm.trans h
    exact ⟨⟨(hW hwz).2.mp (congrArg Prod.fst heq),hwz,
      show e (g z) ∈ T by rw [h]; exact hz⟩,congrArg Prod.snd heq⟩

structure Locus (L : Model D (V (dim D))) where
  M : Manifold
  size : M.dim = n
  closed : Closed M
  u : M → V (dim D)
  emb : Embedded M u
  image : range u = zeros L
  tangent : ∀ x, LinearMap.range (derivative M u x) =
    LinearMap.ker (fderiv ℝ L.s (u x)).toLinearMap

namespace Locus
variable {L : Model D (V (dim D))} (R : Locus L)

lemma mem (x : R.M) : R.u x ∈ zeros L := R.image ▸ mem_range_self x

def loc : C(R.M,L.U) :=
  ⟨fun x => ⟨R.u x,(R.mem x).1⟩,R.emb.2.1.continuous.subtype_mk _⟩

def label : C(R.M,X) := L.base.comp R.loc

lemma iso_exists (x : R.M) :
    ∃ e : normal R.M R.u x ≃ₗ[ℝ] (B D).Fiber (R.label x),
      ∀ v, e v = vertical L (R.loc x) v.val := by
  let := R.closed.1
  apply normal_derivative L (R.loc x) (R.mem x).2
  change IsCompl (LinearMap.ker (fderiv ℝ L.s (R.u x)).toLinearMap) _
  rw [← R.tangent x]
  exact ((NormalBundles.ambient R.M).2 _ R.u R.emb).1.2.2 x

def iso (x : R.M) := (R.iso_exists x).choose

lemma forward : Continuous (fun p : {z : R.M × V (dim D) // z.2 ∈ normal R.M R.u z.1} =>
    (B D).point (R.label p.val.1) (R.iso p.val.1 ⟨p.val.2,p.property⟩)) := by
  have hd := (L.smooth.continuousOn_fderiv_of_isOpen L.op (by simp)).comp_continuous
    R.emb.2.1.continuous (fun x => (R.mem x).1)
  refine (L.continuous.comp ((R.loc.continuous.comp continuous_subtype_val.fst).prodMk
    ((hd.comp continuous_subtype_val.fst).clm_apply continuous_subtype_val.snd))).congr ?_
  intro p
  exact congrArg ((B D).point (R.label p.val.1))
    ((R.iso_exists p.val.1).choose_spec ⟨p.val.2,p.property⟩).symm

lemma ambient_size (x : R.M) :
    dim D = R.M.dim + ((A.bundle.part (A.bundle.rank (R.label x))).rank + D.j) := by
  rw [stage_rank D,R.size]

def InverseContinuous : Prop :=
  Continuous (fun p : ((B D).pullback R.label).Total =>
    let W := (B D).pullback R.label
    ((R.iso (W.proj p)).symm (W.vector p)).val)

def Orients (o : GEO12.Orientation R.M) : Prop :=
  ∀ x (b : Frame R.M x), o.sign x b * chartSign A (R.label x) =
    polarity (ordered (R.ambient_size x) (derivative R.M R.u x) b
      (((blockFrame A D.j (R.label x)).map (R.iso x).symm).reindex finSumFinEquiv)).det

theorem assemble (g : Map D) (hp : ∀ x : V (dim D), Presents L x (g.val x))
    (hi : R.InverseContinuous) (o : GEO12.Orientation R.M) (ho : R.Orients o) :
    ∃ Q : FixedClosed n A, ∃ F : Regular g Q, F.L = L := by
  obtain ⟨z,hz⟩ := FixedZeroFundamental.fundamental_exists R.M R.closed o R.size R.u R.emb
  let b : Identification R.M o A R.label :=
    ⟨dim D,R.u,R.emb,D.j,R.ambient_size,R.iso,R.forward,hi,ho⟩
  have hj (x : X) : A.bundle.rank x + D.j = D.r + D.suspension := by
    simpa only [A.bundle.dimension] using stage_rank D x
  have hem : IsEmpty X → dim D = n + D.j ∧ Even D.j := by
    intro h
    have he : D.j = D.r + D.suspension := ite_eq_right (not_nonempty_iff.mpr h)
    rw [he]
    exact ⟨rfl,D.even⟩
  let Q : FixedClosed n A := ⟨⟨R.M,R.size,R.closed.1,o,R.label,b,
    fun x => by change dim D = n + (A.bundle.rank x + D.j); rw [hj],
    fun x => by change Even (A.bundle.rank x + D.j); rw [hj]; exact D.even,
    hem,z,hz⟩,R.closed.2⟩
  refine ⟨Q,⟨rfl,rfl,L,hp,?_,?_⟩,rfl⟩
  · intro u
    rw [hit_zero L u _ (hp u)]
    change u ∈ zeros L ↔ u ∈ range R.u
    rw [R.image]
  · intro x
    exact ⟨(R.mem x).1,(R.mem x).2,rfl,fun v =>
      heq_of_eq ((R.iso_exists x).choose_spec v).symm⟩

end Locus

section Atlas
open SmoothManifolds
variable {d : ℕ} {Z : Set (V d)}

abbrev H (n : ℕ) := ModelData.ModelSpace n .euclidean

def model (n : ℕ) : ModelWithCorners ℝ (V n) (H n) :=
  ModelWithCorners.ofTargetUniv ℝ (Equiv.Set.univ (V n)).toPartialEquiv rfl rfl
    continuous_subtype_val (continuous_id.subtype_mk _)

lemma full (n : ℕ) : range (model n) = univ :=
  (model n).range_eq_target

structure Param (Z : Set (V d)) (n : ℕ) where
  c : OpenPartialHomeomorph Z (H n)
  p : V d →L[ℝ] V n
  coord : ∀ y, (c y).val = p y.val
  smooth : ∀ z ∈ c.target, ContDiffAt ℝ ∞
    (fun v => (c.symm ((model n).symm v)).val) z.val

lemma param_exists (x : Z) (h : GraphAt Z n x.val) :
    ∃ a : Param Z n, x ∈ a.c.source := by
  obtain ⟨p,g,O,U,ho,hx,hu,hg,hl,hr⟩ := h
  let i : H n → Z := fun z => if h : z.val ∈ U then ⟨g z.val,(hr _ h).1.1⟩ else x
  have hi (z : H n) (hz : z.val ∈ U) : (i z).val = g z.val := by simp [i,hz]
  let c : OpenPartialHomeomorph Z (H n) := {
    toFun := fun y => ⟨p y.val,trivial⟩
    invFun := i
    source := Subtype.val ⁻¹' O
    target := Subtype.val ⁻¹' U
    map_source' := fun y hy => (hl y.val ⟨y.property,hy⟩).1
    map_target' := by
      intro z hz
      change (i z).val ∈ O
      rw [hi z hz]
      exact (hr z.val hz).1.2
    left_inv' := by
      intro y hy
      exact Subtype.ext ((hi _ (hl y.val ⟨y.property,hy⟩).1).trans (hl _ ⟨y.property,hy⟩).2)
    right_inv' := by
      intro z hz
      exact Subtype.ext ((congrArg p (hi z hz)).trans (hr z.val hz).2)
    open_source := ho.preimage continuous_subtype_val
    open_target := hu.preimage continuous_subtype_val
    continuousOn_toFun := ((p.continuous.comp continuous_subtype_val).subtype_mk _).continuousOn
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (hg.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
        (fun z hz => hi z hz) }
  refine ⟨⟨c,p,fun _ => rfl,?_⟩,hx⟩
  intro z hz
  apply (hg.contDiffAt (hu.mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds (show z.val ∈ U from hz)] with v hv
  exact hi ((model n).symm v) hv

variable (a : Z → Param Z n) (ha : ∀ x, x ∈ (a x).c.source)
include ha in
abbrev charts : ChartedSpace (H n) Z where
  atlas := range (fun x => (a x).c)
  chartAt x := (a x).c
  mem_chart_source := ha
  chart_mem_atlas x := mem_range_self x

lemma change_smooth (b c : Param Z n) (z : H n) (hz : z ∈ b.c.target) :
    ContDiffAt ℝ ∞ (model n ∘ (b.c.symm.trans c.c) ∘ (model n).symm) z.val := by
  have he : (model n ∘ (b.c.symm.trans c.c) ∘ (model n).symm) =
      fun v => c.p (b.c.symm ((model n).symm v)).val := funext fun _ => c.coord _
  rw [he]
  exact c.p.contDiff.contDiffAt.comp _ (b.smooth z hz)

lemma compatible (b c : Param Z n) :
    ContDiffOnModel ⊤ (b.c.symm.trans c.c) (b.c.symm.trans c.c).source := by
  intro z hz
  let e := b.c.symm.trans c.c
  refine ⟨(model n).symm ⁻¹' e.source,e.open_source.preimage (model n).continuous_symm,
    hz,model n ∘ e ∘ (model n).symm,?_,fun _ _ _ => rfl⟩
  intro v hv
  exact (change_smooth b c ((model n).symm v) hv.1).contDiffWithinAt

def manifold (ha : ∀ x, x ∈ (a x).c.source) : GEO12.Manifold := by
  letI := charts a ha
  have hA : IsContDiffAtlas ⊤ (atlas (H n) Z) := by
    refine ⟨fun x => ⟨_,chart_mem_atlas (H n) x,mem_chart_source (H n) x⟩,?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨compatible (a x) (a y), compatible (a y) (a x)⟩
  have hM : IsManifold (model n) ∞ Z := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ v hv
    exact (change_smooth (a x) (a y) ((model n).symm v) hv.1.1).contDiffWithinAt
  exact {
    dim := n
    kind := .euclidean
    carrier := Z
    presentation := ⟨⟨inferInstance,inferInstance,_,hA.1⟩,
      ⟨_,maximalExtension_isMaximal hA⟩⟩
    model := model n
    inclusion := fun _ => rfl
    compatible := subset_maximalExtension hA }

include ha in
lemma embedded_val : Embedded (manifold a ha) (fun x : Z => x.val) := by
  let := charts a ha
  let : IsManifold (model n) ∞ Z := (manifold a ha).regular
  let u : Z → V d := Subtype.val
  have sm : ContMDiff (model n) 𝓘(ℝ,V d) ∞ u := by
    intro x
    refine contMDiffAt_iff.mpr ⟨continuous_subtype_val.continuousAt,?_⟩
    rw [extChartAt_model_space_eq_id]
    exact ((a x).smooth _ ((a x).c.map_source (ha x))).contDiffWithinAt
  refine ⟨sm,Topology.IsEmbedding.subtypeVal,?_⟩
  intro (x : Z)
  change Function.Injective (mfderiv (model n) 𝓘(ℝ,V d) u x)
  have hR : range (model n) ∈ 𝓝 (extChartAt (model n) x x) := by rw [full]; exact univ_mem
  unfold mfderiv
  rw [ite_eq_left ((sm x).mdifferentiableAt (by simp)),fderivWithin_of_mem_nhds hR]
  unfold writtenInExtChartAt
  rw [extChartAt_model_space_eq_id]
  let z := (a x).c x
  let g := fun v => ((a x).c.symm ((model n).symm v)).val
  change Function.Injective (fderiv ℝ g z.val)
  have hg : ContDiffAt ℝ ∞ g z.val := (a x).smooth z ((a x).c.map_source (ha x))
  have h := (a x).p.hasFDerivAt.comp z.val (hg.differentiableAt (by simp)).hasFDerivAt
  have he : (a x).p ∘ g =ᶠ[𝓝 z.val] id := by
    have ht : (model n).symm z.val ∈ (a x).c.target := (a x).c.map_source (ha x)
    filter_upwards [(model n).continuous_symm.continuousAt.preimage_mem_nhds
      ((a x).c.open_target.mem_nhds ht)] with v hv
    unfold g
    rw [Function.comp_apply,← (a x).coord,(a x).c.right_inv hv]
    rfl
  have heq := (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (𝕜 := ℝ) z.val)
  intro v w hv
  have h' := congrArg (a x).p hv
  change ((a x).p.comp (fderiv ℝ g z.val)) v = ((a x).p.comp (fderiv ℝ g z.val)) w at h'
  rw [heq] at h'
  exact h'

include ha in
lemma empty_boundary : (manifold a ha).model.boundary (manifold a ha) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x
  apply (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).mp
  unfold ModelWithCorners.IsInteriorPoint
  change _ ∈ interior (range (model n))
  rw [full,interior_univ]
  trivial

end Atlas

theorem locus_exists (L : Model D (V (dim D))) (hk : IsCompact (zeros L)) :
    Nonempty (Locus L) := by
  choose a ha using fun x : zeros L => param_exists x (graph L x.val x.property)
  let M := manifold a ha
  let u : M → V (dim D) := fun x : zeros L => x.val
  have hu : Embedded M u := embedded_val a ha
  have hm (x : M) : u x ∈ zeros L := (show zeros L from x).property
  refine ⟨⟨M,rfl,⟨isCompact_iff_compactSpace.mp hk,empty_boundary a ha⟩,u,hu,
    Subtype.range_val,?_⟩⟩
  intro x
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v,rfl⟩
    have hd := L.smooth.contDiffAt (L.op.mem_nhds (hm x).1)
    have hs : MDifferentiableAt 𝓘(ℝ,V (dim D)) 𝓘(ℝ,V L.m) L.s (u x) :=
      (hd.differentiableAt (by simp)).mdifferentiableAt
    have h := mfderiv_comp x hs ((hu.1 x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,show L.s ∘ u = fun _ => (0 : V L.m) from funext fun y => (hm y).2,
      mfderiv_const] at h
    exact (congrArg (fun m => m v) h).symm
  · rw [← (LinearEquiv.ofInjective (derivative M u x) (hu.2.2 x : Function.Injective (derivative M u x))).finrank_eq,
      show Module.finrank ℝ (LinearMap.ker (fderiv ℝ L.s (u x)).toLinearMap) = n from kernel_dimension L ⟨u x,(hm x).1⟩ (hm x).2]
    change Module.finrank ℝ (V n) = n
    simp [V]

open JointTopology Bundle
lemma totalHausdorff {Y : Type} [TopologicalSpace Y] [T2Space Y] (W : PlaneBundle ℝ Y) :
    T2Space W.Total := by
  have aux' {T : Type} [TopologicalSpace T] [T2Space T] (V : VBundle ℝ T) :
      T2Space V.Total := by
    apply t2_iff_nhds.mpr
    intro x y h
    have uniq {S : Type} [TopologicalSpace S] [T2Space S] (f : V.Total → S)
        (a : ContinuousAt f x) (b : ContinuousAt f y) : f x = f y :=
      tendsto_nhds_unique (a.tendsto.mono_left inf_le_left) (b.tendsto.mono_left inf_le_right)
    have cp := FiberBundle.continuous_proj V.F V.E
    have he := uniq _ cp.continuousAt cp.continuousAt
    let e := trivializationAt V.F V.E x.1
    have hx : x ∈ e.source := e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    have hy : y ∈ e.source := e.mem_source.mpr (by rw [← he]; exact e.mem_source.mp hx)
    exact e.injOn hx hy (uniq e (e.continuousAt hx) (e.continuousAt hy))
  have : ∀ k, T2Space (W.part k).Total := fun k => aux' (W.part k)
  unfold PlaneBundle.Total
  infer_instance

namespace Locus
variable {L : Model D (V (dim D))} (R : Locus L)

lemma closedNormal : IsClosed {p : R.M × V (dim D) | p.2 ∈ normal R.M R.u p.1} := by
  let := R.closed.1
  let T := fun x => LinearMap.range (derivative R.M R.u x)
  have h := ((NormalBundles.ambient R.M).2 _ R.u R.emb).1.1
  have hex (x : R.M) : ∃ B, Complement.OrthogonalOnto B (T x) := by
    obtain ⟨U,_,hx,B,hB⟩ := Complement.localProjection T h x
    exact ⟨_,hB ⟨x,hx⟩⟩
  choose P hp using hex
  have hc : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨U,ho,hx,B,hB⟩ := Complement.localProjection T h x
    apply ContinuousOn.continuousAt _ (ho.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    exact B.continuous.congr fun y => Complement.unique (hB y) (hp y.val)
  have he : {p : R.M × V (dim D) | p.2 ∈ normal R.M R.u p.1} =
      {p | (P p.1).mulVec p.2 = 0} := by
    ext p
    exact ((hp p.1).2.2 p.2).symm
  rw [he]
  exact isClosed_eq ((hc.comp continuous_fst).matrix_mulVec continuous_snd) continuous_const

end Locus

variable (W : PlaneBundle ℝ X)
def scale (p : W.Total) (a : ℝ) : W.Total := ⟨p.1,p.2.1,a • p.2.2⟩

theorem scale_continuous : Continuous fun z : W.Total × ℝ => scale W z.1 z.2 := by
  let F (k : ℕ) := W.part k
  let s (k : ℕ) : (F k).Total × ℝ → W.Total :=
    fun z => ⟨k,z.1.1,z.2 • z.1.2⟩
  have hs (k : ℕ) : Continuous (s k) := by
    let L := F k
    let f : L.Total × ℝ → L.Total := fun z => ⟨z.1.1,z.2 • z.1.2⟩
    suffices Continuous f from continuous_sigmaMk.comp this
    apply continuous_iff_continuousAt.mpr
    intro z
    let e := trivializationAt L.F L.E z.1.1
    have h := (FiberBundle.continuousAt_totalSpace L.F (Prod.fst : L.Total × ℝ → L.Total)
      (x₀ := z)).mp continuousAt_fst
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨h.1, (continuousAt_snd.smul h.2).congr ?_⟩
    have he : ∀ᶠ q : L.Total × ℝ in 𝓝 z, q.1.1 ∈ e.baseSet :=
      h.1.eventually (e.open_baseSet.eventually_mem (FiberBundle.mem_baseSet_trivializationAt _ _ _))
    filter_upwards [he] with q hq
    exact ((e.linear ℝ hq).map_smul q.2 q.1.2).symm
  let c : C(W.Total,C(ℝ,W.Total)) :=
    ⟨fun p => (ContinuousMap.curry ⟨s p.1,hs p.1⟩) p.2,
      continuous_sigma_iff.mpr fun k => (ContinuousMap.curry ⟨s k,hs k⟩).continuous⟩
  exact ContinuousMap.continuous_uncurry_of_continuous c

lemma bounded_graph {d : ℕ} {T : Type} [TopologicalSpace T] (f : T → V d)
    (h : IsClosed {p : T × Metric.closedBall (0 : V d) 1 |
      p.2.val = (1 - ‖p.2.val‖) • f p.1}) : Continuous f := by
  let a (x : T) := (1 + ‖f x‖)⁻¹
  have ha (x) : 0 < a x := by unfold a; positivity
  have hn (x) : 1 - ‖a x • f x‖ = a x := by
    rw [norm_smul,Real.norm_of_nonneg (ha x).le]
    unfold a
    field_simp
    ring
  let g : T → Metric.closedBall (0 : V d) 1 := fun x => ⟨a x • f x,by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [hn x,ha x]⟩
  have cg : Continuous g := by
    apply continuous_of_isClosed_graph
    convert h using 1
    ext ⟨x,v⟩
    change g x = v ↔ v.val = (1 - ‖v.val‖) • f x
    constructor
    · rintro rfl
      change a x • f x = (1 - ‖a x • f x‖) • f x
      rw [hn]
    · intro he
      have hl := v.property
      rw [Metric.mem_closedBall,dist_zero_right] at hl
      have eq := congrArg norm he
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hl)] at eq
      have hh : a x = 1 - ‖v.val‖ := by
        unfold a
        field_simp
        nlinarith
      apply Subtype.ext
      change a x • f x = v.val
      rw [hh,← he]
  have cv := continuous_subtype_val.comp cg
  have ca : Continuous a := (continuous_const.sub cv.norm).congr hn
  exact ((ca.inv₀ (fun x => (ha x).ne')).smul cv).congr fun x =>
    inv_smul_smul₀ (ha x).ne' (f x)

lemma point_injective (x : X) : Function.Injective (W.point x) := by
  intro v w h
  have e := eq_of_heq (Sigma.mk.inj h).2
  exact eq_of_heq (Bundle.TotalSpace.mk.inj e).2

namespace Locus
variable {L : Model D (V (dim D))} (R : Locus L)

lemma inverse_family [T2Space X] {T : Type} [TopologicalSpace T]
    (q : T → R.M) (cp : Continuous q) (v : ∀ t, (B D).Fiber (R.label (q t)))
    (cv : Continuous fun t => (B D).point (R.label (q t)) (v t)) :
    Continuous fun t => ((R.iso (q t)).symm (v t)).val := by
  have := totalHausdorff (B D)
  let f := fun p : T => ((R.iso (q p)).symm (v p)).val
  let K := Metric.closedBall (0 : V (dim D)) 1
  let S := {p : T × K | p.2.val ∈ normal R.M R.u (q p.1)}
  have cs : IsClosed S := R.closedNormal.preimage
    ((cp.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  let l := fun p : S => (B D).point (R.label (q p.val.1))
    (R.iso (q p.val.1) ⟨p.val.2.val,p.property⟩)
  let r := fun p : S => scale (B D) ((B D).point (R.label (q p.val.1)) (v p.val.1)) (1 - ‖p.val.2.val‖)
  have cl : Continuous l := R.forward.comp (((cp.comp continuous_subtype_val.fst).prodMk
    (continuous_subtype_val.comp continuous_subtype_val.snd)).subtype_mk (fun x : S => x.property))
  have cr : Continuous r := (scale_continuous (B D)).comp
    ((cv.comp continuous_subtype_val.fst).prodMk
    (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val.snd).norm))
  have eq (p : S) : l p = r p ↔ p.val.2.val = (1 - ‖p.val.2.val‖) • f p.val.1 := by
    have hs (w : T) (t : ℝ) : scale (B D) ((B D).point (R.label (q w)) (v w)) t =
        (B D).point (R.label (q w)) (t • v w) := rfl
    unfold l r
    rw [hs,(point_injective _ _).eq_iff,← LinearEquiv.eq_symm_apply,map_smul]
    exact Subtype.ext_iff
  apply bounded_graph f
  convert cs.isClosedMap_subtype_val _ (isClosed_eq cl cr) using 1
  ext p
  constructor
  · intro h
    have hm : p ∈ S := by
      change p.2.val ∈ normal R.M R.u (q p.1)
      rw [show p.2.val = _ from h]
      exact Submodule.smul_mem _ _ ((R.iso (q p.1)).symm _).property
    exact ⟨⟨p,hm⟩,(eq _).mpr h,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact (eq q).mp hq

lemma inverse [T2Space X] : R.InverseContinuous := by
  let P := (B D).pullback R.label
  have cp : Continuous P.proj := by
    apply continuous_sigma_iff.mpr
    intro k
    exact continuous_subtype_val.comp (FiberBundle.continuous_proj (P.part k).F (P.part k).E)
  apply R.inverse_family P.proj cp P.vector
  refine (Thom.pullbackTotal (B D) R.label).continuous.congr ?_
  rintro ⟨k,⟨⟨x,h⟩,v⟩⟩
  subst k
  rfl
end Locus

section Assembly
open PlaneBundle PlaneBundle.Assembly
variable {Y I T : Type} [TopologicalSpace Y] [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace T] (f : C(Y,I)) (E : ∀ i, VBundle ℝ (Level f i))

def pack {i : I} (x : Level f i) :
    (E i).E x ≃ₗ[ℝ] (assemble f E).Fiber x.val := by
  obtain ⟨x,h⟩ := x
  subst i
  exact (fiberEquiv f E x).toLinearEquiv

lemma pack_cont {i : I} (x : T → Level f i) (cx : Continuous x)
    (v : ∀ t, (E i).E (x t)) (cv : Continuous fun t => (⟨x t,v t⟩ : (E i).Total)) :
    Continuous fun t => (assemble f E).point (x t).val (pack f E (x t) (v t)) := by
  let k := (E i).rank
  let y : Level f i → Base f E k := fun z => ⟨z.val,by
    change (E (f z.val)).rank = k
    rw [z.property]⟩
  let e := coordinates (E i) k rfl
  let p : (z : Level f i) → (E i).E z → ((assemble f E).part k).Total := fun z w =>
    ⟨y z,e (VectorBundle.continuousLinearEquivAt ℝ (E i).F (E i).E z w)⟩
  have eq (z : Level f i) (w : (E i).E z) :
      (assemble f E).point z.val (pack f E z w) = ⟨k,p z w⟩ := by
    obtain ⟨z,h⟩ := z
    subst i
    rfl
  simp_rw [eq]
  apply continuous_sigmaMk.comp
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(continuous_subtype_val.comp cx).subtype_mk _ |>.continuousAt,?_⟩
  let a := chart (E i) (x t)
  have h := (FiberBundle.continuousAt_totalSpace (E i).F (fun s => (⟨x s,v s⟩ : (E i).Total))
    (x₀ := t)).mp cv.continuousAt
  apply (e.continuous.continuousAt.comp h.2).congr
  filter_upwards [cx.continuousAt.preimage_mem_nhds
    (a.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with s hs
  let b := chart (E i) (x s)
  let hb : x s ∈ b.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  change e (a.continuousLinearEquivAt ℝ (x s) hs (v s)) =
    transition f E k (core f E k |>.indexAt (y (x s))) (core f E k |>.indexAt (y (x t)))
      (y (x s)) (e (b.continuousLinearEquivAt ℝ (x s) hb (v s)))
  have idx (z : Level f i) : (core f E k).indexAt (y z) =
      (⟨i,z,rfl⟩ : Index f E k) := by
    obtain ⟨z,h⟩ := z
    subst i
    rfl
  rw [idx,idx,same _ _ _ _ _ _ (x s).property]
  change _ = e ((b.coordChangeL ℝ a (x s)) (e.symm (e _)))
  rw [ContinuousLinearEquiv.symm_apply_apply,
    ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hb,hs⟩]
  simp only [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]
  rfl
end Assembly

open PlaneBundle Module
section Sum
variable (A : Oriented X) (j : ℕ) {k : ℕ}

def sumAt (x : Level A.bundle.rank k) :
    ((A.bundle.part k).E x × V j) ≃ₗ[ℝ] (stabilized A j).Fiber x.val :=
  ((Transport.atLevel A.bundle k x).symm.prodCongr (LinearEquiv.refl ℝ (V j))).trans
    (block A j x.val)

lemma sumAt_cont {T : Type} [TopologicalSpace T] (x : T → Level A.bundle.rank k)
    (cx : Continuous x) (v : ∀ t, (A.bundle.part k).E (x t)) (w : V j)
    (cv : Continuous fun t => (⟨x t,v t⟩ : (A.bundle.part k).Total)) :
    Continuous fun t => (stabilized A j).point (x t).val (sumAt A j (x t) (v t,w)) := by
  let W := PlaneBundle.trivial ℝ X j
  let f := A.bundle.rank.prodMk W.rank
  let E := fun i => (A.bundle.jointLeft W i).sum (A.bundle.jointRight W i)
  let y : Level A.bundle.rank k → Level f (k,j) :=
    fun z => ⟨z.val,Prod.ext z.property rfl⟩
  have cy : Continuous (y ∘ x) := (continuous_subtype_val.comp cx).subtype_mk _
  have eq (z : Level A.bundle.rank k) (u : (A.bundle.part k).E z) :
      sumAt A j z (u,w) = pack f E (y z) (u,w) := by
    obtain ⟨z,h⟩ := z
    subst k
    rfl
  simp_rw [eq]
  apply pack_cont f E (y ∘ x) cy (fun t => (v t,w))
  let U := A.bundle.jointLeft W (k,j)
  let V' := A.bundle.jointRight W (k,j)
  apply (FiberBundle.Prod.isInducing_diag U.F U.E V'.F V'.E).continuous_iff.mpr
  apply Continuous.prodMk
  · let g : Level f (k,j) → Level A.bundle.rank k := fun z => ⟨z.val,congrArg Prod.fst z.property⟩
    apply (inducing_pullbackTotalSpaceEmbedding (A.bundle.part k).F (A.bundle.part k).E g).continuous_iff.mpr
    exact cy.prodMk cv
  · let g : Level f (k,j) → Level W.rank j := fun z => ⟨z.val,congrArg Prod.snd z.property⟩
    apply (inducing_pullbackTotalSpaceEmbedding (W.part j).F (W.part j).E g).continuous_iff.mpr
    exact cy.prodMk ((Trivial.homeomorphProd (Level W.rank j) (V j)).symm.continuous.comp
      (((continuous_subtype_val.comp cx).subtype_mk (fun _ => rfl)).prodMk continuous_const))
end Sum

section Signs
open NormalBundles (ord_nz ord_change pol_mul nz)
variable {Y : Type} [TopologicalSpace Y] (E : VBundle ℝ Y)

def chartBasis (a y : Y) (h : y ∈ (PlaneBundle.chart E a).baseSet) :=
  (Module.finBasis ℝ E.F).map
    ((PlaneBundle.chart E a).continuousLinearEquivAt ℝ y h).symm.toLinearEquiv

def epsilon (o : FrameOrientation E) (a y : Y) (h : y ∈ (PlaneBundle.chart E a).baseSet) : ℝ :=
  if o.sign a ⟨y,h⟩ then 1 else -1

lemma chart_change (o : FrameOrientation E) (a b y : Y)
    (ha : y ∈ (PlaneBundle.chart E a).baseSet) (hb : y ∈ (PlaneBundle.chart E b).baseSet) :
    polarity (((chartBasis E b y hb).toMatrix (chartBasis E a y ha)).det) *
      epsilon E o a y ha = epsilon E o b y hb := by
  let u := (PlaneBundle.chart E a).coordChangeL ℝ (PlaneBundle.chart E b) y
  let B := Module.finBasis ℝ E.F
  have he : (chartBasis E b y hb).toMatrix (chartBasis E a y ha) =
      LinearMap.toMatrix B B u.toLinearEquiv.toLinearMap := by
    unfold u
    rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨ha,hb⟩]
    ext i j
    simp [chartBasis,B,Basis.toMatrix_apply,LinearMap.toMatrix_apply]
  rw [he,LinearMap.det_toMatrix]
  unfold polarity epsilon
  unfold u
  simp only [← o.compatible a b y ha hb]
  cases o.sign a ⟨y,ha⟩ <;> cases o.sign b ⟨y,hb⟩ <;> norm_num

lemma block_det {F N : Type} [AddCommGroup F] [Module ℝ F] [AddCommGroup N] [Module ℝ N]
    {r j : ℕ} (a b : Basis (Fin r) ℝ F) (e : (F × V j) ≃ₗ[ℝ] N) :
    let g := fun c : Basis (Fin r) ℝ F =>
      ((c.prod (Pi.basisFun ℝ (Fin j))).map e).reindex finSumFinEquiv
    ((g a).toMatrix (g b)).det = (a.toMatrix b).det := by
  intro g
  have he : ((g a).toMatrix (g b)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (a.toMatrix b) 0 0 (1 : Matrix (Fin j) (Fin j) ℝ) := by
    ext i k
    cases i <;> cases k <;>
      simp [g,Matrix.submatrix_apply,Basis.toMatrix_apply,Matrix.one_apply,Pi.single_apply]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv,he,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,mul_one]
end Signs

namespace Locus
open NormalBundles (ord_nz ord_change pol_mul nz)
variable {L : Model D (V (dim D))} (R : Locus L)

def standard (x : R.M) :=
  (((blockFrame A D.j (R.label x)).map (R.iso x).symm).reindex finSumFinEquiv)

def sign (x : R.M) (b : Frame R.M x) :=
  polarity (ordered (R.ambient_size x) (derivative R.M R.u x) b (R.standard x)).det *
    chartSign A (R.label x)

lemma sign_change (x : R.M) (b c : Frame R.M x) :
    R.sign x c = polarity (b.toMatrix c).det * R.sign x b := by
  let := R.closed.1
  obtain ⟨e,he⟩ := ((NormalBundles.ambient R.M).2 _ R.u R.emb).2 x
  unfold sign
  rw [ord_change _ _ e he b c (R.standard x) (R.standard x),Basis.toMatrix_self,Matrix.det_one,
    mul_one,pol_mul (ord_nz _ _ _ he _ _) (nz _ _)]
  ac_rfl

variable {k : ℕ}
def level (x : R.M) (h : A.bundle.rank (R.label x) = k) : Level A.bundle.rank k :=
  ⟨R.label x,h⟩

def columns (a : Level A.bundle.rank k) (x : R.M) (h : A.bundle.rank (R.label x) = k)
    (ha : R.level x h ∈ (PlaneBundle.chart (A.bundle.part k) a).baseSet) :=
  (((chartBasis (A.bundle.part k) a (R.level x h) ha).prod (Pi.basisFun ℝ (Fin D.j))).map
    ((sumAt A D.j (R.level x h)).trans (R.iso x).symm)).reindex finSumFinEquiv

lemma sign_formula (x : R.M) (b : Frame R.M x) (h : A.bundle.rank (R.label x) = k)
    (a : Level A.bundle.rank k)
    (ha : R.level x h ∈ (PlaneBundle.chart (A.bundle.part k) a).baseSet)
    (hs : dim D = R.M.dim + ((A.bundle.part k).rank + D.j)) :
    R.sign x b =
    polarity (ordered hs (derivative R.M R.u x) b (R.columns a x h ha)).det *
      epsilon (A.bundle.part k) (A.orientation k) a (R.level x h) ha := by
  subst k
  let := R.closed.1
  obtain ⟨e,he⟩ := ((NormalBundles.ambient R.M).2 _ R.u R.emb).2 x
  let y := R.level x rfl
  let E := A.bundle.part (A.bundle.rank (R.label x))
  have hy : y ∈ (PlaneBundle.chart E y).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hh : ((R.standard x).toMatrix (R.columns a x rfl ha)).det =
      ((chartBasis E y y hy).toMatrix (chartBasis E a y ha)).det := by
    exact block_det (chartBasis E y y hy) (chartBasis E a y ha)
      ((sumAt A D.j y).trans (R.iso x).symm)
  unfold sign
  erw [ord_change hs _ e he b b (R.standard x) (R.columns a x rfl ha),
    Basis.toMatrix_self,Matrix.det_one,one_mul,hh,
    pol_mul (ord_nz _ _ _ he _ _) (nz _ _),mul_assoc,
    chart_change E (A.orientation _) a y y ha hy]
  rfl

lemma columns_cont [T2Space X] {T : Type} [TopologicalSpace T]
    (q : T → R.M) (cq : Continuous q) (h : ∀ t, A.bundle.rank (R.label (q t)) = k)
    (a : Level A.bundle.rank k)
    (ha : ∀ t, R.level (q t) (h t) ∈ (PlaneBundle.chart (A.bundle.part k) a).baseSet)
    (i : Fin ((A.bundle.part k).rank + D.j)) :
    Continuous fun t => (R.columns a (q t) (h t) (ha t) i).val := by
  let E := A.bundle.part k
  let y := fun t => R.level (q t) (h t)
  have cy : Continuous y := (R.label.continuous.comp cq).subtype_mk _
  let e := PlaneBundle.chart E a
  let m := fun t => (e.continuousLinearEquivAt ℝ (y t) (ha t)).symm
  have aux (v : E.F) (w : V D.j) : Continuous fun t =>
      ((R.iso (q t)).symm (sumAt A D.j (y t) (m t v,w))).val := by
    apply R.inverse_family q cq
    apply sumAt_cont A D.j y cy (fun t => m t v) w
    exact (e.continuousOn_symm.comp_continuous (cy.prodMk (continuous_const (y := v)))
      (fun t => ⟨ha t,trivial⟩)).congr fun t =>
        by
          unfold m
          rw [Trivialization.symm_continuousLinearEquivAt_eq,Trivialization.symmL_apply _ (ha t)]
          rfl
  unfold columns
  simp only [Basis.reindex_apply,Basis.map_apply,LinearEquiv.trans_apply]
  generalize finSumFinEquiv.symm i = j
  cases j with
  | inl j =>
    simp only [Basis.prod_apply,chartBasis]
    exact aux (Module.finBasis ℝ E.F j) 0
  | inr j =>
    have H := aux 0 (Pi.basisFun ℝ (Fin D.j) j)
    simp only [map_zero] at H
    simp only [Basis.prod_apply]
    exact H

lemma sign_cont [T2Space X] (U : Set R.M) (hu : IsOpen U) (b : ∀ x, Frame R.M x)
    (hb : FrameOn R.M U b) : ContinuousOn (fun x => R.sign x (b x)) U := by
  let := R.closed.1
  let E := A.bundle.part D.r
  let y := fun x => R.level x (D.rank (R.label x))
  have cy : Continuous y := R.label.continuous.subtype_mk _
  intro x hx
  have hs : dim D = R.M.dim + (E.rank + D.j) := by
    have he : E.rank + D.j = D.r + D.suspension := by
      unfold E
      simp only [A.bundle.dimension,Stage.j,stageExtra,ite_eq_left (show Nonempty X from ⟨R.label x⟩)]
    rw [he,R.size]
  let a := y x
  let W := U ∩ y ⁻¹' (PlaneBundle.chart E a).baseSet
  have ho : IsOpen W := hu.inter ((PlaneBundle.chart E a).open_baseSet.preimage cy)
  have hw : x ∈ W := ⟨hx,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
  apply ContinuousAt.continuousWithinAt
  apply ContinuousOn.continuousAt _ (ho.mem_nhds hw)
  rw [continuousOn_iff_continuous_domRestrict]
  let c := fun t : W => R.columns a t.val (D.rank _) t.property.2
  have cc := R.columns_cont (Subtype.val : W → R.M) continuous_subtype_val
    (fun t => D.rank _) a (fun t => t.property.2)
  let F := fun t : W => ordered hs (derivative R.M R.u t.val) (b t.val) (c t)
  have cf : Continuous F := by
    apply continuous_matrix
    intro i j
    unfold F ordered
    generalize Fin.cast hs j = l
    cases l using Fin.addCases with
    | left l =>
      simp only [Fin.append_left]
      exact (continuous_apply i).comp ((NormalBundles.derivCont R.emb id U
        (fun z => b z l) (hb l).continuousOn).comp_continuous continuous_subtype_val
        (fun t : W => t.property.1))
    | right l =>
      simp only [Fin.append_right]
      exact (continuous_apply i).comp (cc l)
  have cd : Continuous fun t => polarity (F t).det := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨e,he⟩ := ((NormalBundles.ambient R.M).2 _ R.u R.emb).2 t.val
    exact (NormalBundles.pol_cont (show (F t).det ≠ 0 from ord_nz hs _ e he _ _)).comp
      (f := fun w => (F w).det) cf.matrix_det.continuousAt
  have ce : Continuous fun t : W => epsilon E (A.orientation D.r) a (y t.val) t.property.2 :=
    (continuous_of_discreteTopology (f := fun z : Bool => if z then (1 : ℝ) else -1)).comp
      (((A.orientation D.r).sign a).continuous.comp
        ((cy.comp continuous_subtype_val).subtype_mk (fun t : W => t.property.2)))
  exact (cd.mul ce).congr fun t =>
    (R.sign_formula t.val (b t.val) (D.rank _) a t.property.2 hs).symm

def orientation [T2Space X] : GEO12.Orientation R.M where
  sign := R.sign
  unit := by
    intro x b
    unfold sign
    rw [abs_mul]
    have h (v : ℝ) : |polarity v| = 1 := by unfold polarity; split <;> simp
    rw [h,one_mul]
    unfold chartSign
    dsimp only
    split <;> simp
  change := R.sign_change
  continuous := R.sign_cont

lemma orients [T2Space X] : R.Orients R.orientation := by
  intro x b
  change (_ * chartSign A (R.label x)) * chartSign A (R.label x) = _
  rw [mul_assoc,show chartSign A (R.label x) * chartSign A (R.label x) = 1 by
    unfold chartSign
    dsimp only
    split <;> simp,mul_one]
  rfl
end Locus

theorem closed_exists : FixedZeroClosedSpec.closedType := by
  intro X _ _ n A D g L hp hk
  have : T2Space X := P202.Cellular.CWStructure.hausdorff
  have he : zeros L = {x : V (dim D) | Hit D (g.val x)} :=
    Set.ext fun x => (hit_zero L x _ (hp x)).symm
  obtain ⟨R⟩ := locus_exists L (he.symm ▸ hk)
  exact R.assemble g hp R.inverse R.orientation R.orients

end IndexGeometry.TOP08.FixedZeroClosed
