import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualModelTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SModelCorner
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SModelOrbits
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SModelRadii
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSmoothHandle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SModelCorner
/-! A marked handle presentation of the quadratic cobordism in TOP02-6.2.
The positive-index argument takes the corner construction as a parameter.
The height of its new boundary is a function of the conserved product of
squared radii. Absorbing along these trajectories identifies both markings
by the same outgoing isotopy. The two empty-rim cases are independent. -/

noncomputable section
namespace JointTopology.Surgery.ModelTrace
open HandleData SurgeryData SmoothManifolds Topology Set Filter
open scoped ContDiff
universe u

variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
open Quadratic
open QuadraticData
variable {b : ℝ} {C : Cobordism L M}

set_option maxHeartbeats 600000

section BlockChart

private theorem blockPatch (G : Gluing a b C) (z : block k q b) (hz : z.val = 0) :
    ∃ e : OpenPartialHomeomorph C.W.X (QuadraticData.Plane k q),
      G.inside z ∈ e.source ∧ e (G.inside z) = 0 ∧
      ∀ x ∈ e.source, ∃ w, G.inside w = x ∧ w.val = e x := by
  let U : Set (QuadraticData.Plane k q) := {w | f w ∈ Ioo (-1:ℝ) 1 ∧ r w < b}
  have hb := G.small.1.trans G.small.2
  have hU : IsOpen U := by
    have hf : Continuous (@f k q) := by unfold f; fun_prop
    have hr : Continuous (@r k q) := by unfold r; fun_prop
    exact (isOpen_Ioo.preimage hf).inter (isOpen_lt hr continuous_const)
  have h0 : z.val ∈ U := by rw [hz]; simp [U,f,r,hb]
  let j : U → block k q b := fun v => ⟨v.val,⟨v.property.1.1.le,v.property.1.2.le⟩,v.property.2.le⟩
  let i := G.inside ∘ j
  have hi : IsOpenEmbedding i := by
    refine ⟨G.innerEmb.comp (IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal),?_⟩
    rw [← G.quotient.isCoinducing.isOpen_preimage,isOpen_sum_iff]
    change IsOpen (G.inside ⁻¹' range i) ∧ IsOpen (G.outside ⁻¹' range i)
    have hl : G.inside ⁻¹' range i = Subtype.val ⁻¹' U := by
      ext w
      constructor
      · rintro ⟨v,hv⟩
        rw [← G.innerEmb.injective hv]
        exact v.property
      · exact fun h => ⟨⟨_,h⟩,rfl⟩
    have hr : G.outside ⁻¹' range i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨v,hv⟩
      obtain ⟨u,he,_⟩ := (G.meet (j v) p).mp hv
      have eq : r v.val = b := (congrArg r he).trans
        (congrArg (fun t => t.2.2) (coords_recover u p.2.val b hb))
      exact v.property.2.ne eq
    rw [hl,hr]
    exact ⟨hU.preimage continuous_subtype_val,isOpen_empty⟩
  let v : U := ⟨z.val,h0⟩
  have : Nonempty U := ⟨v⟩
  let I := hi.toOpenPartialHomeomorph i
  let V := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let e := I.symm.trans V
  have inv (w : U) : e (i w) = w.val :=
    congrArg Subtype.val (hi.toOpenPartialHomeomorph_left_inv i)
  refine ⟨e,⟨I.map_source (show v ∈ I.source from mem_univ v),mem_univ _⟩,
    (inv v).trans hz,?_⟩
  intro x hx
  have h : x ∈ I.target := hx.1
  obtain ⟨w,rfl⟩ := show x ∈ range i by simpa [I] using h
  exact ⟨j w,rfl,(inv w).symm⟩

private theorem blockForward (G : Gluing a b C)
    (e : OpenPartialHomeomorph C.W.X (QuadraticData.Plane k q))
    (he : ∀ x ∈ e.source, ∃ w, G.inside w = x ∧ w.val = e x)
    {p : C.W.X} (hp : p ∈ e.source)
    {c : ModelData.ModelChart (d+1) C.W.kind C.W.X}
    (hc : c ∈ C.W.smooth.smoothStructure.val) (hx : p ∈ c.source) :
    ∃ (U : Set (ModelData.Euclidean (d+1))) (g : ModelData.Euclidean (d+1) → QuadraticData.Plane k q),
      IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ᶠ x in 𝓝 p, (c x).val ∈ U ∧ g (c x).val = e x := by
  have hz := c.map_source hx
  have hp' : c.symm (c p) ∈ e.source := by rwa [c.left_inv hx]
  have hg : charts C.W.smooth _ c.symm (c p) := by
    refine (DGlue.testChart C.W.smooth hc _ _ _ (c.map_target hz)).mpr
      ⟨c.symm.continuousAt hz,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
    filter_upwards [c.open_target.eventually_mem hz] with y hy
    exact congrArg Subtype.val (c.right_inv hy).symm
  obtain ⟨w,_,_⟩ := he _ hp
  classical
  let l := fun y => if h : c.symm y ∈ e.source then (he _ h).choose else w
  have eq : G.inside ∘ l =ᶠ[𝓝 (c p)] c.symm := by
    filter_upwards [hg.1.eventually (e.open_source.eventually_mem hp')] with y hy
    exact (congrArg G.inside (dite_eq_left hy : l y = _)).trans (he _ hy).choose_spec.1
  have ha := (G.innerSmooth _ _ _ l _ rfl).mpr ((DGlue.chartsCongr C.W.smooth eq).mpr hg)
  obtain ⟨U,ho,hm,g,hs,eg⟩ := ha
  refine ⟨U,g,ho,hs,?_⟩
  filter_upwards [(c.continuousAt hx).eventually eg, c.open_source.eventually_mem hx,
    e.open_source.eventually_mem hp,
    (continuousAt_subtype_val.comp (c.continuousAt hx)).eventually (ho.eventually_mem hm)]
    with x h hcx hex hm'
  have hy : c.symm (c x) ∈ e.source := by rwa [c.left_inv hcx]
  refine ⟨hm',h.trans ?_⟩
  change (l (c x)).val = e x
  rw [show l (c x) = _ from dite_eq_left hy,(he _ hy).choose_spec.2,c.left_inv hcx]

private theorem blockBackward (G : Gluing a b C)
    (e : OpenPartialHomeomorph C.W.X (QuadraticData.Plane k q))
    (he : ∀ x ∈ e.source, ∃ w, G.inside w = x ∧ w.val = e x)
    {c : ModelData.ModelChart (d+1) C.W.kind C.W.X}
    (hc : c ∈ C.W.smooth.smoothStructure.val) (hx : e.source ⊆ c.source) :
    ContDiffOn ℝ ∞ (fun w => (c (e.symm w)).val) e.target := by
  let A := Quadratic.Band.axes a
  let V := A ⁻¹' e.target
  have hV : IsOpen V := e.open_target.preimage A.continuous
  let l : V → block k q b := fun y => (he _ (e.map_target y.property)).choose
  have hl (y : V) : G.inside (l y) = e.symm (A y.val) ∧ (l y).val = A y.val := by
    obtain ⟨h,h'⟩ := (he _ (e.map_target y.property)).choose_spec
    exact ⟨h,h'.trans (e.right_inv y.property)⟩
  intro w hw
  let z : V := ⟨A.symm w,by change A (A.symm w) ∈ e.target; rwa [A.apply_symm_apply]⟩
  have ha : ambient Subtype.val V l z :=
    ⟨univ,isOpen_univ,mem_univ _,A,A.contDiff.contDiffOn,Eventually.of_forall fun y => (hl y).2.symm⟩
  have hp := (G.innerSmooth _ _ _ l z rfl).mp ha
  have hcz : (G.inside ∘ l) z ∈ c.source := by
    rw [Function.comp_apply,(hl z).1]
    exact hx (e.map_target z.property)
  obtain ⟨U,ho,hm,g,hs,eg⟩ := hp.2 c hc hcz
  have hg : ContDiffAt ℝ ∞ (g ∘ A.symm) w :=
    (hs.contDiffAt (ho.mem_nhds hm)).comp w A.symm.contDiff.contDiffAt
  apply ContDiffAt.contDiffWithinAt
  apply hg.congr_of_eventuallyEq
  have h : ∀ᶠ v in 𝓝 (A.symm w), g v = (c (e.symm (A v))).val := by
    rw [← show z.val = A.symm w from rfl,← hV.isOpenEmbedding_subtypeVal.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [eg] with y hy
    exact hy.trans (congrArg (fun x => (c x).val) (hl y).1)
  filter_upwards [A.symm.continuous.continuousAt.eventually h] with v hv
  rw [Function.comp_apply,hv,A.apply_symm_apply]

/-- Choose the actual block coordinates in the local Morse model, so the
scaled handle is computed in the same coordinates as the transported walls. -/
theorem blockLocalModel (G : Gluing a b C) (z : block k q b) (hz : z.val = 0) :
    ∃ P : HandleBlock.LocalModel C.W.smooth G.height (G.inside z) k q,
      ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w := by
  obtain ⟨e,he,h0,hi⟩ := blockPatch G z hz
  obtain ⟨c,hc,hx⟩ := C.W.smooth.smoothStructure.property.1.1 (G.inside z)
  obtain ⟨U,g,ho,hs,eg⟩ := blockForward G e hi he hc hx
  obtain ⟨V,hV,hVo,hp⟩ := mem_nhds_iff.mp (eg.and (c.open_source.eventually_mem hx))
  let E := e.restrOpen V hVo
  have sub : E.source ⊆ c.source := fun _ h => (hV h.2).2
  have H : ∀ x ∈ E.source, ∃ w, G.inside w = x ∧ w.val = E x := fun x h => hi x h.1
  refine ⟨⟨E,⟨he,hp⟩,h0,?_,c,hc,sub,U,g,_,ho,hs,blockBackward G E H hc sub,
    fun x h => (hV h.2).1,fun _ _ => rfl⟩,?_⟩
  · intro x h
    obtain ⟨v,hv,hv'⟩ := H x h
    rw [← hv',← hv,G.onBlock,G.onBlock,hz]
    simp [f,sub_eq_add_neg,add_comm]
  · intro w hw
    obtain ⟨v,hv,hv'⟩ := H _ (E.map_target hw)
    exact ⟨v,hv'.trans (E.right_inv hw),hv⟩

open MorseData SmoothHandle

private theorem central_slab (G : Gluing a b C) (z : block k q b) (hz : z.val = 0)
    (hu : ∀ y, IsCritical C.W.smooth G.height y ↔ y = G.inside z) :
    ∀ x ∈ slab G.height (G.height (G.inside z) - 1/2) (G.height (G.inside z) + 1/2),
      x ∉ boundary C.W.smooth ∧ (IsCritical C.W.smooth G.height x → x = G.inside z) := by
  have h0 : G.height (G.inside z) = 0 := by rw [G.onBlock,hz]; simp [f]
  intro x hx
  refine ⟨?_,(hu x).mp⟩
  intro h
  have hem : G.height x = -1 ∨ G.height x = 1 := by
    have ht : (⟨x,h⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
      C.cover.symm ▸ mem_univ _
    rcases ht with ⟨v,hv⟩|⟨v,hv⟩
    · left
      rw [← show C.incoming.map v = x from congrArg Subtype.val hv,← G.ends.left.base,G.incoming]
      simp
    · right
      rw [← show C.outgoing.map v = x from congrArg Subtype.val hv,← G.ends.right.base,G.outgoing]
      simp
  obtain ⟨hl,hr⟩ := hx
  rcases hem with h|h <;> linarith


/-- Work in the prescribed coordinates of the given gluing. Take a slab
small enough for the rounded graph to become flat before the side seam. -/
theorem shortInput (G : Gluing a b C) :
    ∃ (z : block k q b) (P : HandleBlock.LocalModel C.W.smooth G.height (G.inside z) k q),
      z.val = 0 ∧ (∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w) ∧
      ∃ ε : ℝ, Input P ε (1/2) ∧ 4*ε^2 < b := by
  obtain ⟨z,hz,_,hu⟩ := G.critical
  obtain ⟨P,hp⟩ := blockLocalModel G z hz
  have := C.compact
  have hf := HandleBlock.scalarCont G.morse.1
  have hc : IsCompact (slab G.height (G.height (G.inside z) - 1/2)
      (G.height (G.inside z) + 1/2)) := (isClosed_Icc.preimage hf).isCompact
  have good := central_slab G z hz hu
  have margin : ∀ᶠ ε in 𝓝[>] (0:ℝ), 4*ε^2 < b := by
    have c : Continuous (fun ε : ℝ => 4*ε^2) := by fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds
      (c.continuousAt.eventually (isOpen_Iio.eventually_mem
        (by simpa using G.small.1.trans G.small.2)))
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), Input P ε (1/2) ∧ 4*ε^2 < b := by
    filter_upwards [self_mem_nhdsWithin,HandleBlock.eventuallyFits P,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      margin] with ε he hb hs hr
    change 0 < ε at he
    change ε < 1/2 at hs
    have fit : HandleBlock.region k q ε ⊆ P.e.target := by
      rintro w ⟨hw,hw'⟩
      apply hb <;> linarith
    have B := HandleBlock.blockData he fit hf
    have H := HandleBlock.shellData he B hf hs hc good
    have hi : Input P ε (1/2) :=
      ⟨a.dim,G.morse.1,he,hs,hc,good,B,H,HandleBlock.seamData he hb,
       HandleBlock.fieldData he B H G.morse.1 hs good⟩
    exact ⟨hi,hr⟩
  exact ⟨z,P,hz,hp,h.exists⟩

end BlockChart

namespace Rounded
open SmoothHandle
variable {ε r₀ s₀ : ℝ} (B : Profile r₀ s₀)

open private small control inv_move cont_move oldGraph diff_move sum_move low
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2

/-- Selection of the graph homeomorphism is relevant for the marking.
The profile interface by itself does not prescribe its action at the rim. -/
theorem balance (hs : 0 < s₀) (hr : s₀ < r₀) :
    ∃ P : Profile r₀ s₀, P.φ = B.φ ∧ ModelRadii.Balanced P := by
  let a : ℝ → ℝ := fun u => -|u|
  let b : ℝ → ℝ := fun u => -B.φ (-u)
  let c : ℝ → ℝ := fun u => a u + s₀/4
  have ha (u) : a u < c u := by unfold c;linarith
  have hb (u) : b u < c u := by
    have h := (B.bounds (-u)).1
    rw [abs_neg] at h
    unfold c a b;linarith
  have sm : small (s₀/2) c a b := by
    intro u
    obtain ⟨l,h,_,f⟩ := B.bounds (-u)
    rw [abs_neg] at l h f
    by_cases e : s₀/2/4 ≤ |u|
    · exact Or.inl (by simp [a,b,f e])
    · right
      unfold c a b
      exact ⟨lt_of_not_ge e,by linarith,by linarith,by linarith [abs_nonneg u]⟩
  have rev : small (s₀/2) c b a := by
    intro u
    rcases sm u with e|⟨i,j,k,l⟩
    · exact Or.inl e.symm
    exact Or.inr ⟨i,k,j,l⟩
  have ca : Continuous a := continuous_id.abs.neg
  have cb : Continuous b := (B.smooth.continuous.comp continuous_neg).neg
  have cc : Continuous c := ca.add continuous_const
  have fr := control (by linarith : s₀/2 < r₀) ha hb sm
  have bk := control (by linarith : s₀/2 < r₀) hb ha rev
  have old : angle r₀ = Corners.rounded a r₀ := oldGraph false r₀
  let E : angle r₀ ≃ₜ Corners.rounded b r₀ := {
    toFun p := ⟨_,(fr p.val (old ▸ p.property)).1⟩
    invFun p := ⟨_,old.symm ▸ (bk p.val p.property).1⟩
    left_inv p := Subtype.ext (inv_move ha hb p.val)
    right_inv p := Subtype.ext (inv_move hb ha p.val)
    continuous_toFun := by apply Continuous.subtype_mk; exact (cont_move cc ca cb ha).comp continuous_subtype_val
    continuous_invFun := by apply Continuous.subtype_mk; exact (cont_move cc cb ca hb).comp continuous_subtype_val }
  have fixed (p : angle r₀) (hp : p.val ∉ square (s₀/2)) : (E p).val = p.val :=
    ((fr p.val (old ▸ p.property)).2 hp).1
  refine ⟨{ B with change := E, fixed := fixed },rfl,fun p hp => ⟨diff_move c a b _,?_⟩⟩
  have h := sum_move c a b p.val
  let u := p.val.1 - p.val.2
  have e : p.val.1 + p.val.2 = a u := hp
  rw [e,low _ _ (ha u).le,div_mul_cancel₀ _ (sub_pos.mpr (ha u)).ne',
    sub_sub_cancel] at h
  exact h

variable {z : block k q b} {G : QuadraticData.Gluing a b C}
  {P : HandleBlock.LocalModel C.W.smooth G.height (G.inside z) k q}

theorem balancedCut (I : Input P ε (1/2)) :
    ∃ K : Cut P ε, K.s < 1/2 - ε ∧ ModelRadii.Balanced K.graph := by
  obtain ⟨K,hK⟩ := cutExists I
  obtain ⟨B,h,hb⟩ := balance K.graph K.pos K.small
  have eq : psi P ε B.φ = psi P ε K.graph.φ := by rw [h]
  refine ⟨{ K with graph := B, inside := ?_ },hK,hb⟩
  intro x hx
  rw [eq];exact K.inside x hx

-- Use the same scalar function as the synchronized boundary parametrizations.
open private graph graphPos from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SModelRadii

theorem signedSmooth : ContDiff ℝ ∞ (graph B ε) := by
  unfold graph
  exact (contDiff_const.add contDiff_id).mul
    (contDiff_const.add (((B.smooth.comp contDiff_neg).add contDiff_id).div_const _))

theorem signedDerivative (he : 0 < ε) (hs : s₀ < ε/4) (t : ℝ) :
    0 < deriv (graph B ε) t := by
  by_cases h : -(ε+ε/4) < t
  · exact graphPos B he (by linarith)
  have heq : graph B ε =ᶠ[𝓝 t] fun u => (ε+ε/4+u)*(ε/4) := by
    have hu : t < -(s₀/2/4) ∧ t < 0 := by constructor <;> linarith
    filter_upwards [isOpen_Iio.eventually_mem hu.1,isOpen_Iio.eventually_mem hu.2] with u h₁ h₂
    simp only [mem_Iio] at h₁ h₂
    rw [graph,(B.bounds _).2.2.2 (by linarith [le_abs_self (-u)]),
      abs_of_nonneg (by linarith : 0 ≤ -u)]
    ring
  rw [heq.deriv_eq,(((hasDerivAt_id' t).const_add (ε+ε/4)).mul_const (ε/4)).deriv]
  positivity

theorem signedOnto (he : 0 < ε) (hs : s₀ < ε/4) :
    Function.Surjective (graph B ε) := by
  intro r
  let v := |r| / (ε/4) + (ε+ε/4)
  have h : 0 < |r| / (ε/4) + ε := by positivity
  have hn : 0 ≤ |r| / (ε/4) := by positivity
  have hv : 0 < v := by unfold v;linarith
  have hv' : s₀/2/4 ≤ v := by unfold v;linarith
  have heq : (ε+ε/4 + -v)*(ε/4) = -|r| := by
    unfold v
    rw [show ε+ε/4 + -(|r| / (ε/4) + (ε+ε/4)) = -(|r| / (ε/4)) by ring,
      neg_mul,div_mul_cancel₀ _ (by positivity)]
  have lo : graph B ε (-v) ≤ r := by
    rw [graph,neg_neg,(B.bounds v).2.2.2 (hv'.trans (le_abs_self _)),abs_of_pos hv,
      add_neg_cancel,zero_div,add_zero,heq]
    exact neg_abs_le _
  have hi : r ≤ graph B ε v := by
    have ea : |r| = (v - (ε+ε/4))*(ε/4) := by linarith
    rw [graph]
    refine (le_abs_self r).trans (ea.le.trans ?_)
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    linarith [(B.bounds (-v)).1,abs_nonneg (-v)]
  obtain ⟨u,_,e⟩ := intermediate_value_Icc (show -v ≤ v by linarith)
    (signedSmooth B (ε := ε)).continuous.continuousOn (show r ∈ Icc _ _ from ⟨lo,hi⟩)
  exact ⟨u,e⟩

def signedInverse (ε : ℝ) := Function.invFun (graph B ε)

theorem inverse_signed (he : 0 < ε) (hs : s₀ < ε/4) (t : ℝ) :
    signedInverse B ε (graph B ε t) = t :=
  Function.leftInverse_invFun (strictMono_of_deriv_pos (signedDerivative B he hs)).injective t

theorem signed_inverse (he : 0 < ε) (hs : s₀ < ε/4) (v : ℝ) :
    graph B ε (signedInverse B ε v) = v :=
  Function.rightInverse_invFun (signedOnto B he hs) v

theorem inverseSmooth (he : 0 < ε) (hs : s₀ < ε/4) :
    ContDiff ℝ ∞ (signedInverse B ε) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨t,rfl⟩ := signedOnto B he hs y
  let f := graph B ε
  have hn : deriv f t ≠ 0 := (signedDerivative B he hs t).ne'
  let A : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x => x * deriv f t
      invFun := fun x => x / deriv f t
      left_inv := fun x => mul_div_cancel_right₀ _ hn
      right_inv := fun x => div_mul_cancel₀ _ hn
      map_add' := fun x y => add_mul _ _ _
      map_smul' := fun x y => mul_assoc _ _ _ }
  have h : ContDiffAt ℝ ∞ f t := (signedSmooth B).contDiffAt
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : HasFDerivAt f (A : ℝ →L[ℝ] ℝ) t := by
    convert ((signedSmooth B (ε := ε)).differentiable h0 t).hasDerivAt.hasFDerivAt using 1
    ext
    rfl
  let e := h.toOpenPartialHomeomorph f hd h0
  have hp : f t ∈ e.target := h.image_mem_toOpenPartialHomeomorph_target hd h0
  apply (h.to_localInverse hd h0).congr_of_eventuallyEq
  filter_upwards [e.open_target.eventually_mem hp] with z hz
  exact (strictMono_of_deriv_pos (signedDerivative B he hs)).injective
    ((signed_inverse B he hs z).trans (e.right_inv hz).symm)

/-- Height of the rounded boundary in terms of the first integral. -/
def graphHeight (ε r : ℝ) :=
  let t := signedInverse B ε r
  (-ε) + (B.φ (-t) - t)/2

theorem graphSmooth (he : 0 < ε) (hs : s₀ < ε/4) :
    ContDiff ℝ ∞ (graphHeight B ε) :=
  contDiff_const.add (((B.smooth.comp (inverseSmooth B he hs).neg).sub
    (inverseSmooth B he hs)).div_const _)

theorem smallProduct (he : 0 < ε) (hp : 0 < s₀) (hs : s₀ < ε/4) :
    graph B ε (s₀/2/4) < 4*ε^2 := by
  let t := s₀/2/4
  have ht : 0 < t := by unfold t;positivity
  have e : B.φ (-t) = t := by
    rw [(B.bounds _).2.2.2 (by rw [abs_neg,abs_of_pos ht]),abs_neg,abs_of_pos ht]
  change (ε+ε/4+t)*(ε/4+(B.φ (-t)+t)/2) < _
  rw [e,show 4*ε^2 = (2*ε)*(2*ε) by ring]
  unfold t
  apply lt_trans (b := (2*ε)*(ε/4+(s₀/2/4+s₀/2/4)/2))
  · exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  · exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem graphOuter (he : 0 < ε) (hs : s₀ < ε/4) {r : ℝ}
    (hr : graph B ε (s₀/2/4) ≤ r) (hp : 0 < s₀) :
    graphHeight B ε r = -ε := by
  have ht := (strictMono_of_deriv_pos (signedDerivative B he hs)).le_iff_le.mp
    (hr.trans_eq (signed_inverse B he hs r).symm)
  have hn : 0 < signedInverse B ε r := by linarith
  have ha : |-(signedInverse B ε r)| = signedInverse B ε r := by
    rw [abs_neg,abs_of_pos hn]
  simp only [graphHeight,(B.bounds _).2.2.2 (ht.trans_eq ha.symm),ha,sub_self,zero_div,add_zero]

theorem graphTest (he : 0 < ε) (hs : s₀ < ε/4) (z : QuadraticData.Plane k q) :
    let n := HandleBlock.normals ε z
    (f z ≤ graphHeight B ε (r z) ↔ n.1 + n.2 ≤ B.φ (n.1-n.2)) ∧
    (graphHeight B ε (r z) ≤ f z ↔ B.φ (n.1-n.2) ≤ n.1+n.2) := by
  let X := ‖z.1‖^2
  let Y := ‖z.2‖^2
  let A := ε + ε/4
  let t := signedInverse B ε (r z)
  let V := ε/4 + (B.φ (-t) + t)/2
  have pos : 0 < V := by unfold V; linarith [(B.bounds (-t)).1,le_abs_self (-t)]
  have eq : (A+t)*V = X*Y := signed_inverse B he hs (r z)
  have hX : 0 ≤ X := sq_nonneg _
  have hY : 0 ≤ Y := sq_nonneg _
  have e : graphHeight B ε (r z) = V - (A+t) := by
    change -ε + (B.φ (-t) - t)/2 = _
    unfold V A
    ring
  have m := strictMono_of_deriv_pos (signedDerivative B he hs)
  have hr : graph B ε (X-A) = X * (ε/4 + (B.φ (A-X) + (X-A))/2) := by
    rw [graph,neg_sub,add_sub_cancel]
  have ht : graph B ε t = X * Y := signed_inverse B he hs (r z)
  dsimp only [HandleBlock.normals,f]
  rw [e,show ε - ‖z.1‖^2 + ‖z.2‖^2 - (‖z.2‖^2 - ε/4) = A-X by unfold A X;ring]
  change (Y-X ≤ V-(A+t) ↔ ε-X+Y+(Y-ε/4) ≤ B.φ (A-X)) ∧
    (V-(A+t) ≤ Y-X ↔ B.φ (A-X) ≤ ε-X+Y+(Y-ε/4))
  have ha : A = ε+ε/4 := rfl
  rcases lt_trichotomy (X-A) t with h|h|h
  · have hlt := m h
    rw [hr,ht] at hlt
    have hl := lt_of_mul_lt_mul_left hlt hX
    have hv : V < Y := by
      by_contra! hh
      exact (mul_lt_mul_of_pos_right (by linarith : X < A+t) pos).not_ge
        (eq.le.trans (mul_le_mul_of_nonneg_left hh hX))
    constructor <;> constructor <;> intro <;> linarith
  · have hV : V = ε/4 + (B.φ (A-X)+(X-A))/2 := by unfold V;rw [← h,neg_sub]
    constructor <;> constructor <;> intro <;> linarith
  · have hlt := m h
    rw [hr,ht] at hlt
    have hl := lt_of_mul_lt_mul_left hlt hX
    have hv : Y < V := by
      by_contra! hh
      exact (mul_lt_mul_of_pos_right (by linarith : A+t < X) pos).not_ge
        ((mul_le_mul_of_nonneg_left hh hX).trans eq.ge)
    constructor <;> constructor <;> intro <;> linarith

variable {z : block k q b} {G : QuadraticData.Gluing a b C}
  {P : HandleBlock.LocalModel C.W.smooth G.height (G.inside z) k q}
  {K : Cut P ε}

/-- In the given block, the entire rounded subdomain is a subgraph along
the normalized trajectories. This also covers points outside the chart. -/
theorem graphBlock (I : Input P ε (1/2)) (K : Cut P ε) (hz : z.val = 0)
    (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (v : block k q b) :
    G.inside v ∈ K.Y ↔ f v.val ≤ graphHeight K.graph ε (r v.val) := by
  have h0 : G.height (G.inside z) = 0 := by rw [G.onBlock,hz];simp [f]
  have get (h : G.inside v ∈ P.e.source) : P.e (G.inside v) = v.val := by
    obtain ⟨w,hw,ew⟩ := hp _ (P.e.map_source h)
    rw [P.e.left_inv h] at ew
    rw [← hw,G.innerEmb.injective ew]
  have back (h : v.val ∈ P.e.target) : G.inside v = P.e.symm v.val := by
    obtain ⟨w,hw,ew⟩ := hp _ h
    rw [(Subtype.ext hw : w = v)] at ew
    exact ew
  let n := HandleBlock.normals ε v.val
  have h1 : n.1 = ε + f v.val := by unfold n HandleBlock.normals f;dsimp;ring
  have h2 : n.2 = ‖v.val.2‖^2 - ε/4 := rfl
  rw [(graphTest K.graph I.pos (K.small.trans K.thin) v.val).1]
  change _ ↔ n.1 + n.2 ≤ K.graph.φ (n.1-n.2)
  by_cases hv : n ∈ square K.r
  · have ev := back (K.fits _ hv)
    have hm : G.inside v ∈ P.e.source := ev.symm ▸ P.e.map_target (K.fits _ hv)
    have hzone : G.inside v ∈ zone P ε K.r := ⟨hm,by rw [get hm];exact hv⟩
    rw [(K.inside _ hzone).1,psi,get hm,sub_nonpos]
  have ho : G.inside v ∉ zone P ε K.s := by
    rintro ⟨hm,hs⟩
    rw [get hm] at hs
    exact hv ⟨hs.1.trans K.small,hs.2.trans K.small⟩
  rw [(K.outside _ ho).1]
  obtain ⟨lo,hi,_,eq⟩ := K.graph.bounds (n.1-n.2)
  constructor
  · rintro (h|h)
    · change G.height (G.inside v) ≤ G.height (G.inside z) - ε at h
      rw [G.onBlock,h0] at h
      linarith [neg_le_abs (n.1-n.2)]
    · rw [I.block.image] at h
      obtain ⟨w,hw,ew⟩ := h
      obtain ⟨w',hw',ew'⟩ := hp _ (I.block.fits hw)
      have e := G.innerEmb.injective (ew'.trans ew)
      have he : v.val = w := by rw [← e,hw']
      have h : ‖v.val.2‖^2 ≤ ε/4 := he.symm ▸ hw.1
      linarith [le_abs_self (n.1-n.2)]
  · intro h
    by_cases h₁ : n.1 ≤ 0
    · left
      change G.height (G.inside v) ≤ G.height (G.inside z) - ε
      rw [G.onBlock,h0]
      linarith
    by_cases h₂ : n.2 ≤ 0
    · right
      have hm : v.val ∈ HandleBlock.region k q ε := by
        refine ⟨by linarith,?_⟩
        unfold f at h1
        linarith
      rw [I.block.image]
      exact ⟨_,hm,(back (I.block.fits hm)).symm⟩
    by_cases ht : K.s/2/4 ≤ |n.1-n.2|
    · rw [eq ht] at h
      rcases le_total n.1 n.2 with e|e
      · rw [abs_of_nonpos (by linarith)] at h;linarith
      · rw [abs_of_nonneg (by linarith)] at h;linarith
    exact (hv (show |n.1| < K.r ∧ |n.2| < K.r by
      rw [abs_of_pos (by linarith : 0 < n.1),abs_of_pos (by linarith : 0 < n.2)]
      constructor <;> linarith [K.pos,K.small])).elim

theorem graphCylinder (I : Input P ε (1/2)) (K : Cut P ε) (hz : z.val = 0)
    (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (hb : graph K.graph ε (K.s/2/4) ≤ b)
    (p : complement a × Time) : G.outside p ∈ K.Y ↔ p.2.val ≤ -ε := by
  by_cases h : G.outside p ∈ range G.inside
  · obtain ⟨v,e⟩ := h
    obtain ⟨u,hu,_⟩ := (G.meet v p).mp e
    have ht : f v.val = p.2.val := by rw [← G.onBlock,e,G.onCylinder]
    have hr : r v.val = b := (congrArg r hu).trans
      (congrArg (fun t => t.2.2) (coords_recover u p.2.val b (G.small.1.trans G.small.2)))
    rw [← e,graphBlock I K hz hp,ht,hr,
      graphOuter K.graph I.pos (K.small.trans K.thin) hb K.pos]
  have hout : G.outside p ∉ P.e.source := by
    intro hm
    obtain ⟨v,_,ev⟩ := hp _ (P.e.map_source hm)
    exact h ⟨v,ev.trans (P.e.left_inv hm)⟩
  have off : G.outside p ∉ zone P ε K.s := fun h => hout h.1
  rw [(K.outside _ off).1,HandleBlock.unionSet,mem_union,I.block.image]
  have ha : G.outside p ∉ P.e.symm '' HandleBlock.region k q ε := by
    rintro ⟨v,hv,ev⟩
    exact hout (ev ▸ P.e.map_target (I.block.fits hv))
  rw [or_iff_left ha]
  change G.height (G.outside p) ≤ G.height (G.inside z) - ε ↔ _
  rw [G.onCylinder,G.onBlock,hz]
  simp [f]

/-- The positive axis hits the free face at squared radius ε/4. -/
theorem graphZero (he : 0 < ε) (hs : s₀ < ε/4) : graphHeight B ε 0 = ε/4 := by
  have eq : graph B ε (-(ε+ε/4)) = 0 := by simp [graph]
  have inv : signedInverse B ε 0 = -(ε+ε/4) := by
    rw [← eq,inverse_signed B he hs]
  simp only [graphHeight,inv,neg_neg]
  rw [(B.bounds _).2.2.2 (by linarith [le_abs_self (ε+ε/4)]),abs_of_pos (by positivity)]
  ring

theorem graphBounds (he : 0 < ε) (hε : ε < 1/2) (hs : s₀ < ε/4) {v : ℝ} (hv : 0 ≤ v) :
    graphHeight B ε v ∈ Icc (-ε) 1 := by
  let t := signedInverse B ε v
  have h : -(ε+ε/4) ≤ t := by
    apply (strictMono_of_deriv_pos (signedDerivative B he hs)).le_iff_le.mp
    rw [show graph B ε t = v from signed_inverse B he hs v]
    simpa [graph] using hv
  have lo := (B.bounds (-t)).1
  have hi := (B.bounds (-t)).2.1
  change -ε ≤ -ε + (B.φ (-t) - t)/2 ∧ -ε + (B.φ (-t) - t)/2 ≤ 1
  refine ⟨by linarith [neg_le_abs (-t)],?_⟩
  rcases le_total 0 (-t) with ht | ht
  · rw [abs_of_nonneg ht] at hi
    linarith
  · rw [abs_of_nonpos ht] at hi
    linarith

/-- The orbit absorption sends each projected point to its specified end.
The equality of normals supplies both inequalities in the height test. -/
theorem absorb (G : Gluing a b C) (hk : 0 < k) (hq : 0 < q)
    {z : block k q b} (hz : z.val = 0)
    {P : HandleBlock.LocalModel C.W.smooth G.height (G.inside z) k q}
    (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (I : Input P ε (1/2)) (hm : 4*ε^2 < b) (K : Cut P ε) (D : Stages P ε K) :
    ∃ e : D.W.body.X ≃ₜ C.W.X,
      (∀ w, matchesAt (charts D.W.body.smooth) (charts C.W.smooth) e w) ∧
      (∀ w, G.height (D.W.i w) = -1 → e w = D.W.i w) ∧
      ∀ w m, ModelCorner.Projects G ε K.graph (D.W.i w) m → e w = C.outgoing.map m := by
  have hs := K.small.trans K.thin
  have ht := (smallProduct K.graph I.pos K.pos hs).trans hm
  obtain ⟨e,sm,base,inside,outside⟩ := ModelOrbits.absorbGraph G hk hq I.pos I.small
    (graphHeight K.graph ε) (graphSmooth K.graph I.pos hs)
    (fun _ h => graphBounds K.graph I.pos I.small hs h.1)
    (graphZero K.graph I.pos hs)
    ⟨_,ht,fun _ h => graphOuter K.graph I.pos hs h K.pos⟩
    D.W.body D.W.i D.W.emb D.W.induced
    (fun v => by rw [D.W.image]; exact graphBlock I K hz hp v)
    (fun x t => by rw [D.W.image]; exact graphCylinder I K hz hp ht.le (x,t))
  refine ⟨e,sm,base,?_⟩
  rintro w m (⟨v,v',hw,hm,hv,hn⟩ | ⟨x,t,ht,hw,hm⟩)
  · have test := graphTest K.graph I.pos hs v.val
    obtain ⟨v₁,h₁,h₂⟩ := inside w v hw
      (le_antisymm (test.1.mpr hn.le) (test.2.mpr hn.ge))
    exact h₁.trans ((congrArg G.inside (Subtype.ext (h₂.trans hv.symm))).trans hm.symm)
  · exact (outside w x t hw ht).trans hm.symm

end Rounded

section Transfer
variable {n : ℕ} {W Y Z : Body.{u} n} {foot : Wall k q → W.X}

/-- Transport a rounded attachment along a smooth change of the entire target.
In particular, transport the actual rounding chart, including its support. -/
theorem moveAttachment (A : Attachment W Y foot) (e : Y.X ≃ₜ Z.X)
    (hs : ∀ y, matchesAt (charts Y.smooth) (charts Z.smooth) e y) :
    ∃ B : Attachment W Z foot, B.old = e ∘ A.old ∧ B.block = e ∘ A.block ∧
      ∀ y, e y ∈ B.rounding.zone ↔ y ∈ A.rounding.zone := by
  let P : Pushout W Z foot := {
    old := e ∘ A.old
    block := e ∘ A.block
    oldEmb := e.isEmbedding.comp A.oldEmb
    blockEmb := e.isEmbedding.comp A.blockEmb
    meet := fun x p => e.injective.eq_iff.trans (A.meet x p)
    quotientMap := by
      rw [show Sum.elim (e ∘ A.old) (e ∘ A.block) = e ∘ Sum.elim A.old A.block by
        funext v; cases v <;> rfl]
      exact e.isQuotientMap.comp A.quotientMap }
  let R := A.rounding
  let T : Rounding P := {
    radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    graph := R.graph
    smooth := R.smooth
    domain := R.domain
    shape := R.shape
    change := R.change
    fixed := R.fixed
    chart := e ∘ R.chart
    product := ⟨e.isOpenEmbedding.comp R.product.1,fun p n s g x hx =>
      (R.product.2 p n s g x hx).trans (hs _ n s (R.chart ∘ g) x rfl)⟩
    left := R.left
    right := R.right
    leftProduct := R.leftProduct
    rightProduct := R.rightProduct
    leftFace := R.leftFace
    rightWall := R.rightWall
    rightFree := R.rightFree
    center := R.center
    oldChart := fun p => congrArg e (R.oldChart p)
    blockChart := fun p => congrArg e (R.blockChart p) }
  have zone (y : Y.X) : e y ∈ T.zone ↔ y ∈ R.zone := by
    constructor
    · rintro ⟨p,hp,he⟩
      exact ⟨p,hp,e.injective he⟩
    · rintro ⟨p,hp,he⟩
      exact ⟨p,hp,congrArg e he⟩
  refine ⟨⟨P,A.foot,T,?_,?_,?_⟩,rfl,rfl,zone⟩
  · intro p h h' n s g x hx
    exact (A.original p (mt (zone _).mpr h) h' n s g x hx).trans (hs _ n s (A.old ∘ g) x rfl)
  · intro p h h' n s g x hx
    exact (A.added p (mt (zone _).mpr h) h' n s g x hx).trans (hs _ n s (A.block ∘ g) x rfl)
  · intro p h
    obtain ⟨U,r,ho,hp,hr,hu,j,l,i,hj,hl,hi,hb,hg⟩ := A.glue p (mt (zone _).mpr h)
    refine ⟨U,r,ho,hp,hr,hu,e ∘ j,l,i,⟨e.isOpenEmbedding.comp hj.1,?_⟩,hl,hi,hb,?_⟩
    · intro v n s g x hx
      exact (hj.2 v n s g x hx).trans (hs _ n s (j ∘ g) x rfl)
    · intro v t ht
      exact ⟨congrArg e (hg v t ht).1,fun s h => congrArg e ((hg v t ht).2 s h)⟩

end Transfer

theorem cylinderBoundary {W : Body.{u} (d+1)} {j : L.X × unitInterval → W.X}
    (hj : initialProduct L W j)
    {α : ModelKind} (S : Manifold (d+1) α (L.X × unitInterval))
    (hs : ∀ n (s : Set (ModelData.Euclidean n)) (f : s → L.X × unitInterval) (x : s),
      pair (charts L.smooth) (ambient Subtype.val) s f x ↔ charts S s f x)
    (hb : boundary S = range (fun x => (x,(0:unitInterval))) ∪ range (fun x => (x,1))) :
    boundary W.smooth = range (fun x => j (x,0)) ∪ range (fun x => j (x,1)) := by
  let e := Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective j
    ⟨hj.1.1.injective,hj.2⟩) hj.1.1.continuous hj.1.1.isOpenMap
  have sm : ∀ x, matchesAt (charts S) (charts W.smooth) e x :=
    fun _ n s f x _ => (hs n s f x).symm.trans (hj.1.2 _ n s f x rfl)
  have inv : ∀ x, matchesAt (charts W.smooth) (charts S) e.symm x := by
    intro _ n s f x _
    have h := (sm _ n s (e.symm ∘ f) x rfl).symm
    rwa [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at h
  have h₁ := DGlue.smoothOfMatches e.continuous sm
  have h₂ := DGlue.smoothOfMatches e.symm.continuous inv
  ext y
  obtain ⟨p,rfl⟩ := hj.2 y
  have he : j p ∈ boundary W.smooth ↔ p ∈ boundary S :=
    diffeomorph_boundary_iff S W.smooth ⟨e.toEquiv,h₁,h₂⟩ p
  rw [he,hb]
  simp only [mem_union,mem_range,hj.1.1.injective.eq_iff]

/-- The chart used for the top of a product can be taken from the standard
cylinder. Reflecting time gives the other boundary parametrization. -/
theorem productTop {W : Body.{u} (d+1)} {j : L.X × unitInterval → W.X}
    (hj : initialProduct L W j) : ∃ F : Face W L, ∀ x, F.map x = j (x,1) := by
  obtain ⟨P⟩ := TraceCharts.productCylinder L
  have bd := cylinderBoundary hj P.S (fun _ => P.product) P.bd
  have param (g : L.X × unitInterval → W.X) (hg : initialProduct L W g) :
      C3_1.Param L.smooth W.smooth (fun x => g (x,1)) := by
    have sm : ∀ x, matchesAt (charts P.S) (charts W.smooth) g x :=
      fun _ n s f x _ => (P.product s f x).symm.trans (hg.1.2 _ n s f x rfl)
    have e := DGlue.embeddingOfMatches hg.1.1.isEmbedding
      (DGlue.smoothOfMatches hg.1.1.continuous sm) sm
    have h := (C3_1.faceParam P.top).comp (C3_1.paramEmb e)
    rw [P.level] at h
    exact h
  let R : L.X × unitInterval ≃ₜ L.X × unitInterval :=
    (Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph
  have hr : initialProduct L W (j ∘ R) := by
    refine ⟨⟨hj.1.1.comp R.isOpenEmbedding,?_⟩,hj.2.comp R.surjective⟩
    intro _ n s g x _
    refine Iff.trans ?_ (hj.1.2 _ n s (R ∘ g) x rfl)
    apply and_congr Iff.rfl
    have rev (v : s → unitInterval) (h : ambient Subtype.val s v x) :
        ambient Subtype.val s (unitInterval.symm ∘ v) x :=
      (show Germ (fun y => (v y).val) x from h).map
        (G := fun t : ℝ => 1-t) (by fun_prop)
    exact ⟨rev _,fun h => by
      simpa only [Function.comp_def,unitInterval.symm_symm]
        using rev (unitInterval.symm ∘ Prod.snd ∘ g) h⟩
  have h0 := param _ hr
  rw [show (fun x => (j ∘ R) (x,1)) = (fun x => j (x,0)) by
    funext x; change j (x,unitInterval.symm 1) = _; simp] at h0
  obtain ⟨_,T,_,ht,_⟩ := C3_1.makeEnds (A := L) (B := L) W _ _ h0 (param j hj)
    (fun _ _ h => zero_ne_one (congrArg Prod.snd (hj.1.1.injective h))) bd
  exact ⟨T,congrFun ht⟩

/-- Partial presentation with the actual attachment and the bottom fixed.
The remaining marking is measured on the given outgoing manifold. -/
structure Presentation (a : Framing L k q) (C : Cobordism L M) where
  W : Body.{u} (d+1)
  j : L.X × unitInterval → W.X
  product : initialProduct L W j
  top : Face W L
  level : ∀ x, top.map x = j (x,1)
  A : Attachment W C.W (top.map ∘ a.a)
  base : ∀ x, A.old (j (x,0)) = C.incoming.map x
namespace Presentation
/-- Measure the discrepancy between the actual rounded end and the
prescribed marking by one homeomorphism of the outgoing manifold. -/
def Marks (P : Presentation a C) (R : Replacement a M) (g : M.X ≃ₜ M.X) : Prop :=
  (∀ x, C.outgoing.map (g (R.keep x)) = P.A.old (P.top.map x.val)) ∧
  ∀ p, C.outgoing.map (g (R.insert p)) = P.A.block (free p)

/-- A simultaneous smooth correction on the two marked pieces may be
performed in the outgoing collar without changing the bottom. -/
theorem correct (P : Presentation a C) (R : Replacement a M) (c : Collared C)
    {g : M.X ≃ₜ M.X} (hg : P.Marks R g)
    {H : unitInterval × M.X → M.X} (hH : IsAmbientIsotopy M.smooth H)
    (fix : ∀ y, H (1,g y) = y) :
    ∃ V : Trace a C, V.step.endMap = R := by
  let := C.compact
  obtain ⟨F,χ,r,δ,hχ,hδ,_,hr,h1,h0,hj,hout,hfix⟩ := CollarLift.lift c hH
  obtain ⟨E,hE,hp⟩ := CollarLift.lift_homeo (W := C.W) c.right.product hH hχ F hj
    (CollarLift.off_collar c hH hr h0 hj hout)
  have ht (y) : E (C.outgoing.map (g y)) = C.outgoing.map y := by
    have h := hj (g y) ⟨0,le_rfl,c.right.pos⟩
    rw [c.right.base,show χ (0:ℝ) = 1 from h1 0 hδ.le,c.right.base,fix] at h
    rw [hE]; exact h
  obtain ⟨A,ho,hb,_⟩ := moveAttachment (Z := C.W) P.A E hp
  have lo (x) : C.outgoing.map (R.keep x) = A.old (P.top.map x.val) := by
    rw [ho,Function.comp_apply,← hg.1,ht]
  have up (p) : C.outgoing.map (R.insert p) = A.block (free p) := by
    rw [hb,Function.comp_apply,← hg.2,ht]
  refine ⟨⟨c,P.W,P.j,P.product,P.top,P.level,⟨A,R,lo,up⟩,?_⟩,rfl⟩
  intro x
  obtain ⟨ε,hε,hx⟩ := hfix
  have h := hx x ⟨0,le_rfl,c.left.pos⟩ hε
  rw [c.left.base] at h
  change A.old _ = _
  rw [ho,Function.comp_apply,P.base,hE]
  exact h

end Presentation

/-- The correction acts on the entire outgoing manifold. In particular
it also handles points on the common rim of the two marked pieces. -/
theorem positive (corner : ModelCorner.markedCornerType.{u}) (G : Gluing a b C)
    (hk : 0 < k) (hq : 0 < q) :
    ∃ V : Trace a C, V.step.endMap = G.replacement := by
  obtain ⟨z,P,hz,hp,ε,I,hm⟩ := shortInput G
  obtain ⟨K₀,hs,hb⟩ := Rounded.balancedCut I
  obtain ⟨K,D,H,j,g,J,hj,hJ,hg,foot,base,kept,inserted⟩ :=
    corner G hk hq z hz P hp I hm K₀ hs hb
  obtain ⟨e,sm,fix,proj⟩ := Rounded.absorb G hk hq hz hp I hm K D
  obtain ⟨T,level⟩ := productTop (W := D.A.body) hj
  have eq : T.map ∘ a.a = H.foot := funext fun p => (level _).trans (foot p)
  have move : ∃ A : Attachment D.A.body C.W (T.map ∘ a.a),
      A.old = e ∘ H.step.old ∧ A.block = e ∘ H.step.block := by
    rw [eq]
    obtain ⟨A,old,new,_⟩ := moveAttachment (Z := C.W) H.step e sm
    exact ⟨A,old,new⟩
  obtain ⟨A,old,new⟩ := move
  have bottom (x) : A.old (j (x,0)) = C.incoming.map x := by
    rw [old,Function.comp_apply,fix,base]
    rw [base,← G.ends.left.base,G.incoming]
    simp
  let Q : Presentation a C := ⟨D.A.body,j,hj,T,level,A,bottom⟩
  apply Q.correct G.replacement G.ends (g := g) _ hJ hg
  constructor
  · intro x
    change _ = A.old (T.map x.val)
    rw [level,old]
    exact (proj _ _ (kept x)).symm
  · intro p
    change _ = A.block (free p)
    rw [new]
    exact (proj _ _ (inserted p)).symm

open private lowerClock lowerClockPlots levelBase from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SModelOrbits

section Birth
variable {a₀ : Framing L 0 q}

private def birthBlock (q : ℕ) (hb : 0 < b) : Handle 0 q ≃ₜ block 0 q b where
  toFun p := ⟨(p.1.val,p.2.val),by
    have h := p.2.property
    simp only [block,mem_ofPred_eq,f,r,Subsingleton.elim p.1.val 0,norm_zero,
      mem_Icc]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> nlinarith [norm_nonneg p.2.val]⟩
  invFun z := (⟨z.val.1,by simp [Subsingleton.elim z.val.1 0]⟩,
    ⟨z.val.2,by
      have h := z.property.1.2
      simp only [f,Subsingleton.elim z.val.1 0,norm_zero] at h
      nlinarith⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def allOutside (a₀ : Framing L 0 q) : L.X ≃ₜ complement a₀ where
  toFun x := ⟨x,Set.eq_univ_iff_forall.mp (endpoints.1 a₀).1 x⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_subtype_val

/-- In a birth the actual block itself is the new disk and no rounding
intersects either summand. The two end parametrizations are exact. -/
theorem birth (G : Gluing a₀ b C) :
    ∃ V : Trace a₀ C, V.step.endMap.keep = G.replacement.keep ∧
      V.step.endMap.insert = G.replacement.insert := by
  -- Obtain a model of the initial cylinder with its framed top and
  -- an empty-rim rounding. Neither of its original summand maps is used.
  obtain ⟨_,D,T,_⟩ := JointTopology.Surgery.trace a₀
  let P : Presentation a₀ D :=
    ⟨T.cylinder,T.parametrization,T.product,T.top,T.level,T.step.glue,T.bottom⟩
  let := (endpoints.1 a₀).2
  let h : (-1:ℝ) < 1 := by norm_num
  let t : unitInterval ≃ₜ Time := (lowerClock (-1) h).trans (Homeomorph.setCongr (by simp [Time]))
  let e := Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective P.j
    ⟨P.product.1.1.injective,P.product.2⟩) P.product.1.1.continuous P.product.1.1.isOpenMap
  let i := e.symm.trans ((allOutside a₀).prodCongr t)
  let j := birthBlock q (G.small.1.trans G.small.2)
  let Q : Pushout P.W C.W (P.top.map ∘ a₀.a) := {
    old := G.outside ∘ i
    block := G.inside ∘ j
    oldEmb := G.outerEmb.comp i.isEmbedding
    blockEmb := G.innerEmb.comp j.isEmbedding
    meet := by
      intro x p
      constructor
      · intro he
        obtain ⟨u,_⟩ := (G.meet _ _).mp he.symm
        exact isEmptyElim u
      · rintro ⟨z,_⟩
        have hv := z.1.property
        simp [Subsingleton.elim z.1.val 0] at hv
    quotientMap := by
      let F := (i.sumCongr j).trans (Homeomorph.sumComm _ _)
      rw [show Sum.elim (G.outside ∘ i) (G.inside ∘ j) =
        Sum.elim G.inside G.outside ∘ F by funext v;cases v <;> rfl]
      exact G.quotient.comp F.isQuotientMap }
  let R := P.A.rounding
  let R₀ : Rounding Q := {
    radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    graph := R.graph
    smooth := R.smooth
    domain := R.domain
    shape := R.shape
    change := R.change
    fixed := R.fixed
    chart := fun p => isEmptyElim p.1
    product := ⟨IsOpenEmbedding.of_isEmpty _,fun p => isEmptyElim p.1⟩
    left := R.left
    right := R.right
    leftProduct := R.leftProduct
    rightProduct := R.rightProduct
    leftFace := R.leftFace
    rightWall := R.rightWall
    rightFree := R.rightFree
    center := R.center
    oldChart := fun p => isEmptyElim p.1
    blockChart := fun p => isEmptyElim p.1 }
  have sm (x) : matchesAt (charts P.W.smooth) (charts C.W.smooth) Q.old x := by
    intro n s g y _
    refine Iff.trans ?_ (G.outerSmooth _ n s (i ∘ g) y rfl)
    have hp := P.product.1.2 _ n s (e.symm ∘ g) y rfl
    change _ ↔ charts P.W.smooth s (e ∘ (e.symm ∘ g)) y at hp
    rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at hp
    exact hp.symm.trans (and_congr Iff.rfl (lowerClockPlots (-1) h (Prod.snd ∘ e.symm ∘ g) y))
  have empty (z : Wall 0 q) : False := by
    have hv := z.1.property
    simp [Subsingleton.elim z.1.val 0] at hv
  let A : Attachment P.W C.W (P.top.map ∘ a₀.a) :=
    ⟨Q,P.A.foot,R₀,fun x _ _ => sm x,
      fun p _ _ n s g x _ => G.innerSmooth _ n s (j ∘ g) x rfl,
      fun z => (empty z).elim⟩
  have old (x u) : A.old (P.j (x,u)) = G.outside (allOutside a₀ x,t u) := by
    change G.outside (((allOutside a₀).prodCongr t) (e.symm (e (x,u)))) = _
    rw [e.symm_apply_apply];rfl
  have keep (x : complement a₀) : C.outgoing.map (G.replacement.keep x) =
      A.old (P.top.map x.val) := by
    rw [P.level,old,show t 1 = finish from Subtype.ext (by
      change (-1:ℝ)+(1- -1)*1 = 1;norm_num)]
    exact (G.right x).symm
  have ins (p : Wall q 0) : C.outgoing.map (G.replacement.insert p) =
      A.block (free p) := by
    obtain ⟨z,hz,hx⟩ := G.high p
    rw [← hx]
    apply congrArg G.inside
    apply Subtype.ext
    rw [hz]
    change (bottom b p).swap = (p.2.val,p.1.val)
    simp [bottom,Subsingleton.elim p.2.val 0]
  refine ⟨⟨G.ends,P.W,P.j,P.product,P.top,P.level,⟨A,G.replacement,keep,ins⟩,?_⟩,rfl,rfl⟩
  intro x
  change A.old (P.j (x,0)) = _
  rw [old,show t 0 = start from Subtype.ext (by
    change (-1:ℝ)+(1- -1)*0 = -1;norm_num)]
  exact G.left _

end Birth

section Cap
open SmoothHandle
variable {a₁ : Framing L k 0}

private theorem comparisonAt {W Y : Body.{u} (d+1)} {X : Type*} {P : Plots X} {i : X → W.X} {j : X → Y.X}
    (e : W.X ≃ₜ Y.X) (he : ∀ x, e (i x) = j x) (p : X)
    (hi : matchesAt P (charts W.smooth) i p)
    (hj : matchesAt P (charts Y.smooth) j p)
    (hr : range i ∈ 𝓝 (i p)) (inj : Function.Injective i) :
    matchesAt (charts W.smooth) (charts Y.smooth) e (i p) := by
  intro n s f x hx
  by_cases hc : ContinuousAt f x
  · classical
    let : Nonempty X := ⟨p⟩
    let l := Function.invFun i ∘ f
    have hl : l x = p := by simp [l,hx,Function.leftInverse_invFun inj _]
    have eq : i ∘ l =ᶠ[𝓝 x] f := by
      rw [← hx] at hr
      filter_upwards [hc.eventually hr] with y hy
      exact Function.invFun_eq hy
    have eq' : j ∘ l =ᶠ[𝓝 x] e ∘ f := by
      rw [← show e ∘ i = j from funext he]
      exact eq.fun_comp e
    exact (DGlue.chartsCongr _ eq).symm.trans (((hi n s l x hl).symm.trans
      (hj n s l x hl)).trans (DGlue.chartsCongr _ eq'))
  · exact iff_of_false (fun h => hc h.1) (fun h =>
      hc (e.isEmbedding.continuousAt_iff.mpr h.1))

/-- Clock for the shortened cylinder. Taking ε = -1 gives the full one. -/
private def capTime (ε : ℝ) (hl : -1 ≤ ε) (hu : ε < 1) (t : unitInterval) : Time :=
  ⟨(lowerClock ε hu t).val,(lowerClock ε hu t).property.1,
    (lowerClock ε hu t).property.2.trans (by linarith)⟩

private theorem capTime_zero {ε : ℝ} (hl : -1 ≤ ε) (hu : ε < 1) :
    capTime ε hl hu 0 = start := Subtype.ext (by change -1+(1-ε)*(0:ℝ) = -1; ring)

private theorem capTime_one {ε : ℝ} (hl : -1 ≤ ε) (hu : ε < 1) :
    (capTime ε hl hu 1).val = -ε := by change -1+(1-ε)*(1:ℝ) = -ε; ring

private theorem capTime_onto {ε : ℝ} (hl : -1 ≤ ε) (hu : ε < 1) (t : Time)
    (ht : t.val ≤ -ε) : ∃ u, capTime ε hl hu u = t := by
  obtain ⟨u,h⟩ := (lowerClock ε hu).surjective ⟨_,t.property.1,ht⟩
  exact ⟨u,Subtype.ext (congrArg (fun v : Icc (-1:ℝ) (-ε) => v.val) h)⟩

/-- At a cap the two components of the gluing are disjoint. Parametrize
any domain consisting of the whole disk and an initial outside strip.
The two maps are smooth with smooth inverses on their images. -/
private theorem capPieces (G : Gluing a₁ b C) {ε : ℝ} (hl : -1 ≤ ε) (hu : ε < 1)
    (W : Body.{u} (d+1)) (i : W.X → C.W.X) (hi : IsEmbedding i)
    (hp : ∀ w, matchesAt (charts W.smooth) (charts C.W.smooth) i w)
    (inner : ∀ v, G.inside v ∈ range i)
    (outer : ∀ x t, G.outside (x,t) ∈ range i ↔ t.val ≤ -ε) :
    ∃ E : (block k 0 b ⊕ (complement a₁ × unitInterval)) ≃ₜ W.X,
      (∀ v, i (E (.inl v)) = G.inside v) ∧
      (∀ x t, i (E (.inr (x,t))) = G.outside (x,capTime ε hl hu t)) ∧
      (∀ v, matchesAt (ambient Subtype.val) (charts W.smooth) (E ∘ Sum.inl) v) ∧
      ∀ p, matchesAt (pair (fun s g y => charts L.smooth s (Subtype.val ∘ g) y)
        (ambient Subtype.val)) (charts W.smooth) (E ∘ Sum.inr) p := by
  let T := capTime ε hl hu
  let U (p : complement a₁ × unitInterval) := (p.1,T p.2)
  let F := Sum.elim G.inside (G.outside ∘ U)
  have dis (v : block k 0 b) (p) : G.inside v ≠ G.outside p := by
    intro h
    obtain ⟨u,_⟩ := (G.meet _ _).mp h
    exact (endpoints.2.1 a₁).2.2.false u
  have inj : Function.Injective F := by
    rintro (v|p) (w|q) h
    · exact congrArg Sum.inl (G.innerEmb.injective h)
    · exact (dis _ _ h).elim
    · exact (dis _ _ h.symm).elim
    · have e : U p = U q := G.outerEmb.injective h
      exact congrArg Sum.inr (Prod.ext (congrArg (fun x : complement a₁ × Time => x.1) e)
        ((lowerClock ε hu).injective (Subtype.ext (congrArg (fun x : complement a₁ × Time => x.2.val) e))))
  have con : Continuous F := by
    have ct : Continuous T := (continuous_subtype_val.comp
      (lowerClock ε hu).continuous).subtype_mk _
    exact G.innerEmb.continuous.sumElim (G.outerEmb.continuous.comp
      (continuous_fst.prodMk (ct.comp continuous_snd)))
  have im : range F = range i := by
    ext y
    constructor
    · rintro ⟨v|⟨x,t⟩,rfl⟩
      · exact inner v
      · exact (outer x (T t)).mpr (lowerClock ε hu t).property.2
    · intro hy
      rcases ModelOrbits.cover G y with ⟨v,rfl⟩|⟨⟨x,t⟩,rfl⟩
      · exact ⟨.inl v,rfl⟩
      · obtain ⟨u,rfl⟩ := capTime_onto hl hu t ((outer x t).mp hy)
        exact ⟨.inr (x,u),rfl⟩
  let := C.W.smooth.topologicalManifold.hausdorff
  let := isCompact_iff_compactSpace.mp (compactBlock k 0 b)
  let E := ((con.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr im)).trans hi.toHomeomorph.symm
  have eq (p) : i (E p) = F p := congrArg Subtype.val
    (hi.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr im)
      ((con.isClosedEmbedding inj).isEmbedding.toHomeomorph p)))
  refine ⟨E,fun v => eq (.inl v),fun x t => eq (.inr (x,t)),?_,?_⟩
  · intro _ n s g x _
    refine Iff.trans ?_ (hp _ n s ((E ∘ Sum.inl) ∘ g) x rfl).symm
    rw [show i ∘ ((E ∘ Sum.inl) ∘ g) = G.inside ∘ g from funext fun _ => eq _]
    exact G.innerSmooth _ n s g x rfl
  · intro _ n s g x _
    refine Iff.trans ?_ (hp _ n s ((E ∘ Sum.inr) ∘ g) x rfl).symm
    rw [show i ∘ ((E ∘ Sum.inr) ∘ g) = G.outside ∘ (U ∘ g) from funext fun _ => eq _]
    exact (and_congr Iff.rfl (lowerClockPlots ε hu (Prod.snd ∘ g) x)).trans
      (G.outerSmooth _ n s (U ∘ g) x rfl)

/-- On the disk the comparison is the identity. Only the clock on the
separate outside product changes. -/
private theorem capStretch (G : Gluing a₁ b C) {ε : ℝ} (hl : -1 ≤ ε) (hu : ε < 1)
    (W : Body.{u} (d+1)) (i : W.X → C.W.X) (hi : IsEmbedding i)
    (hp : ∀ w, matchesAt (charts W.smooth) (charts C.W.smooth) i w)
    (inner : ∀ v, G.inside v ∈ range i)
    (outer : ∀ x t, G.outside (x,t) ∈ range i ↔ t.val ≤ -ε) :
    ∃ e : W.X ≃ₜ C.W.X,
      (∀ w, matchesAt (charts W.smooth) (charts C.W.smooth) e w) ∧
      (∀ w, G.height (i w) = -1 → e w = i w) ∧
      ∀ w x, i w = G.outside (x,capTime ε hl hu 1) → e w = G.outside (x,finish) := by
  obtain ⟨E,left,right,sl,sr⟩ := capPieces G hl hu W i hi hp inner outer
  have one : (-1:ℝ) < 1 := by norm_num
  obtain ⟨H,left',right',sl',sr'⟩ := capPieces G (ε := -1) le_rfl one
    C.W id IsEmbedding.id (fun _ _ _ _ _ _ => Iff.rfl) (fun z => ⟨_,rfl⟩)
    (fun x t => iff_of_true ⟨_,rfl⟩ (by rw [neg_neg];exact t.property.2))
  let e := E.symm.trans H
  have eq (p) : e (E p) = H p := congrArg H (E.symm_apply_apply p)
  refine ⟨e,?_,?_,?_⟩
  · intro w
    obtain ⟨v|p,rfl⟩ := E.surjective w
    · have l : IsOpenEmbedding (E ∘ Sum.inl) := E.isOpenEmbedding.comp IsOpenEmbedding.inl
      exact comparisonAt (W := W) (Y := C.W) e (fun x => eq (.inl x)) v (sl v) (sl' v)
        (l.isOpen_range.mem_nhds (mem_range_self _)) l.injective
    · have r : IsOpenEmbedding (E ∘ Sum.inr) := E.isOpenEmbedding.comp IsOpenEmbedding.inr
      exact comparisonAt (W := W) (Y := C.W) e (fun x => eq (.inr x)) p (sr p) (sr' p)
        (r.isOpen_range.mem_nhds (mem_range_self _)) r.injective
  · intro w hw
    obtain ⟨v|⟨x,t⟩,rfl⟩ := E.surjective w
    · rw [eq,left]
      exact left' v
    · rw [right,G.onCylinder] at hw
      have ht : t = 0 := by
        apply (lowerClock ε hu).injective
        apply Subtype.ext
        exact hw.trans (congrArg Subtype.val (capTime_zero hl hu)).symm
      subst t
      rw [eq,right,capTime_zero]
      exact (right' x 0).trans (congrArg (fun s => G.outside (x,s)) (capTime_zero le_rfl one))
  · intro w x hw
    rw [hi.injective (hw.trans (right x 1).symm),eq]
    exact (right' x 1).trans (congrArg (fun s => G.outside (x,s))
      (Subtype.ext ((capTime_one le_rfl one).trans (neg_neg (1:ℝ)))))

open ModelOrbits in
/-- The cap wall has no transverse disk parameter. Negative-height
transport of the incoming wall therefore hits the scaled wall exactly. -/
private theorem capWall (G : Gluing a₁ b C) {ε : ℝ} (he : 0 < ε)
    {z : block k 0 b} {P : HandleBlock.LocalModel C.W.smooth G.height (G.inside z) k 0}
    (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (I : Input P ε (1/2)) (t : Time) (ht : t.val = -ε) (p : Wall k 0) :
    liftTo G (C.incoming.map (a₁.a p)) t = HandleBlock.attach P ε (wall p) := by
  obtain ⟨v,hv,hx⟩ := G.low p
  obtain ⟨w,hw,hy⟩ := hp _ (I.block.fits (HandleBlock.inside he (wall p)))
  rw [← hx,HandleBlock.attach,← hy]
  apply inner G
  rw [hv,hw,ht]
  have rad : radius ε 0 = Real.sqrt ε := by
    unfold radius
    rw [mul_zero,add_zero,Real.sqrt_sq he.le,add_self_div_two]
  simp [HandleBlock.scale,HandleBlock.incl,wall,R,recover,coords,r,bottom,
    Subsingleton.elim p.2.val 0,p.1.property,rad]

open ModelOrbits in
/-- Product on the cap sublevel. Use the forward orbit from the given
incoming marking, with height and projection back to -1 as inverse. -/
private theorem capProduct (G : Gluing a₁ b C) {ε : ℝ} (he : 0 < ε)
    (hl : -1 ≤ ε) (hu : ε < 1)
    {z : block k 0 b} (hz : z.val = 0)
    {P : HandleBlock.LocalModel C.W.smooth G.height (G.inside z) k 0}
    (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (I : Input P ε (1/2)) {K : Cut P ε} {D : Stages P ε K} (H : Attached P ε D) :
    ∃ j : L.X × unitInterval → D.A.body.X, initialProduct L D.A.body j ∧
      (∀ x, D.A.i (j (x,0)) = C.incoming.map x) ∧
      (∀ p, j (a₁.a p,1) = H.foot p) ∧
      ∀ x : complement a₁, D.A.i (j (x.val,1)) = G.outside (x,capTime ε hl hu 1) := by
  obtain ⟨lower,e,base,sm⟩ := levelBase G
  let T := capTime ε hl hu
  let F := fun p : L.X × unitInterval => liftTo G (C.incoming.map p.1) (T p.2)
  have low (x) : G.height (C.incoming.map x) = start.val := by
    rw [← base]; exact (e x).property
  have sn : start.val < 0 := by change (-1:ℝ) < 0; norm_num
  have neg (t) : (T t).val < 0 :=
    (lowerClock ε hu t).property.2.trans_lt (neg_neg_of_pos he)
  have go (p : L.X × unitInterval) := travel G (C.incoming.map p.1) (T p.2)
    (Or.inl (negGood ((low _).trans_lt sn) (neg _)))
  have height (p) : G.height (F p) = (T p.2).val := (go p).1
  have back (p) : liftTo G (F p) start = C.incoming.map p.1 :=
    ((go p).2.2 _ (Or.inr (low _))).trans (ModelOrbits.self G _ _ (low _))
  have inj : Function.Injective F := by
    intro p q h
    apply Prod.ext
    · apply e.injective
      apply Subtype.ext
      rw [base,base,← back p,← back q,h]
    · apply (lowerClock ε hu).injective
      exact Subtype.ext ((height p).symm.trans ((congrArg G.height h).trans (height q)))
  have im : range F = range D.A.i := by
    have h0 : G.height (G.inside z) = 0 := by rw [G.onBlock,hz];simp [f]
    rw [D.A.image,h0,zero_sub]
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      change G.height (F p) ≤ -ε
      rw [height]
      exact (lowerClock ε hu p.2).property.2
    · intro hy
      have hy' : G.height y < 0 := lt_of_le_of_lt hy (neg_neg_of_pos he)
      have h := travel G y start (Or.inl (negGood hy' sn))
      obtain ⟨x,hx⟩ := e.surjective ⟨liftTo G y start,h.1⟩
      obtain ⟨t,ht⟩ := capTime_onto hl hu (time G y) hy
      have et : G.height y = (T t).val := congrArg Subtype.val ht.symm
      have eq : C.incoming.map x = liftTo G y start :=
        (base x).symm.trans (congrArg Subtype.val hx)
      refine ⟨(x,t),?_⟩
      change liftTo G (C.incoming.map x) (T t) = y
      rw [eq,h.2.2 _ (Or.inr et), ModelOrbits.self G _ _ et]
  have smooth (p) : matchesAt (TraceCharts.cyl L) (charts C.W.smooth) F p := by
    intro n s g x _
    have h1 := sm _ n s (Prod.fst ∘ g) x rfl
    change _ ↔ charts C.W.smooth s (Subtype.val ∘ (e ∘ (Prod.fst ∘ g))) x at h1
    rw [show Subtype.val ∘ (e ∘ (Prod.fst ∘ g)) =
      fun y => C.incoming.map (g y).1 from funext fun _ => base _] at h1
    have h2 := lowerClockPlots ε hu (Prod.snd ∘ g) x
    constructor
    · rintro ⟨hx,ht⟩
      exact plot G (t := T ∘ Prod.snd ∘ g) (h1.mp hx) (h2.mp ht)
        (negGood ((low _).trans_lt sn) (neg _))
    · intro h
      have b := plot G (t := fun _ => start) h (germ_const _)
        (negGood ((height _).trans_lt (neg _)) sn)
      exact ⟨h1.mpr ((DGlue.chartsCongr _ (Eventually.of_forall fun y => back (g y))).mp b),
        h2.mpr ((heightPlot G h).congr (h := fun y => (T (g y).2).val)
          (Eventually.of_forall fun _ => height _))⟩
  obtain ⟨W⟩ := TraceCharts.productCylinder L
  have con : Continuous F := by
    apply fromPlots (W := C3_1.Time.bulkBody W.S)
    intro n s g x hg
    exact ((smooth _ n s g x rfl).mp ((W.product s g x).mpr hg)).1
  let := L.closed.1
  let := C.W.smooth.topologicalManifold.hausdorff
  let u := (con.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr im)
  let j := u.trans D.A.emb.toHomeomorph.symm
  have jF (p) : D.A.i (j p) = F p :=
    congrArg Subtype.val (D.A.emb.toHomeomorph.apply_symm_apply (u p))
  refine ⟨j,⟨⟨j.isOpenEmbedding,?_⟩,j.surjective⟩,?_,?_,?_⟩
  · intro _ n s g x _
    refine Iff.trans ?_ (D.A.induced _ n s (j ∘ g) x rfl).symm
    rw [show D.A.i ∘ (j ∘ g) = F ∘ g from funext fun _ => jF _]
    exact smooth _ n s g x rfl
  · intro x
    rw [jF]
    change liftTo G (C.incoming.map x) (capTime ε hl hu 0) = _
    rw [capTime_zero,ModelOrbits.self G _ _ (low x)]
  · intro p
    apply D.A.emb.injective
    rw [jF,H.wallMap]
    exact capWall G he hp I _ (capTime_one hl hu) p
  · intro x
    rw [jF]
    change liftTo G (C.incoming.map x.val) (T 1) = _
    rw [← G.left,outer]

/-- For a cap the whole block is already in the rounded subdomain.
Its attaching sphere can have two components in dimension one. -/
theorem cap (G : Gluing a₁ b C) :
    ∃ V : Trace a₁ C, V.step.endMap.keep = G.replacement.keep ∧
      V.step.endMap.insert = G.replacement.insert := by
  obtain ⟨z,P,hz,hp,ε,I,hm⟩ := shortInput G
  obtain ⟨K,hK⟩ := cutExists I
  obtain ⟨D⟩ := domains P ε (1/2) I K hK
  obtain ⟨H⟩ := attachment P ε (1/2) I K hK D
  have hl : -1 ≤ ε := by linarith [I.pos]
  have hu : ε < 1 := by linarith [I.small]
  have hs := K.small.trans K.thin
  have inner (v) : G.inside v ∈ range D.W.i := by
    rw [D.W.image,Rounded.graphBlock I K hz hp]
    have hr : r v.val = 0 := by simp [r,Subsingleton.elim v.val.2 0]
    rw [hr,Rounded.graphZero K.graph I.pos hs,f,Subsingleton.elim v.val.2 0,norm_zero]
    linarith [sq_nonneg ‖v.val.1‖,I.pos]
  have outer (x t) : G.outside (x,t) ∈ range D.W.i ↔ t.val ≤ -ε := by
    rw [D.W.image]
    exact Rounded.graphCylinder I K hz hp
      ((Rounded.smallProduct K.graph I.pos K.pos hs).trans hm).le (x,t)
  obtain ⟨e,sm,fix,endEq⟩ := capStretch G hl hu D.W.body D.W.i D.W.emb D.W.induced inner outer
  obtain ⟨j,hj,base,foot,kept⟩ := capProduct G I.pos hl hu hz hp I H
  obtain ⟨T,level⟩ := productTop (W := D.A.body) hj
  have eq : T.map ∘ a₁.a = H.foot := funext fun p => (level _).trans (foot p)
  have move : ∃ A : Attachment D.A.body C.W (T.map ∘ a₁.a), A.old = e ∘ H.step.old := by
    rw [eq]
    obtain ⟨A,old,_,_⟩ := moveAttachment (Z := C.W) H.step e sm
    exact ⟨A,old⟩
  obtain ⟨A,old⟩ := move
  have unchanged (x) : D.W.i (H.step.old x) = D.A.i x := by
    apply (H.original x _).1
    intro h
    have v : |‖(P.e (D.A.i x)).2‖^2 - ε/4| < K.s := h.2.2
    rw [Subsingleton.elim (P.e (D.A.i x)).2 0,norm_zero] at v
    linarith [neg_le_abs ((0:ℝ)^2 - ε/4)]
  have keep (x) : C.outgoing.map (G.replacement.keep x) = A.old (T.map x.val) := by
    rw [level,old,Function.comp_apply,← G.right]
    exact (endEq _ x ((unchanged _).trans (kept x))).symm
  have ins (p : Wall 0 k) : C.outgoing.map (G.replacement.insert p) = A.block (free p) := by
    have hv := p.1.property
    simp [Subsingleton.elim p.1.val 0] at hv
  refine ⟨⟨G.ends,D.A.body,j,hj,T,level,⟨A,G.replacement,keep,ins⟩,?_⟩,rfl,rfl⟩
  intro x
  change A.old (j (x,0)) = _
  rw [old,Function.comp_apply,fix,unchanged,base]
  rw [unchanged,base,← G.ends.left.base,G.incoming]
  simp

end Cap

/-- Conditional assembly of the marked model trace, including both zero
factors. Only the positive-index case uses the marked corner construction. -/
theorem modelTrace_conditional (corner : ModelCorner.markedCornerType.{u}) :
    modelTraceType.{u} := by
  intro d k q L M a b C G
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact birth G
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact cap G
  obtain ⟨V,hV⟩ := positive corner G hk hq
  exact ⟨V,congrArg Replacement.keep hV,congrArg Replacement.insert hV⟩

end JointTopology.Surgery.ModelTrace

universe v8_closure_7e6ed21c3689a42f_u0
theorem _root_.«JointTopology».«Surgery».«ModelTrace».«modelTrace» : _root_.«JointTopology».«Surgery».«ModelTrace».«modelTraceType».{v8_closure_7e6ed21c3689a42f_u0} :=
  @_root_.«JointTopology».«Surgery».«ModelTrace».«modelTrace_conditional».{v8_closure_7e6ed21c3689a42f_u0} (@_root_.«JointTopology».«Surgery».«ModelCorner».«markedCorner».{v8_closure_7e6ed21c3689a42f_u0})
