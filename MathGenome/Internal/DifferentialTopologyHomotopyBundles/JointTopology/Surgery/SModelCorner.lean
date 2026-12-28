import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SModelCorner
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SModelOrbits
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SModelRadii
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SModelRadialLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSmoothHandle
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Surgery.ModelCorner
open HandleData SurgeryData QuadraticData SmoothHandle SmoothManifolds Set Topology
open ModelRadialLift
open private recoverAll from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SModelOrbits
universe u
set_option maxHeartbeats 800000
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
  {b ε : ℝ} {C : Cobordism L M} {G : QuadraticData.Gluing a b C}
  {z : block k q b} {P : HandleBlock.LocalModel C.W.smooth G.height (G.inside z) k q}
  {K : Cut P ε} {D : Stages P ε K}

open SmoothHandle.Gluing in
/-- Keep the actual maps of the chosen surgery on both summands. -/
theorem markedMaps (I : Input P ε (1/2)) {D : Stages P ε K}
    (R : SmoothHandle.Gluing.Surgery D) :
    ∃ H : Attached P ε D, H.step.block = R.H ∘ piece P ε ∧ H.step.old = R.H ∘ base D := by
  obtain ⟨T,hT⟩ := rounding I R
  have outside (x) := (hT x).not
  have patch (x) (hx : R.H (base D (foot I D x)) ∉ T.zone) :
      signedPatch (push I D R.H) x := by
    apply signedWall I R
    rw [← foot_eq I D]
    exact (outside _).mp hx
  refine ⟨⟨foot I D,foot_eq I D,⟨push I D R.H,footFramed I D,T,?_,?_,patch⟩,?_,?_⟩,rfl,rfl⟩
  · intro x hx _
    exact germTest (dom D.A) (base D) (fun _ => rfl) x ((outside _).mp hx) R
  · intro x hx _
    exact germTest (diskPart I) (piece P ε) (fun _ => rfl) x ((outside _).mp hx) R
  · intro x hx
    exact ⟨R.fixed _ (fun h => hx (supportSub K h)),(outside (base D x)).mpr hx⟩
  · intro x hx
    exact R.fixed _ (fun h => hx (supportSub K h))

lemma twist {W : Body.{u} (d+1)} {j : L.X × unitInterval → W.X}
    (hj : initialProduct L W j) {H : unitInterval × L.X → L.X}
    (hH : IsAmbientIsotopy L.smooth H) (e : L.X ≃ₜ L.X) (he : ∀ x, H (1,x) = e x) :
    ∃ J, initialProduct L W J ∧ (∀ x, J (x,0) = j (x,0)) ∧
      ∀ x, J (x,1) = j (e x,1) := by
  let F : L.X × unitInterval → L.X × unitInterval := fun p => (H (p.2,p.1),p.2)
  have c : Continuous F := (hH.1.1.comp continuous_swap).prodMk continuous_snd
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨x,t⟩ ⟨y,s⟩ e
      obtain rfl : t = s := congrArg Prod.snd e
      obtain ⟨g,_,hl,_⟩ := (hH.2.1 t).2
      exact Prod.ext (hl.injective (congrArg Prod.fst e)) rfl
    · rintro ⟨x,t⟩
      obtain ⟨g,_,_,hr⟩ := (hH.2.1 t).2
      exact ⟨(g x,t),Prod.ext (hr x) rfl⟩
  let := L.closed.1
  let := L.smooth.topologicalManifold.hausdorff
  let E : L.X × unitInterval ≃ₜ L.X × unitInterval :=
    c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F bij)
  refine ⟨j ∘ F,⟨⟨hj.1.1.comp E.isOpenEmbedding,?_⟩,hj.2.comp bij.2⟩,?_,?_⟩
  · intro _ n s g x _
    refine Iff.trans ?_ (hj.1.2 _ n s (F ∘ g) x rfl)
    have step (ct : ContinuousAt g x) (ht : ambient Subtype.val s (Prod.snd ∘ g) x) :
        charts L.smooth s (Prod.fst ∘ g) x ↔ charts L.smooth s (Prod.fst ∘ F ∘ g) x :=
      CollarLift.variableTime hH ht ct.fst
    constructor
    · rintro ⟨u,v⟩
      exact ⟨(step (u.1.prodMk_nhds (Quadratic.ambientContinuous IsEmbedding.subtypeVal v)) v).mp u,v⟩
    · rintro ⟨u,v⟩
      have ct : ContinuousAt (E ∘ g) x :=
        u.1.prodMk_nhds (Quadratic.ambientContinuous IsEmbedding.subtypeVal v)
      exact ⟨(step (E.isEmbedding.continuousAt_iff.mpr ct) v).mpr u,v⟩
  · exact fun x => congrArg j (Prod.ext (hH.2.2 x) rfl)
  · exact fun p => congrArg j (Prod.ext (he p) rfl)

open HandleBlock (normals)
open SmoothHandle.Gluing (point polarEq negSquare supportSet supportSub base piece)
abbrev direction (v : QuadraticData.Plane k q) := (coords v).1
def product (ε : ℝ) (φ : ℝ → ℝ) (w : ℝ) :=
  (ε+ε/4+w)*(ε/4+(φ (-w)+w)/2)

def Change {ρ s : ℝ} (B : Profile ρ s) (η : ℝ → ℝ) : Prop :=
  (∀ w, s/2 ≤ w → η w = w) ∧
  ∀ p : angle ρ, p.val.1 + p.val.2 = -|p.val.1 - p.val.2| →
    let d := p.val.1 - p.val.2
    let d' := if d ≤ 0 then d else η d
    let y := (B.change p).val
    y.1 - y.2 = d' ∧ y.1 + y.2 = -B.φ (-d')

lemma inChart (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (v : block k q b) (hv : G.inside v ∈ P.e.source) :
    P.e (G.inside v) = v.val := by
  obtain ⟨w,hw,ew⟩ := hp _ (P.e.map_source hv)
  rw [P.e.left_inv hv] at ew
  exact hw.symm.trans (congrArg Subtype.val (G.innerEmb.injective ew))

lemma atPoint (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (K : Cut P ε) (u : Rim k q) (t : HandleData.Plane) (ht : t ∈ square K.r) :
    ∃ v, G.inside v = point P ε u t ∧ direction v.val = dirs u ∧
      -normals ε v.val = t := by
  obtain ⟨h,e⟩ := polarEq K u ht
  obtain ⟨v,hv,ev⟩ := hp _ h
  refine ⟨v,ev,?_⟩
  rw [hv]
  have ef := congrArg Prod.fst e
  exact ⟨Prod.ext ef (congrArg (fun x => x.2.1) e),
    congrArg (fun x => x.2.2) e⟩

lemma roundedRay (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    {η : ℝ → ℝ} (hη : Change K.graph η)
    (R : SmoothHandle.Gluing.Surgery D) (x : HandleBlock.unionSet P ε)
    (v : block k q b) (ex : x.val = G.inside v)
    (w : ℝ) (hw : (normals ε v.val).2 - (normals ε v.val).1 = w)
    (hs : (normals ε v.val).1 + (normals ε v.val).2 = |w|) :
    ∃ y, D.W.i (R.H x) = G.inside y ∧ direction y.val = direction v.val ∧
      r y.val = product ε K.graph.φ (if w ≤ 0 then w else η w) ∧
      (normals ε y.val).1 + (normals ε y.val).2 =
        K.graph.φ ((normals ε y.val).1 - (normals ε y.val).2) := by
  let n := normals ε v.val
  let w' := if w ≤ 0 then w else η w
  suffices ∃ y, D.W.i (R.H x) = G.inside y ∧ direction y.val = direction v.val ∧
      (normals ε y.val).2 - (normals ε y.val).1 = w' ∧
      (normals ε y.val).1 + (normals ε y.val).2 = K.graph.φ (-w') by
    obtain ⟨y,ey,dy,hy,sy⟩ := this
    refine ⟨y,ey,dy,?_,sy.trans (congrArg K.graph.φ (by linarith))⟩
    simp only [normals] at hy sy
    exact congrArg₂ (· * ·) (show ‖y.val.1‖^2 = ε+ε/4+w' by linarith)
      (show ‖y.val.2‖^2 = ε/4+(K.graph.φ (-w')+w')/2 by linarith)
  change n.2 - n.1 = w at hw
  change n.1 + n.2 = |w| at hs
  by_cases ht : n ∈ square K.r
  · have ha : 0 ≤ (-n).1 ∨ 0 ≤ (-n).2 := by
      simp only [Prod.fst_neg,Prod.snd_neg]
      rcases le_total w 0 with h|h
      · rw [abs_of_nonpos h] at hs
        right; linarith
      · rw [abs_of_nonneg h] at hs
        left; linarith
    let t : angle K.r := ⟨-n,negSquare.mpr ht,ha⟩
    have td : t.val.1 - t.val.2 = w := by change -n.1 - -n.2 = w;linarith
    have ts : t.val.1 + t.val.2 = -|t.val.1 - t.val.2| := by
      rw [td]; change -n.1 + -n.2 = _;linarith
    have ch := hη.2 t ts
    dsimp only at ch
    rw [td] at ch
    have hv := K.fits v.val ht
    obtain ⟨v₀,e₀,h₀⟩ := hp _ hv
    have eq : G.inside v = P.e.symm v.val := by rw [← show v₀ = v from Subtype.ext e₀];exact h₀.trans (congrArg P.e.symm e₀.symm)
    have hx : x.val ∈ SmoothHandle.zone P ε K.r := by
      rw [ex,eq];exact ⟨P.e.map_target hv,by rw [P.e.right_inv hv];exact ht⟩
    obtain ⟨u,hu⟩ := SmoothHandle.Gluing.recover K hx
    have et : -normals ε (P.e x.val) = t.val := by rw [ex,inChart hp v (ex ▸ hx.1)]
    rw [et] at hu
    obtain ⟨v₁,e₁,d₁,_⟩ := atPoint hp K u _ t.property.1
    have ev := G.innerEmb.injective (e₁.trans (hu.trans ex))
    rw [ev] at d₁
    obtain ⟨y,ey,dy,ny⟩ := atPoint hp K u _ (K.graph.change t).property.1
    refine ⟨y,?_,dy.trans d₁.symm,?_⟩
    · rw [R.onChart x u t hu.symm,R.eq];exact ey.symm
    rw [← ny] at ch
    simp only [Prod.fst_neg,Prod.snd_neg] at ch
    constructor <;> linarith only [ch.1,ch.2]
  have off : x.val ∉ supportSet K := by
    intro h
    have h' := SmoothHandle.Gluing.zoneSub K.small.le (supportSub K h)
    rw [ex] at h'
    have hh := h'.2
    rw [inChart hp v h'.1] at hh
    exact ht hh
  have large : K.r ≤ |w| := by
    by_contra! h
    apply ht
    change |n.1| < K.r ∧ |n.2| < K.r
    constructor <;> rw [abs_lt] <;> constructor <;>
      linarith [le_abs_self w,neg_le_abs w,K.pos,K.small]
  have ew : w' = w := by
    unfold w'
    split
    · rfl
    · rename_i h
      rw [abs_of_pos (lt_of_not_ge h)] at large
      exact hη.1 _ (by linarith [K.small,K.pos])
  rw [ew]
  refine ⟨v,(R.fixed x off).trans ex,rfl,hw,hs.trans ?_⟩
  rw [(K.graph.bounds _).2.2.2 (by rw [abs_neg];linarith [K.small,K.pos]),abs_neg]

section Ends
variable {E : Closed.{u} d} {i : E.X → C.W.X} {t : Time} {m : ℝ → ℝ}
  {g : E.X ≃ₜ E.X}

structure Action (G : QuadraticData.Gluing a b C) (i : E.X → C.W.X)
    (t : Time) (m : ℝ → ℝ) (g : E.X ≃ₜ E.X) : Prop where
  zero : m 0 = 0
  axis : ∀ x z, i x = G.inside z → r z.val = 0 → g x = x
  move : ∀ p v x, AtRadius G t p v (i x) → AtRadius G t p (m v) (i (g x))
  outside : ∀ x y, i x = G.outside (y,t) → y ∉ range G.collar → g x = x

lemma actions (h : Lift G i t m) (h0 : m 0 = 0) :
    ∃ (g : E.X ≃ₜ E.X) (H J : unitInterval × E.X → E.X),
      IsAmbientIsotopy E.smooth H ∧ IsAmbientIsotopy E.smooth J ∧
      (∀ x, H (1,x) = g x) ∧ (∀ x, J (1,g x) = x) ∧ Action G i t m g := by
  obtain ⟨g,H,J,hH,hJ,he,hj,ha,hm,ho⟩ := h
  exact ⟨g,H,J,hH,hJ,he,hj,h0,ha,fun p v x hx =>
    (hm p v hx.bounds.1 hx.bounds.2).2.2.2 x hx,ho⟩

lemma Action.blockMap (h : Action G i t m g) (x : E.X) (v : block k q b)
    (hv : G.inside v = i x) (hf : f v.val = t.val) (hm : m (r v.val) ≤ b) :
    ∃ y, i (g x) = G.inside y ∧ coords y.val = (direction v.val,t.val,m (r v.val)) := by
  rcases (Quadratic.r_nonneg v.val).eq_or_lt with hz|hz
  · rw [h.axis x v hv.symm hz.symm,← hz,h.zero]
    exact ⟨v,hv.symm,Prod.ext rfl (Prod.ext hf hz.symm)⟩
  obtain ⟨hx,hy,hrec⟩ := Quadratic.recover_coords v.val hz
  let p : Rim k q := (⟨_,hx⟩,⟨_,hy⟩)
  have ha : AtRadius G t p (r v.val) (i x) := by
    refine Or.inl ⟨hz,v.property.2,v,?_,hv⟩
    rw [← hf]
    exact hrec.symm
  have ha' := h.move _ _ _ ha
  obtain ⟨y,_,ey⟩ := ha'.inner hm
  exact ⟨y,ey.symm,ha'.read ey⟩
end Ends

def Q (b s : ℝ) := radius (-1) b ^ 2 * s * (1 + radius (-1) b ^ 2 * s)

lemma unitDir {n : ℕ} (x : V n) {s : ℝ} (hs : 0 < s) :
    ‖s • x‖⁻¹ • s • x = ‖x‖⁻¹ • x := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]

lemma bottomData (hb : 0 < b) (p : Wall k q) :
    f (bottom b p) = -1 ∧ r (bottom b p) = Q b (Scaling.rad p) ∧
    direction (bottom b p) = (p.1.val,‖p.2.val‖⁻¹ • p.2.val) := by
  have hr := Quadratic.radius_pos (-1) hb
  let y := radius (-1) b • p.2.val
  have hy : ‖y‖^2 = radius (-1) b ^ 2 * Scaling.rad p := by
    simp only [y,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,Scaling.rad]
  have hx : 0 < 1 + ‖y‖^2 := by positivity
  refine ⟨?_,?_,Prod.ext (HandleBlock.normalize_sqrt hx _ p.1.property) (unitDir _ hr)⟩
  · change ‖y‖^2 - ‖Real.sqrt (1+‖y‖^2) • p.1.val‖^2 = -1
    rw [HandleBlock.scale_sq hx.le,p.1.property];ring
  · change ‖Real.sqrt (1+‖y‖^2) • p.1.val‖^2 * ‖y‖^2 = _
    rw [HandleBlock.scale_sq hx.le,p.1.property,hy];unfold Q;ring

lemma Qle (hb : 0 < b) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Q b s ≤ b := by
  have h := mul_le_of_le_one_right (sq_nonneg (radius (-1) b)) hs.2
  unfold Q
  exact (mul_le_mul h (by linarith : 1 + radius (-1) b ^ 2*s ≤ 1 + radius (-1) b ^ 2)
    (by have := hs.1; positivity) (sq_nonneg _)).trans_eq
      ((mul_comm _ _).trans (Quadratic.radius_equation hb))

lemma radialLe {m : ℝ → ℝ} {c : ℝ} (hm : ModelRadii.Radial b c m)
    (h : m b ≤ b) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ b) : m s ≤ b :=
  ((strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hm.1.continuous.continuousOn
    (fun x hx => hm.2.2.1 x (interior_subset hx))).monotoneOn
      (show s ∈ Ici 0 from hs) (show b ∈ Ici 0 from hs.trans hs') hs').trans h

lemma sameXY (v : QuadraticData.Plane k q) {X Y : ℝ} 
    (hf : f v = Y-X) (hr : r v = X*Y) (hX : 0 < X) :
    ‖v.1‖^2 = X ∧ ‖v.2‖^2 = Y := by
  unfold f at hf
  unfold r at hr
  have e : (‖v.2‖^2 - Y)*(‖v.2‖^2 + X) = 0 := by
    linear_combination hr + ‖v.2‖^2 * hf
  have ey := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))
  exact ⟨by linarith,ey⟩

variable {β α η : ℝ → ℝ} {e : L.X ≃ₜ L.X} {g : M.X ≃ₜ M.X}
  {j : L.X × unitInterval → D.A.body.X}

def Lower (G : QuadraticData.Gluing a b C) (ε : ℝ) (l : L.X → C.W.X) : Prop :=
  ∀ x v, C.incoming.map x = G.inside v →
    ∃ y, l x = G.inside y ∧ y.val = ModelOrbits.R v.val (-ε)

lemma Lower.read {l : L.X → C.W.X} (hl : Lower G ε l) (he : 0 < ε)
    (x : L.X) (v : block k q b) (hv : C.incoming.map x = G.inside v)
    (hf : f v.val = -1) :
    ∃ y, l x = G.inside y ∧ coords y.val = (direction v.val,-ε,r v.val) := by
  obtain ⟨y,ey,hy⟩ := hl x v hv
  refine ⟨y,ey,?_⟩
  rw [hy]
  exact ModelOrbits.Rcoords (ModelOrbits.negGood (by rw [hf];norm_num) (neg_lt_zero.mpr he))

lemma footEq (I : Input P ε (1/2))
    (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (H : Attached P ε D) (hl : Lower G ε (fun x => D.A.i (j (x,1))))
    (ha : Action G C.incoming.map lowTime β e)
    (p : Wall k q) (hβ : β (Q b (Scaling.rad p)) = ε/4*Scaling.rad p*(ε+ε/4*Scaling.rad p))
    (hb : β (Q b (Scaling.rad p)) ≤ b) :
    j (e (a.a p),1) = H.foot p := by
  obtain ⟨v,hv,ev⟩ := G.low p
  obtain ⟨hf,hr,hd⟩ := bottomData (G.small.1.trans G.small.2) p
  obtain ⟨y,ey,cy⟩ := ha.blockMap _ v ev (by rw [hv];exact hf) (by rw [hv,hr];exact hb)
  rw [hv,hr,hβ] at cy
  obtain ⟨u,eu,cu⟩ := hl.read I.pos _ y ey (congrArg (fun x => x.2.1) cy)
  have du : direction u.val = direction (bottom b p) :=
    by have h₁ := congrArg Prod.fst cu; have h₂ := congrArg Prod.fst cy; exact h₁.trans h₂
  have ru : r u.val = ε/4*Scaling.rad p*(ε+ε/4*Scaling.rad p) :=
    (congrArg (fun x => x.2.2) cu).trans (congrArg (fun x => x.2.2) cy)
  let w := HandleBlock.scale ε (HandleBlock.incl (wall p))
  have he := I.pos
  have hY : ‖Real.sqrt (ε/4) • p.2.val‖^2 = ε/4*Scaling.rad p :=
    HandleBlock.scale_sq (by positivity) _
  have hX : 0 < ε + ‖Real.sqrt (ε/4) • p.2.val‖^2 := by positivity
  have dw : direction w = direction (bottom b p) := by
    rw [hd]
    exact Prod.ext (HandleBlock.normalize_sqrt hX _ p.1.property)
      (unitDir _ (by positivity : 0 < Real.sqrt (ε/4)))
  have fw : f w = -ε := by
    simp only [w,HandleBlock.scale,HandleBlock.incl,wall,f,HandleBlock.scale_sq hX.le,
      p.1.property];ring
  have rw' : r w = ε/4*Scaling.rad p*(ε+ε/4*Scaling.rad p) := by
    simp only [w,HandleBlock.scale,HandleBlock.incl,wall,r,HandleBlock.scale_sq hX.le,
      p.1.property];rw [hY];ring
  have eq : coords u.val = coords w := Prod.ext (du.trans dw.symm)
    (Prod.ext ((congrArg (fun x => x.2.1) cu).trans fw.symm) (ru.trans rw'.symm))
  have uv : u.val = w := (recoverAll _).symm.trans ((congrArg recover eq).trans (recoverAll _))
  obtain ⟨s,hs,es⟩ := hp w (I.block.fits (HandleBlock.inside he _))
  apply D.A.emb.injective
  rw [H.wallMap,eu,show u = s from Subtype.ext (uv.trans hs.symm)]
  exact es

lemma projectRay (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (hη : Change K.graph η) (R : SmoothHandle.Gluing.Surgery D)
    (x : HandleBlock.unionSet P ε) (v : block k q b) (ex : x.val = G.inside v)
    (w : ℝ) (hw : (normals ε v.val).2 - (normals ε v.val).1 = w)
    (hs : (normals ε v.val).1 + (normals ε v.val).2 = |w|)
    (m : M.X) (v' : block k q b) (em : C.outgoing.map m = G.inside v')
    (cm : coords v'.val =
      (direction v.val,1,product ε K.graph.φ (if w ≤ 0 then w else η w))) :
    Projects G ε K.graph (D.W.i (R.H x)) m := by
  obtain ⟨y,ey,dy,ry,sy⟩ := roundedRay hp hη R x v ex w hw hs
  refine Or.inl ⟨y,v',ey,em,?_,sy⟩
  change v'.val = recover (direction y.val,1,r y.val)
  rw [dy,ry,← cm,recoverAll]

lemma freeEq (I : Input P ε (1/2))
    (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (hη : Change K.graph η) (R : SmoothHandle.Gluing.Surgery D)
    (ha : Action G C.outgoing.map highTime α g) (p : Wall q k)
    (hα : α (Q b (Scaling.rad p)) = product ε K.graph.φ ((ε+ε/4)*(Scaling.rad p-1)))
    (hb : α (Q b (Scaling.rad p)) ≤ b) :
    Projects G ε K.graph (D.W.i (R.H (piece P ε (free p)))) (g (G.replacement.insert p)) := by
  obtain ⟨u,hu,eu⟩ := G.high p
  obtain ⟨hf,hr,hd⟩ := bottomData (G.small.1.trans G.small.2) p
  have ru : r u.val = Q b (Scaling.rad p) := by
    rw [hu,← hr];simp [r,mul_comm]
  have fu : f u.val = 1 := by
    rw [hu];unfold f at *;simp only [Prod.fst_swap,Prod.snd_swap];linarith
  obtain ⟨y,ey,cy⟩ := ha.blockMap _ u eu fu (by rw [ru];exact hb)
  rw [ru,hα] at cy
  have he := I.pos
  obtain ⟨v,hv,ev⟩ := hp _ (I.block.fits (HandleBlock.inside he (free p)))
  simp only [HandleBlock.scale,HandleBlock.incl,free,wall,Prod.swap_prod_mk,
    HandleBlock.scale_sq (by positivity : 0 ≤ ε/4),p.1.property,one_pow,mul_one] at hv
  let w := (ε+ε/4)*(Scaling.rad p-1)
  have hn : w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (Scaling.mem p).2)
  refine projectRay hp hη R _ v ev.symm w ?_ ?_ _ y ey ?_
  · simp only [hv,normals,HandleBlock.scale_sq (by positivity : 0 ≤ ε/4),
      HandleBlock.scale_sq (by positivity : 0 ≤ ε+ε/4),p.1.property,w,Scaling.rad];ring
  · rw [abs_of_nonpos hn]
    simp only [hv,normals,HandleBlock.scale_sq (by positivity : 0 ≤ ε/4),
      HandleBlock.scale_sq (by positivity : 0 ≤ ε+ε/4),p.1.property,w,Scaling.rad];ring
  rw [ite_eq_left hn,cy]
  have du : direction u.val = (direction (bottom b p)).swap := by rw [hu];rfl
  rw [du,hd,hv]
  exact Prod.ext (Prod.ext (unitDir _ (by positivity : 0 < Real.sqrt (ε+ε/4))).symm
    (HandleBlock.normalize_sqrt (by positivity : 0 < ε/4) _ p.1.property).symm) rfl

lemma outsideFixed (he : 0 < ε) (hb : 4*ε^2 < b)
    (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (R : SmoothHandle.Gluing.Surgery D) (x : HandleBlock.unionSet P ε)
    (y : complement a) (t : Time) (ex : x.val = G.outside (y,t)) :
    D.W.i (R.H x) = G.outside (y,t) := by
  refine (R.fixed _ ?_).trans ex
  intro h
  obtain ⟨v,hv,ev⟩ := hp _ (P.e.map_source h.1)
  rw [P.e.left_inv h.1] at ev
  have e := (innerMeet (ev.trans ex)).1
  rw [hv] at e
  obtain ⟨_,h₁,h₂⟩ := h
  simp only [normals,abs_le] at h₁ h₂
  have hx : ‖(P.e x.val).1‖^2 ≤ 2*ε := by linarith [K.small,K.thin]
  have hy : ‖(P.e x.val).2‖^2 ≤ 2*ε := by linarith [K.small,K.thin]
  unfold r at e
  nlinarith [mul_le_mul hx hy (sq_nonneg _) (by positivity)]

lemma keepEq (I : Input P ε (1/2)) (hb : 4*ε^2 < b)
    (hp : ∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w)
    (hη : Change K.graph η) (hz : η 0 = 0) (R : SmoothHandle.Gluing.Surgery D)
    (hl : Lower G ε (fun x => D.A.i (j (x,1))))
    (ho : ∀ x : complement a, ∃ t : Time, t.val = -ε ∧ D.A.i (j (x.val,1)) = G.outside (x,t))
    (ha : Action G C.incoming.map lowTime β e)
    (hg : Action G C.outgoing.map highTime α g)
    (hs : ∀ v, b ≤ v →
      (β v ≤ b → ∃ w : ℝ, 0 ≤ w ∧ β v = (ε+ε/4+w)*(ε/4+w) ∧
        α v = product ε K.graph.φ (η w)) ∧ (b ≤ β v → α v = β v))
    (x : complement a) :
    Projects G ε K.graph (D.W.i (R.H (base D (j (e x.val,1))))) (g (G.replacement.keep x)) := by
  have ext (y : complement a) (ey : e x.val = y.val)
      (em : C.outgoing.map (g (G.replacement.keep x)) = G.outside (y,highTime)) :
      Projects G ε K.graph (D.W.i (R.H (base D (j (e x.val,1))))) (g (G.replacement.keep x)) := by
    obtain ⟨t,ht,et⟩ := ho y
    rw [ey]
    exact Or.inr ⟨y,t,ht,outsideFixed I.pos hb hp R _ y t et,em⟩
  by_cases hx : x ∈ range G.collar
  · obtain ⟨⟨p,s⟩,rfl⟩ := hx
    let v := b+s.val
    have hv : b ≤ v := le_add_of_nonneg_right s.property.1
    have orig (t : Time) : AtRadius G t p v (G.outside (G.collar (p,s),t)) := by
      have ev : v-b = s.val := by unfold v;ring
      exact Or.inr ⟨ev.symm ▸ s.property,by rw [show (⟨v-b,_⟩ : Ico (0:ℝ) G.width) = s from Subtype.ext ev]⟩
    have h₁ := ha.move p v (G.collar (p,s)).val (by rw [← G.left];exact orig _)
    have h₂ := hg.move p v (G.replacement.keep (G.collar (p,s))) (by rw [← G.right];exact orig _)
    rcases le_total b (β v) with h|h
    · rw [(hs v hv).2 h] at h₂
      obtain ⟨s₁,es₁,ey⟩ := h₁.outer h
      obtain ⟨s₂,es₂,em⟩ := h₂.outer h
      rw [show s₂ = s₁ from Subtype.ext (es₂.trans es₁.symm)] at em
      apply ext (G.collar (p,s₁)) _ em.symm
      exact congrArg Prod.fst (G.ends.left.product.1.injective (show G.ends.left.j (_,⟨0,le_rfl,G.ends.left.pos⟩) = G.ends.left.j (_,⟨0,le_rfl,G.ends.left.pos⟩) from by
        rw [G.ends.left.base,G.ends.left.base,← G.left];exact ey.symm))
    obtain ⟨w,hw,ew,aw⟩ := (hs v hv).1 h
    obtain ⟨u,_,eu⟩ := h₁.inner h
    have cu := h₁.read eu
    obtain ⟨y,ey,cy⟩ := hl.read I.pos _ u eu.symm (congrArg (fun x => x.2.1) cu)
    have dy : direction y.val = dirs p := by
      have h₃ := congrArg Prod.fst cy
      have h₄ := congrArg Prod.fst cu
      exact h₃.trans h₄
    have fy : f y.val = -ε := congrArg (fun x => x.2.1) cy
    have ry : r y.val = β v := by
      have h₃ := congrArg (fun x => x.2.2) cy
      have h₄ := congrArg (fun x => x.2.2) cu
      exact h₃.trans h₄
    have he := I.pos
    have xy := sameXY y.val (by rw [fy];ring) (ry.trans ew) (by positivity)
    have ew' : (if w ≤ 0 then w else η w) = η w := by
      split
      · rw [le_antisymm (by assumption) hw,hz]
      · rfl
    have hd : (normals ε y.val).2 - (normals ε y.val).1 = w := by
      simp only [normals,xy.1,xy.2];ring
    have hsum : (normals ε y.val).1 + (normals ε y.val).2 = |w| := by
      rw [abs_of_nonneg hw];simp only [normals,xy.1,xy.2];ring
    obtain ⟨y',ey',dy',ry',sy'⟩ := roundedRay hp hη R (base D (j (e (G.collar (p,s)).val,1))) y ey w hd hsum
    rw [ew',← aw] at ry'
    obtain ⟨u',_,eu'⟩ := h₂.inner (ry' ▸ y'.property.2)
    refine Or.inl ⟨y',u',ey',eu'.symm,?_,sy'⟩
    change u'.val = recover (direction y'.val,highTime.val,r y'.val)
    rw [dy',dy,ry',← h₂.read eu',recoverAll]
  exact ext x (ha.outside _ _ (G.left x).symm hx) (by
    rw [hg.outside _ _ (G.right x).symm hx];exact (G.right x).symm)

lemma boundsAtOne (I : Input P ε (1/2)) (hb : 4*ε^2 < b)
    (h : β (Q b 1) = ε/4*1*(ε+ε/4*1) ∧
      α (Q b 1) = product ε K.graph.φ ((ε+ε/4)*(1-1))) :
    β b ≤ b ∧ α b ≤ b := by
  have he := I.pos
  have eq : Q b 1 = b := by
    unfold Q
    rw [mul_one,mul_comm,Quadratic.radius_equation (G.small.1.trans G.small.2)]
  rw [eq] at h
  rw [h.1,h.2]
  simp only [product,sub_self,mul_zero,add_zero,neg_zero]
  have bound := (K.graph.bounds 0).2.1
  rw [abs_zero] at bound
  have c : K.graph.φ 0 ≤ ε := by linarith [K.small,K.thin]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left c he.le]

theorem markedCorner : markedCornerType.{u} := by
  intro d k q L M a b C G hk hq z hz P hp ε I hb K₀ hk₀ bal
  obtain ⟨c,hc,hc'⟩ := exists_between G.small.1
  obtain ⟨B,η,β,α,hφ,_,hzero,hfix,_,_,_,hβ,hα,hwall,hout,hchange⟩ :=
    ModelRadii.synchronize K₀.graph K₀.pos K₀.small K₀.thin I.pos I.small hb hc bal
  have eq : psi P ε B.φ = psi P ε K₀.graph.φ := by rw [hφ]
  let K : Cut P ε := { K₀ with
    graph := B
    inside := by
      intro x hx
      rw [eq]
      exact K₀.inside x hx }
  have hη : Change K.graph η := by
    change Change B η
    refine ⟨hfix,fun p h => ?_⟩
    have hch := hchange p h
    rw [← hφ] at hch
    exact hch
  have hwall' (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      β (Q b s) = ε/4*s*(ε+ε/4*s) ∧
      α (Q b s) = product ε K.graph.φ ((ε+ε/4)*(s-1)) := by
    have e : K.graph.φ = K₀.graph.φ := hφ
    rw [e]; exact hwall s hs
  obtain ⟨bβ,bα⟩ := boundsAtOne (K := K) I hb (hwall' 1 ⟨zero_le_one,le_rfl⟩)
  have bnd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : β (Q b s) ≤ b ∧ α (Q b s) ≤ b := by
    have pos : 0 ≤ Q b s := by have := hs.1;unfold Q;positivity
    have le := Qle (G.small.1.trans G.small.2) hs
    exact ⟨radialLe hβ bβ pos le,radialLe hα bα pos le⟩
  obtain ⟨e,F,_,hF,_,he,_,ha⟩ := actions
    (liftEnds G hk hq c hc hc' β hβ.1 hβ.2.1 hβ.2.2.1 hβ.2.2.2).1 hβ.2.1
  obtain ⟨g,_,J,_,hJ,_,hjg,hg⟩ := actions
    (liftEnds G hk hq c hc hc' α hα.1 hα.2.1 hα.2.2.1 hα.2.2.2).2 hα.2.1
  obtain ⟨D⟩ := domains P ε (1/2) I K hk₀
  obtain ⟨R⟩ := SmoothHandle.Gluing.surgery I D
  obtain ⟨H,hblock,hold⟩ := markedMaps I R
  have h0 : G.height (G.inside z) = 0 := by rw [G.onBlock,hz];simp [f]
  have im : range D.A.i = {x | G.height x ≤ -ε} := by
    rw [D.A.image,h0,zero_sub];rfl
  obtain ⟨j,hj,hbase,htime,hl,ho⟩ := ModelOrbits.lowerProduct G hk hq I.pos I.small
    D.A.body D.A.i D.A.emb D.A.induced im
  obtain ⟨j',hj',bot,top⟩ := twist hj hF e he
  refine ⟨K,D,H,j',g,J,hj',hJ,hjg,?_,?_,?_,?_⟩
  · intro p
    rw [top]
    exact footEq I hp H (j := j) hl ha p (hwall' _ (Scaling.mem p)).1 (bnd _ (Scaling.mem p)).1
  · intro x
    rw [bot]
    refine ((H.original _ ?_).1).trans (hbase x)
    intro hx
    have h := P.form _ hx.1
    have ht := htime x 0
    have lo := (abs_lt.mp hx.2.1).1
    simp only [normals] at lo
    norm_num at ht
    linarith only [h,ht,h0,lo,show K.s < 1/2-ε from hk₀]
  · intro x
    rw [top,hold]
    refine keepEq I hb hp hη hzero R (j := j) hl ho ha hg ?_ x
    have eφ : K.graph.φ = K₀.graph.φ := hφ
    rw [eφ]
    exact hout
  · intro p
    rw [hblock]
    exact freeEq I hp hη R hg p (hwall' _ (Scaling.mem p)).2 (bnd _ (Scaling.mem p)).2

end JointTopology.Surgery.ModelCorner
