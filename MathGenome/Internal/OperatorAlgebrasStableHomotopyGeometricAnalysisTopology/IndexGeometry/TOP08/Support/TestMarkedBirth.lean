import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BirthCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BirthBall
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BirthTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestMarkedBirth

noncomputable section
namespace IndexGeometry.TOP08.TestMarkedBirth
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology TestSphere
open SideMorse.Simultaneous.Avoidance
universe u
variable {d k r j : ℕ} {C : Region.{u} d} {H : Height C}
  {W : Window H k (r+1)} {F : Sheet C (r+2) k} {a b c : ℝ}

/-- A regular level just below the end of a nonempty sequence of pieces. -/
def Approach (H : Height C) (b : ℝ) :=
  b ≤ 1 ∧ ∃ l, 0 < l ∧ l < b ∧ regular C H.h l b

theorem approachPiece (P : Piece H a b k j) : Approach H b := by
  obtain ⟨z,hz,_,only⟩ := P.critical
  have t := P.time z
  rw [hz] at t
  simp [QuadraticData.f] at t
  obtain ⟨ha,hab,hb⟩ := P.interval
  obtain ⟨l,hl,lb⟩ := exists_between (show H.h (P.inner z) < b by linarith)
  refine ⟨hb,l,(H.bounds _).1.trans_lt hl,lb,?_⟩
  intro x hx hc
  have h : a ≤ l := by linarith
  have e := (only x ⟨h.trans hx.1,hx.2⟩).mp hc
  exact hl.not_ge (e ▸ (show l ≤ H.h x from hx.1))

theorem approachLayer {n g A B} (L : Layer H k j a b n g A B) :
    (a = b ∧ B = ∅) ∨ Approach H b := by
  induction L with
  | empty => exact .inl ⟨rfl,rfl⟩
  | one P => exact .inr (approachPiece P)
  | join _ _ _ l h =>
    rcases h with ⟨rfl,rfl⟩ | h
    · rcases l with ⟨rfl,rfl⟩ | l
      · left; simp
      exact .inr l
    exact .inr h

theorem approachTest (T : Test W F) : Approach H W.c := by
  rcases approachLayer W.high with ⟨e,_⟩ | h
  · rw [← e]
    exact (approachLayer W.low).resolve_left (fun h => by
      have m := T.chosen
      rw [h.2] at m
      exact m)
  exact h

theorem dimLayer {n g A B} (L : Layer H k j a b n g A B) :
    B = ∅ ∨ k+j = d+1 := by
  induction L with
  | empty => exact .inl rfl
  | one P => exact .inr P.dim
  | join _ _ _ l h =>
    rcases l with rfl | e
    · rcases h with rfl | e
      · left; simp
      exact .inr e
    exact .inr e

theorem interiorCopy (h : Approach H b) :
    ∃ (l v t : ℝ) (_ : Band H l v t) (g : level H.h b ≃ₜ level H.h v),
      Carries C _ _ g := by
  obtain ⟨hb,l,hl,lb,reg⟩ := h
  obtain ⟨v,lv,vb⟩ := exists_between lb
  obtain ⟨t,vt,tb⟩ := exists_between vb
  obtain ⟨g,hg,_⟩ := transport H (hl.trans lv).le vb.le hb
    (fun x hx => reg x ⟨lv.le.trans hx.1,hx.2⟩)
  exact ⟨l,v,t,⟨hl,lv,vt,tb.trans_le hb,fun x hx => reg x ⟨hx.1,hx.2.trans tb.le⟩⟩,g,hg⟩

theorem compressWall (h : Approach H b) (dim : k+j = d+1)
    (w : Wall k j → level H.h b) (hw : Framed C _ w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (e : level H.h b ≃ₜ level H.h b) (s : ℝ), Carries C _ _ e ∧
      0 < s ∧ s ≤ 1 ∧ s < δ ∧
      ∀ p, e (w p) = w (p.1,Crossing.disk (s • p.2.val)) := by
  obtain ⟨l,v,t,B,g,hg⟩ := interiorCopy h
  let z := g ∘ w
  have hz : Framed C _ z := hg.2 _ hw
  obtain ⟨D,_⟩ := extendWall B dim (IsEmbedding.subtypeVal.comp hz.1)
    (fun _ ⟨p,e⟩ => e ▸ (z p).property) hz.2 ∅ isClosed_empty (disjoint_empty _)
  obtain ⟨R,hR,hr⟩ := exists_between D.large
  obtain ⟨S,s,hs,le,lt,eq⟩ := BirthTransport.squeezeScale hR hδ j
  obtain ⟨M,_,act⟩ := S.extend D hr
  obtain ⟨f,hf,ef⟩ := M.isotopy.carries 1
  refine ⟨(g.trans f).trans g.symm,s,Carries.of_matchesAt ?_,hs,le,lt,?_⟩
  · intro x n U u y _
    exact (hg.1 _ n U u y rfl).trans ((hf.1 _ n U (g ∘ u) y rfl).trans
      (hg.symm.1 _ n U (f ∘ g ∘ u) y rfl))
  intro p
  apply g.injective
  rw [Homeomorph.trans_apply,g.apply_symm_apply,Homeomorph.trans_apply,ef]
  change (M.e (z p,1)).1 = z _
  have onWall (q : Wall k j) : D.chart (includeWall D.large q) = z q :=
    Subtype.ext (D.onWall q)
  rw [← onWall p,← onWall,act (includeWall D.large p,1)]
  apply congrArg D.chart
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change (S.e (p.2.val,1)).1 = (Crossing.disk (s • p.2.val)).val
  have bound : ‖s • p.2.val‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le p.2.property).trans le
  rw [eq _ p.2.property,Crossing.disk,dif_pos bound]

/-- The chart can be chosen so that the formula holds on the entire closed
normal disk, with arbitrarily small positive scale, even at the outgoing end. -/
theorem fullDisk (T : Test W F) :
    ∃ L : V (r+1) ≃L[ℝ] (ℝ × V r), ∀ ε : ℝ, 0 < ε →
      ∃ (φ : V (k+1) × V r → level H.h W.c) (s : ℝ),
        openProduct (ambient id) (plotsOn C _) φ ∧ 0 < s ∧ s < ε ∧
        ∀ p, T.late p = (φ ((1-(L (s • p.2.val)).1) • p.1.val,
          (L (s • p.2.val)).2)).val := by
  obtain ⟨ψ,L,hψ,germ⟩ := T.trivial
  refine ⟨L,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp germ
  have dim := (dimLayer W.low).resolve_left (fun h => by
    have m := T.chosen
    rw [h] at m
    exact m)
  let w : Wall (k+1) (r+1) → level H.h W.c :=
    fun p => ⟨T.late p,T.framed.2.1 (mem_range_self _)⟩
  have hw : Framed C _ w :=
    ⟨IsEmbedding.subtypeVal.of_comp_iff.mp T.framed.1,T.framed.2.2⟩
  obtain ⟨e,s,he,hs,_,lt,eq⟩ := compressWall (approachTest T) (by omega) w hw
    (lt_min hδ hε)
  refine ⟨e.symm ∘ ψ,s,⟨e.symm.isOpenEmbedding.comp hψ.1,?_⟩,hs,
    lt_of_lt_of_le lt (min_le_right _ _),?_⟩
  · intro x n U f y hy
    exact (hψ.2 _ n U f y hy).trans (he.symm.1 _ n U (ψ ∘ f) y rfl)
  intro p
  have m : s • p.2.val ∈ Metric.ball (0 : V (r+1)) δ := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le p.2.property).trans_lt
      (lt_of_lt_of_le lt (min_le_left _ _))
  apply congrArg Subtype.val (show w p = e.symm (ψ _) from ?_)
  apply e.apply_eq_iff_eq_symm_apply.mp
  exact (eq p).trans (Subtype.ext (small m p.1))

/-- Convert the spanning chart to the model space used by MarkedBirth,
preserving its entire range. -/
theorem modelChart (dim : k+1+r = d)
    {φ : V (k+1) × V r → level H.h b}
    (h : openProduct (ambient id) (plotsOn C _) φ) :
    ∃ ψ : V d → level H.h b, openProduct (ambient id) (plotsOn C _) ψ ∧
      range ψ = range φ := by
  let e : V d ≃L[ℝ] (V (k+1) × V r) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,Module.finrank_prod,dim])
  refine ⟨φ ∘ e,⟨h.1.comp (BirthTransport.Compare.linearChart e).1,?_⟩,?_⟩
  · intro z n s f x hx
    exact ((BirthTransport.Compare.linearChart e).2 _ n s f x hx).trans (h.2 _ n s (e ∘ f) x rfl)
  rw [range_comp,e.surjective.range_eq,image_univ]

theorem containingChart (T : Test W F) :
    ∃ φ : V d → level H.h W.c, openProduct (ambient id) (plotsOn C _) φ ∧
      range T.late ⊆ range (Subtype.val ∘ φ) := by
  obtain ⟨_,h⟩ := fullDisk T
  obtain ⟨φ,s,op,_,_,eq⟩ := h 1 one_pos
  have dim := (dimLayer W.low).resolve_left (fun h => by
    have m := T.chosen
    rw [h] at m
    exact m)
  obtain ⟨ψ,hψ,same⟩ := modelChart (by omega) op
  refine ⟨ψ,hψ,?_⟩
  rw [range_comp,same]
  rintro _ ⟨p,rfl⟩
  exact ⟨_,mem_range_self _,(eq p).symm⟩

open scoped ContDiff

namespace Recut
open SideMorse.Trace SideMorse.Trace.Reheight
open private Rising Rising.congr bridge from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

/-- Interpolate between identity at the ends and the contraction of the
whole time interval at its critical value. -/
theorem contractProfile {s : ℝ} (as' : a < s) (sb : s < b) (ac : a < c) (cb : c < b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
      (∀ x, x ≤ a ∨ b ≤ x → g =ᶠ[𝓝 x] id) ∧ g =ᶠ[𝓝 s] affine a b a c := by
  have ab := as'.trans sb
  let f := affine a b a c
  have mono : StrictMono f := Data.increasing ab ac
  have rise (x) : Rising f x := by
    have der : HasDerivAt f ((c-a)*(1/(b-a))) x :=
      ((((hasDerivAt_id' x).sub_const a).div_const (b-a)).const_mul (c-a)).const_add a
    exact ⟨(show ContDiff ℝ ∞ f by unfold f affine; fun_prop).contDiffAt,
      der.deriv.symm ▸ mul_pos (sub_pos.mpr ac) (one_div_pos.mpr (sub_pos.mpr ab))⟩
  have ident (x : ℝ) : Rising id x := ⟨contDiffAt_id,by simp⟩
  have lo : a < f s := by simpa [f,affine] using mono as'
  have hi : f s < b := (mono sb).trans_le (by simp [f,affine,(sub_pos.mpr ab).ne',cb.le])
  obtain ⟨h,L,R,D⟩ := bridge (f := id) (g := f) as' lo
    (Eventually.of_forall ident) (Eventually.of_forall rise)
  have dh (x) : Rising h x := by
    rcases le_total x a with e|e
    · exact Rising.congr (ident x) (L x e)
    rcases le_total x s with i|i
    · exact D x ⟨e,i⟩
    exact Rising.congr (rise x) (R x i)
  obtain ⟨g,U,V,E⟩ := bridge (f := h) (g := id) sb ((R s le_rfl).eq_of_nhds.trans_lt hi)
    (Eventually.of_forall dh) (Eventually.of_forall ident)
  have dg (x) : Rising g x := by
    rcases le_total x s with e|e
    · exact Rising.congr (dh x) (U x e)
    rcases le_total x b with i|i
    · exact E x ⟨e,i⟩
    exact Rising.congr (ident x) (V x i)
  exact ⟨g,contDiff_iff_contDiffAt.mpr (fun x => (dg x).1),fun x => (dg x).2,
    fun x hx => hx.elim (fun i => (U x (i.trans as'.le)).trans (L x i)) (V x),
    (U s le_rfl).trans (R s le_rfl)⟩

structure Cut (H : Height C) (p : C.W.X) (a b c : ℝ) where
  l : ℝ
  u : ℝ
  D : Data H p a l u b
  ac : a < c
  cb : c < b
  J : Clock a a (H.h p) (a+((b-a)^2/(c-a))) b

variable {p : C.W.X}

theorem cutExists (ha : 0 ≤ a) (hb : b ≤ 1) (ap : a < H.h p) (pb : H.h p < b)
    (hp : IsCritical C.W.smooth H.h p)
    (only : ∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x → x = p)
    (ac : a < c) (cb : c < b) : Nonempty (Cut H p a b c) := by
  obtain ⟨l,al,lp⟩ := exists_between ap
  obtain ⟨u,pu,ub⟩ := exists_between pb
  obtain ⟨B⟩ := clock ha al lp pu ub hb
  obtain ⟨V⟩ := depth H
  obtain ⟨g,cg,dg,off,mid⟩ := contractProfile ap pb ac cb
  let w : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let F : ℝ × ℝ → ℝ := fun z => z.2 + w z.1 * (g z.2 - z.2)
  have fixed (x) (h : x ≤ a ∨ b ≤ x) : ∀ᶠ y in 𝓝 x, ∀ v, F (v,y) = y := by
    filter_upwards [off x h] with y e v
    simp [F,e]
  refine ⟨⟨l,u,⟨ha,hb,al,lp,pu,ub,hp,only,B,V⟩,ac,cb,F,⟨?_,?_,?_⟩,fixed,?_⟩⟩
  · exact contDiff_snd.add ((w.contDiff.comp contDiff_fst).mul
      ((cg.comp contDiff_snd).sub contDiff_snd))
  · intro x y
    have dy := (cg.differentiable (by simp) y).hasDerivAt
    have d : HasDerivAt (fun t => F (x,t)) (1+w x*(deriv g y-1)) y :=
      (hasDerivAt_id' y).add ((dy.sub (hasDerivAt_id' y)).const_mul (w x))
    rw [d.deriv]
    have h : 0 ≤ w x := w.nonneg
    have i : w x ≤ 1 := w.le_one
    rcases h.eq_or_lt with e|e
    · rw [← e]; norm_num
    nlinarith [mul_pos e (dg y)]
  · intro x y h
    rcases h with h|h
    · have e : w x = 0 := w.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; linarith)
      simp [F,e]
    exact (fixed y (by rcases le_abs.mp h with h|h <;> [right;left] <;> linarith)).self_of_nhds x
  · have z : w 0 = 1 := w.eventuallyEq_one.eq_of_nhds
    filter_upwards [mid] with x e
    simp [F,z,e,affine]
    field_simp [(sub_pos.mpr ac).ne',(sub_pos.mpr (ap.trans pb)).ne']
    <;> ring

namespace Cut
variable (A : Cut H p a b c)
def h := A.J.h A.D.V

theorem middle : (fun x => A.J.F (0,x)) =ᶠ[𝓝 (H.h p)] affine a b a c := by
  filter_upwards [A.J.middle] with x e
  rw [e]
  simp only [affine,add_sub_cancel_left]
  field_simp [(sub_pos.mpr A.ac).ne',(sub_pos.mpr A.D.ab).ne']
  <;> ring

theorem localScale {x} (hc : IsCritical C.W.smooth H.h x) :
    ∃ m : ℝ, 0 < m ∧ ∃ n : ℝ, A.h =ᶠ[𝓝 x] TraceMorse.rescale m n H.h := by
  by_cases o : H.h x ≤ a ∨ b ≤ H.h x
  · refine ⟨1,one_pos,0,?_⟩
    filter_upwards [A.J.germ A.D.V o] with y hy
    change A.J.h A.D.V y = 1*H.h y + 0
    rw [hy,one_mul,add_zero]
  push Not at o
  have e := A.D.only x ⟨o.1.le,o.2.le⟩ hc
  subst x
  have hz : ∀ᶠ y in 𝓝 p, A.D.V.v y = 0 := by
    rcases A.D.V.localize p with z|⟨w,hw,eq⟩
    · exact z
    exact False.elim ((H.side _ hw w.2).2.1 (eq.symm ▸ hc))
  let m := (c-a)/(b-a)
  refine ⟨m,div_pos (sub_pos.mpr A.ac) (sub_pos.mpr A.D.ab),a-m*a,?_⟩
  filter_upwards [hz,(Exchange.heightContinuous H).continuousAt.eventually A.middle] with y hy ey
  change A.J.F (A.D.V.v y,H.h y) = m*H.h y + (a-m*a)
  change A.J.F (0,H.h y) = _ at ey
  rw [hy,ey]
  unfold m affine
  ring

theorem crit (x) : IsCritical C.W.smooth A.h x ↔ IsCritical C.W.smooth H.h x := by
  refine ⟨A.J.oldCrit A.D.V A.D.ha A.D.hb,fun hc => ?_⟩
  obtain ⟨m,_,n,e⟩ := A.localScale hc
  exact critCongr e.symm (TraceMorse.critical_rescale m n hc)

theorem index {x} (hi : HasIndex C.W.smooth H.h x k) : HasIndex C.W.smooth A.h x k := by
  obtain ⟨m,hm,n,e⟩ := A.localScale (x := x) (by
    obtain ⟨i,F,_,hh,_⟩ := hi
    exact ⟨i,F,hh.1⟩)
  exact idxCongr e.symm (TraceMorse.index_rescale hm n hi)

theorem height : ∃ K : Height C, K.h = A.h := by
  have morse : IsMorse C.W.smooth A.h := by
    refine ⟨A.J.sm A.D.V,fun x hx => ?_⟩
    have hc := (A.crit x).mp hx
    obtain ⟨m,hm,n,e⟩ := A.localScale hc
    obtain ⟨i,F,B,hB,ns⟩ := (TraceMorse.morse_rescale hm n H.morse).2 x
      (TraceMorse.critical_rescale m n hc)
    exact ⟨i,F,B,hessCongr e.symm hB,ns⟩
  have low := A.D.al.trans A.D.lc
  have high := A.D.cu.trans A.D.ub
  have reg (t) (ht : t = a ∨ t = b) : regular C H.h t t := by
    intro x hx hc
    have e := le_antisymm hx.2 hx.1
    have m : x ∈ slab H.h a b := by
      change H.h x ∈ Icc a b
      rw [e]
      rcases ht with rfl|rfl <;> simp [A.D.ab.le]
    rw [A.D.only x m hc] at e
    exact ht.elim (fun h => low.ne' (e.trans h)) (fun h => high.ne (e.trans h))
  have out {t} (ht : t ∉ Ioo a b) : t ≤ a ∨ b ≤ t := by
    by_contra! h
    exact ht h
  suffices ∃ K : Height C, K.h = A.h ∧ Fixed H K a b from
    this.imp fun _ h => h.1
  refine Exchange.relativeHeight H A.h A.D.ha A.D.ab A.D.hb (reg a (.inl rfl))
    (reg b (.inr rfl)) morse ?_ A.crit ?_ (fun t ht => A.J.levels A.D.V (out ht)) ?_ ?_
  · intro x
    have m := (A.J.strict (A.D.V.v x)).monotone
    exact ⟨le_trans (((A.J.fixed _ (.inl A.D.ha)).self_of_nhds _).symm.le) (m (H.bounds x).1),
      le_trans (m (H.bounds x).2) ((A.J.fixed _ (.inr A.D.hb)).self_of_nhds _).le⟩
  · intro x hx y hy e
    have cx := (A.crit x).mp hx
    have cy := (A.crit y).mp hy
    have slabEq : slab A.h a b = slab H.h a b := A.J.slabEq A.D.V
    by_cases m : x ∈ slab H.h a b
    · have n : y ∈ slab H.h a b := by
        rw [← slabEq] at m ⊢
        exact (show A.h y ∈ Icc a b by rw [← e]; exact m)
      exact (A.D.only x m cx).trans (A.D.only y n cy).symm
    have o := out (t := H.h x) (fun h => m (Ioo_subset_Icc_self h))
    have eq : y ∈ level (A.J.h A.D.V) (H.h x) := e.symm.trans (A.J.outside A.D.V o)
    rw [A.J.levels A.D.V o] at eq
    exact H.distinct cx cy (Eq.symm eq)
  · refine ⟨interior {t | ∀ v, A.J.F (v,t) = t},isOpen_interior,?_,?_⟩
    · exact fun t ht => mem_interior_iff_mem_nhds.mpr (A.J.fixed t (out ht))
    exact fun x hx => (show ∀ v, A.J.F (v,H.h x) = H.h x from interior_subset hx) _
  · obtain ⟨w,wh,hw⟩ := A.D.V.near
    refine ⟨w,fun z hz => ?_⟩
    change A.J.F (A.D.V.v (C.side z),H.h (C.side z)) = _
    rw [hw _ hz,A.J.vert.fixed _ _ (.inl (le_abs_self _))]
    exact (H.side _ (hz.trans_le wh) z.2).1

def forwardTime (x) := A.J.vert.back (A.D.V.v x,affine a b a c (H.h x))
def backTime (x) := affine a c a b (A.h x)

theorem forwardEq (x) : A.J.F (A.D.V.v x,A.forwardTime x) = affine a b a c (H.h x) :=
  A.J.vert.undo (A.D.V.v x,affine a b a c (H.h x))

theorem forwardMem {x} (hx : x ∈ slab H.h a b) : A.forwardTime x ∈ Icc a b := by
  have m := affine_mem A.D.ab A.ac hx
  refine ⟨(A.J.strict (A.D.V.v x)).le_iff_le.mp ?_,(A.J.strict (A.D.V.v x)).le_iff_le.mp ?_⟩
  · rw [A.J.left,A.forwardEq]; exact m.1
  · rw [A.J.right,A.forwardEq]; exact m.2.trans A.cb.le

theorem forwardPass : Data.Passage A.D (slab H.h a b) A.forwardTime where
  smooth := Data.scalarPair A.D.V.sm (Data.scalarAffine (C := C) H.morse.1 a b a c)
    A.J.vert.back_smooth
  source := Subset.rfl
  target _ := A.forwardMem
  short x hx := by
    have m := A.forwardMem hx
    have upper : A.forwardTime x < b := by
      apply (A.J.strict (A.D.V.v x)).lt_iff_lt.mp
      rw [A.forwardEq,A.J.right]
      exact (affine_mem A.D.ab A.ac hx).2.trans_lt A.cb
    have ha := A.D.ha
    have hb := A.D.hb
    constructor
    · rcases m.1.eq_or_lt with e|e
      · have h := A.forwardEq x
        rw [← e,A.J.left] at h
        have eq : H.h x = a := (Data.increasing A.D.ab A.ac).injective
          (h.symm.trans (by simp [affine]))
        linarith
      linarith [hx.2]
    linarith [hx.1]
  lower x _ z h := by
    apply (A.J.strict (A.D.V.v x)).lt_iff_lt.mp
    rw [A.forwardEq,z,A.middle.eq_of_nhds]
    exact Data.increasing A.D.ab A.ac h
  upper x _ z h := by
    apply (A.J.strict (A.D.V.v x)).lt_iff_lt.mp
    rw [A.forwardEq,z,A.middle.eq_of_nhds]
    exact Data.increasing A.D.ab A.ac h
  middle x _ z h := by
    have e := A.middle
    rw [show 𝓝 (H.h p) = 𝓝 (H.h x) from congrArg nhds h.symm] at e
    filter_upwards [z,(Exchange.heightContinuous H).continuousAt.eventually e] with y i j
    apply (A.J.strict (A.D.V.v y)).injective
    dsimp only
    rw [A.forwardEq,i]
    exact j.symm

theorem sourceMem {x} (hx : x ∈ slab A.h a c) : x ∈ slab H.h a b := by
  rw [← A.J.slabEq A.D.V]
  exact ⟨hx.1,hx.2.trans A.cb.le⟩

theorem backPass : Data.Passage A.D (slab A.h a c) A.backTime where
  smooth := Data.scalarAffine (C := C) (A.J.sm A.D.V) a c a b
  source := fun _ => A.sourceMem
  target _ hx := affine_mem A.ac A.D.ab hx
  short x hx := by
    have m : A.backTime x ∈ Icc a b := affine_mem A.ac A.D.ab hx
    have h := A.sourceMem hx
    have hi : H.h x < b := by
      apply (A.J.strict (A.D.V.v x)).lt_iff_lt.mp
      rw [A.J.right]
      exact hx.2.trans_lt A.cb
    have ha := A.D.ha
    have hb := A.D.hb
    constructor
    · linarith [m.1]
    rcases h.1.eq_or_lt with e|e
    · have eq : A.h x = a := by
        change A.J.F (_,H.h x) = _
        rw [← e,A.J.left]
      simp [backTime,eq,affine,← e]
    linarith [m.2]
  lower x _ z h := by
    have e := A.J.strict (A.D.V.v x) h
    change A.h x < A.J.F (A.D.V.v x,H.h p) at e
    rw [z,A.middle.eq_of_nhds] at e
    exact (Data.increasing A.ac A.D.ab e).trans_eq (affine_inv A.D.ab A.ac _)
  upper x _ z h := by
    have e := A.J.strict (A.D.V.v x) h
    change A.J.F (A.D.V.v x,H.h p) < A.h x at e
    rw [z,A.middle.eq_of_nhds] at e
    exact (affine_inv A.D.ab A.ac _).symm.trans_lt (Data.increasing A.ac A.D.ab e)
  middle x _ z h := by
    have e := A.middle
    rw [show 𝓝 (H.h p) = 𝓝 (H.h x) from congrArg nhds h.symm] at e
    filter_upwards [z,(Exchange.heightContinuous H).continuousAt.eventually e] with y i j
    change affine a c a b (A.J.F (A.D.V.v y,H.h y)) = H.h y
    change A.J.F (0,H.h y) = _ at j
    rw [i,j,affine_inv A.D.ab A.ac]

def push (x) := H.flow.move x (A.forwardTime x)
def pull (x) := H.flow.move x (A.backTime x)

theorem time {x} (hx : x ∈ slab H.h a b) :
    A.h (A.push x) = affine a b a c (H.h x) := by
  obtain ⟨t,v,_⟩ := A.forwardPass.laws hx
  change A.J.F (A.D.V.v (H.flow.move x _),H.h (H.flow.move x _)) = _
  rw [t,v,A.forwardEq]

theorem maps : MapsTo A.push (slab H.h a b) (slab A.h a c) := by
  intro x hx
  change A.h (A.push x) ∈ Icc a c
  rw [A.time hx]
  exact affine_mem A.D.ab A.ac hx

theorem pullMaps : MapsTo A.pull (slab A.h a c) (slab H.h a b) := by
  intro x hx
  change H.h (H.flow.move x (A.backTime x)) ∈ Icc a b
  rw [(A.backPass.laws hx).1]
  exact A.backPass.target _ hx

theorem leftInv : LeftInvOn A.pull A.push (slab H.h a b) := by
  intro x hx
  unfold pull backTime
  rw [A.time hx,affine_inv A.D.ab A.ac]
  exact (A.forwardPass.laws hx).2.2.1

theorem rightInv : RightInvOn A.pull A.push (slab A.h a c) := by
  intro x hx
  obtain ⟨t,v,back,_⟩ := A.backPass.laws hx
  have eq : A.forwardTime (A.pull x) = H.h x := by
    apply (A.J.strict (A.D.V.v (A.pull x))).injective
    dsimp only
    rw [A.forwardEq,pull,t,v,backTime,affine_inv A.ac A.D.ab]
    rfl
  unfold push
  rw [eq]
  exact back

def stretch {K : Height C} (e : K.h = A.h) : Stretch H K a b a c where
  small := A.D.ab
  large := ⟨A.D.ha,A.ac,A.cb.le.trans A.D.hb⟩
  F := A.push
  G := A.pull
  toBig := e.symm ▸ A.maps
  toSmall := by rw [e]; exact A.pullMaps
  gf := A.leftInv
  fg := by rw [e]; exact A.rightInv
  cf := A.forwardPass.cont
  cg := by rw [e]; exact A.backPass.cont
  plot g x mem := by
    refine ⟨fun h => ?_,fun h => A.forwardPass.plot g x h mem⟩
    have eq : A.pull ∘ (A.push ∘ g) = g := funext fun y => A.leftInv (mem y)
    rw [← eq]
    exact A.backPass.plot _ x h (fun y => A.maps (mem y))
  time _ hx := by rw [e]; exact A.time hx
  critical _ hx := by rw [e,A.crit]; exact (A.forwardPass.laws hx).2.2.2.1
  index x hx k idx := by
    have hc : IsCritical C.W.smooth H.h x := by
      obtain ⟨i,F,B,h,_⟩ := idx
      exact ⟨i,F,h.1⟩
    rw [e,show A.push x = x from (A.forwardPass.laws hx).2.2.2.2 hc]
    exact A.index idx
  side := by
    obtain ⟨w,wh,hw⟩ := A.D.V.near
    refine ⟨w,fun y hy i j _ eq => ?_⟩
    obtain ⟨ht,_,mv⟩ := H.side y (hy.trans_le wh) i
    have h : A.forwardTime (C.side (y,i)) = j.val := by
      apply (A.J.strict (A.D.V.v (C.side (y,i)))).injective
      dsimp only
      rw [A.forwardEq,ht,hw _ hy,A.J.vert.fixed _ _ (.inl (le_abs_self _))]
      exact eq.symm
    unfold push
    rw [h]
    exact mv j

theorem start {x} (hx : H.h x = a) : A.push x = x := by
  have h : A.forwardTime x = H.h x := by
    apply (A.J.strict (A.D.V.v x)).injective
    dsimp only
    rw [A.forwardEq,hx,A.J.left]
    simp [affine]
  rw [push,h,H.flow.stay]

end Cut

variable {K : Height C}
namespace EndMap
variable (S : Stretch H K a b a c)

include S
theorem last : affine a b a c b = c := by
  have h := S.small
  simp [affine,(sub_pos.mpr h).ne']

theorem upper {x} (h : x ∈ level H.h b) : x ∈ slab H.h a b :=
  show H.h x ∈ Icc a b by rw [show H.h x = b from h]; exact right_mem_Icc.mpr S.small.le

theorem lower {y} (h : y ∈ level K.h c) : y ∈ slab K.h a c :=
  show K.h y ∈ Icc a c by rw [show K.h y = c from h]; exact right_mem_Icc.mpr S.large.2.1.le

theorem target {x} (h : x ∈ level H.h b) : S.F x ∈ level K.h c :=
  (S.time x (upper S h)).trans ((congrArg (affine a b a c) (show H.h x = b from h)).trans (last S))

theorem source {y} (h : y ∈ level K.h c) : S.G y ∈ level H.h b := by
  have e := S.time _ (S.toSmall (lower S h))
  rw [S.fg (lower S h)] at e
  exact (Data.increasing S.small S.large.2.1).injective
    (e.symm.trans ((show K.h y = c from h).trans (last S).symm))

def top : level H.h b ≃ₜ level K.h c where
  toFun x := ⟨_,target S x.property⟩
  invFun y := ⟨_,source S y.property⟩
  left_inv x := Subtype.ext (S.gf (upper S x.property))
  right_inv y := Subtype.ext (S.fg (lower S y.property))
  continuous_toFun := (S.cf.comp_continuous continuous_subtype_val
    (fun x => upper S x.property)).subtype_mk _
  continuous_invFun := (S.cg.comp_continuous continuous_subtype_val
    (fun y => lower S y.property)).subtype_mk _

theorem identifies : Identifies H K b c (top S) := by
  refine ⟨Carries.of_matchesAt ?_,?_⟩
  · intro z n U f y _
    exact (S.plot (Subtype.val ∘ f) y (fun t => upper S (f t).property)).symm
  obtain ⟨w,h⟩ := S.side
  refine ⟨w,fun p hp s t hs ht x hx => ?_⟩
  change S.F x.val = _
  rw [hx]
  exact h p hp s t (by rw [hs]; exact right_mem_Icc.mpr S.small.le)
    (by rw [hs,ht,last S])

end EndMap

theorem shorten (P : Piece H a b k j) :
    ∃ (K : Height C) (c : ℝ) (S : Stretch H K a b a c),
      c < b ∧ (∀ x ∈ level H.h a, S.F x = x) ∧ regular C K.h c b ∧
      SameLevels H K 0 a ∧ SameLevels H K b 1 := by
  obtain ⟨ha,ab,hb⟩ := P.interval
  obtain ⟨z,hz,_,only⟩ := P.critical
  have tm := P.time z
  rw [hz] at tm
  simp [QuadraticData.f] at tm
  have ap : a < H.h (P.inner z) := by linarith
  have pb : H.h (P.inner z) < b := by linarith
  have mem : P.inner z ∈ slab H.h a b := ⟨ap.le,pb.le⟩
  obtain ⟨c,ac,cb⟩ := exists_between ab
  obtain ⟨A⟩ := cutExists ha hb ap pb ((only _ mem).mpr rfl)
    (fun x hx => (only x hx).mp) ac cb
  obtain ⟨K,e⟩ := A.height
  refine ⟨K,c,A.stretch e,cb,fun _ h => A.start h,?_,?_,?_⟩
  · rw [e]
    intro x hx crit
    have h : x ∈ slab H.h a b := by
      rw [← A.J.slabEq A.D.V]
      exact ⟨ac.le.trans hx.1,hx.2⟩
    have same := (only x h).mp ((A.crit x).mp crit)
    subst x
    have center : A.push (P.inner z) = P.inner z :=
      (A.forwardPass.laws mem).2.2.2.2 ((only _ mem).mpr rfl)
    have t := A.time mem
    rw [center] at t
    have lt := Data.increasing ab ac pb
    rw [← t,EndMap.last (A.stretch e)] at lt
    exact lt.not_ge hx.1
  · intro t ht
    rw [e]
    exact ⟨A.J.levels A.D.V (.inl ht.2),fun x hx =>
      A.J.germ A.D.V (.inl ((show H.h x = t from hx).le.trans ht.2))⟩
  intro t ht
  rw [e]
  exact ⟨A.J.levels A.D.V (.inr ht.1),fun x hx =>
    A.J.germ A.D.V (.inr (ht.1.trans (show H.h x = t from hx).ge))⟩

variable {n : ℕ} {g : Rel C} {U : Set (Sheet C k j)} {B : Set (Sheet C j k)}
theorem increasing (L : Layer H k j a b n g U B) : a ≤ b := by
  induction L with
  | empty => exact le_rfl
  | one P => exact P.interval.2.1.le
  | join _ _ _ l r => exact l.trans r

theorem retain (L : Layer H k j a b n g U B) (same : SameLevels H K a b) :
    Layer K k j a b n g U B := by
  induction L with
  | empty a =>
    rw [← (same a ⟨le_rfl,le_rfl⟩).1]
    exact .empty a
  | one P =>
    obtain ⟨Q,f,w,h⟩ := P.retain same
    rw [← h,← f,← w]
    exact .one Q
  | @join a b c n m g h A B D E L R sep l r =>
    have ab := increasing L
    have bc := increasing R
    exact .join (l (same.restrict le_rfl bc)) (r (same.restrict ab le_rfl))
      (fun y hy => sep y (by rw [← (same b ⟨ab,bc⟩).1]; exact hy))

def Vacant (a b : ℝ) (n : ℕ) (g : Rel C) (B : Set (Sheet C j k)) :=
  a = b ∧ n = 0 ∧ B = ∅ ∧ ∀ x y, g x y → x = y

structure ShortLayer (H : Height C) (k j : ℕ) (a b : ℝ) (n : ℕ) (g : Rel C)
    (B : Set (Sheet C j k)) where
  K : Height C
  cut : ℝ
  map : C.W.X → C.W.X
  top : level H.h b ≃ₜ level K.h cut
  exactTop : ∀ x, (top x).val = map x.val
  idTop : Identifies H K b cut top
  gap : cut < b
  reg : regular C K.h cut b
  before : SameLevels H K 0 a
  after : SameLevels H K b 1
  graph : Rel C
  feet : Set (Sheet C k j)
  faces : Set (Sheet C j k)
  layer : Layer K k j a cut n graph feet faces
  send : ∀ x y, g x y → graph x (map y)
  free : ∀ f ∈ B, map ∘ f ∈ faces

theorem shortLayer (L : Layer H k j a b n g U B) (ha : 0 ≤ a) :
    Vacant a b n g B ∨ Nonempty (ShortLayer H k j a b n g B) := by
  induction L with
  | empty => exact .inl ⟨rfl,rfl,rfl,fun _ _ h => h.2⟩
  | @one a b P =>
    obtain ⟨K,c,S,cb,start,reg,before,after⟩ := shorten P
    refine .inr ⟨⟨K,c,S.F,EndMap.top S,fun _ => rfl,EndMap.identifies S,cb,
      reg,before,after,_,_,_,.one (S.piece P),?_,?_⟩⟩
    · intro x y h
      have hx : x ∈ level H.h a := by
        obtain ⟨_,_,z,e,_⟩ := h
        exact e ▸ z.1.property.1
      have e := Cubic.Padding.pushGraph S P h
      rwa [start _ hx] at e
    rintro f (rfl : f = _)
    exact (Cubic.Padding.topFace S P).symm
  | @join a b c n m g h A B D E L R sep l r =>
    have ab := increasing L
    have hb := ha.trans ab
    rcases r hb with ⟨rfl,rfl,rfl,eq⟩ | nonY
    · rcases l ha with ⟨rfl,rfl,rfl,eq'⟩ | nonX
      · refine .inl ⟨rfl,rfl,by simp,?_⟩
        rintro x z ⟨y,p,q⟩
        exact (eq' _ _ p).trans (eq _ _ q)
      obtain ⟨X⟩ := nonX
      refine .inr ⟨⟨X.K,X.cut,X.map,X.top,X.exactTop,X.idTop,X.gap,X.reg,X.before,
        X.after,_,_,_,X.layer,?_,?_⟩⟩
      · rintro x z ⟨y,p,q⟩
        rw [← eq _ _ q]
        exact X.send x y p
      rintro f (hf|⟨e,he,pass⟩)
      · exact hf.elim
      have ef : e = f := funext fun w => eq _ _ (pass w)
      rw [← ef]
      exact X.free e he
    obtain ⟨Y⟩ := nonY
    have old := retain L (Y.before.restrict ha le_rfl)
    have apart : ∀ y ∈ level Y.K.h b, (∃ x, g x y) ∨ ∃ z, Y.graph y z := by
      rw [(Y.before b ⟨hb,le_rfl⟩).1]
      intro y hy
      rcases sep y hy with u|⟨z,q⟩
      · exact .inl u
      exact .inr ⟨_,Y.send _ _ q⟩
    refine .inr ⟨⟨Y.K,Y.cut,Y.map,Y.top,Y.exactTop,Y.idTop,Y.gap,Y.reg,
      Y.before.restrict le_rfl ab,Y.after,_,_,_,.join old Y.layer apart,?_,?_⟩⟩
    · rintro x z ⟨y,p,q⟩
      exact ⟨y,p,Y.send _ _ q⟩
    rintro f (hf|⟨e,he,pass⟩)
    · exact .inl (Y.free f hf)
    exact .inr ⟨e,he,fun w => Y.send _ _ (pass w)⟩

theorem topFacts (L : Layer H k j a b n g U B) :
    (∀ x y, g x y → y ∈ level H.h b) ∧
    (∀ f ∈ B, range f ⊆ level H.h b) := by
  induction L with
  | empty => exact ⟨fun _ _ h => h.2 ▸ h.1,by simp⟩
  | one P =>
    constructor
    · rintro x y ⟨_,_,z,_,t,rfl⟩
      exact (P.height z).trans t
    simpa using P.right.2.1
  | join _ _ _ _ r =>
    constructor
    · rintro x y ⟨z,_,p⟩
      exact r.1 _ _ p
    rintro f (h|⟨e,_,p⟩)
    · exact r.2 f h
    rintro _ ⟨w,rfl⟩
    exact r.1 _ _ (p w)

theorem idLevel (eq : level H.h b = level K.h b) :
    Identifies H K b b (Homeomorph.setCongr eq) := by
  refine ⟨Carries.of_matchesAt (fun _ _ _ _ _ _ => Iff.rfl),
    H.width,fun p _ s t hs ht x hx => ?_⟩
  exact hx.trans (congrArg (fun u => C.side (p,u)) (Subtype.ext (hs.trans ht.symm)))

structure Room (T : Test W F) where
  K : Height C
  b : ℝ
  c : ℝ
  lowGraph : Rel C
  highGraph : Rel C
  feet : Set (Sheet C k (r+2))
  faces : Set (Sheet C (r+2) k)
  nextFeet : Set (Sheet C (k+1) (r+1))
  nextFaces : Set (Sheet C (r+1) (k+1))
  low : Layer K k (r+2) 0 b W.n lowGraph feet faces
  high : Layer K (k+1) (r+1) b c W.m highGraph nextFeet nextFaces
  gap : c < W.c
  reg : regular C K.h c W.c
  later : Runs K W.c 1 W.tail
  top : level H.h W.c ≃ₜ level K.h c
  topId : Identifies H K W.c c top
  middle : level H.h W.b ≃ₜ level K.h b
  midId : Identifies H K W.b b middle
  chosen : Sheet C (r+2) k
  mem : chosen ∈ faces
  belt : Sends middle F chosen
  early : Sheet C (k+1) (r+1)
  send : Sends middle T.early early
  late : Sheet C (k+1) (r+1)
  attaching : Sends top T.late late
  carried : Through highGraph early late

theorem makeRoom (T : Test W F) : Nonempty (Room T) := by
  have hb := increasing W.low
  have hf := (topFacts W.low).2 F T.chosen
  rcases shortLayer W.high hb with ⟨bc,m,_,eq⟩ | nonY
  · rcases shortLayer W.low le_rfl with ⟨_,_,no,_⟩ | nonX
    · have h := T.chosen
      rw [no] at h
      exact h.elim
    obtain ⟨X⟩ := nonX
    have late : T.late = T.early := funext fun w => (eq _ _ (T.carried w)).symm
    have top : ∃ e : level H.h W.c ≃ₜ level X.K.h X.cut,
        Identifies H X.K W.c X.cut e ∧ ∀ x, (e x).val = X.map x.val := by
      rw [← bc]
      exact ⟨X.top,X.idTop,X.exactTop⟩
    obtain ⟨e,he,ee⟩ := top
    refine ⟨⟨X.K,X.cut,X.cut,_,(fun x y => x ∈ level X.K.h X.cut ∧ x = y),_,_,∅,∅,X.layer,?_,by rw [← bc]; exact X.gap,
      by rw [← bc]; exact X.reg,W.later.retain (by rw [← bc]; exact X.after),
      e,he,X.top,X.idTop,_,X.free F T.chosen,?_,X.map ∘ T.early,?_,
      X.map ∘ T.late,?_,?_⟩⟩
    · rw [m]; exact .empty _
    · exact fun p => ⟨⟨_,hf (mem_range_self p)⟩,rfl,X.exactTop _⟩
    · exact fun p => ⟨⟨_,T.marked.2.1 (mem_range_self p)⟩,rfl,X.exactTop _⟩
    · exact fun p => ⟨⟨_,T.framed.2.1 (mem_range_self p)⟩,rfl,ee _⟩
    intro p
    let x : level H.h W.b := ⟨_,T.marked.2.1 (mem_range_self p)⟩
    exact ⟨by change X.map x.val ∈ _; rw [← X.exactTop]; exact (X.top x).property,by rw [late]⟩
  obtain ⟨Y⟩ := nonY
  have old := retain W.low Y.before
  have e := (Y.before W.b ⟨hb,le_rfl⟩).1.symm
  refine ⟨⟨Y.K,W.b,Y.cut,_,_,_,_,_,_,old,Y.layer,Y.gap,Y.reg,W.later.retain Y.after,
    Y.top,Y.idTop,_,idLevel e,F,T.chosen,?_,T.early,?_,Y.map ∘ T.late,?_,
    fun p => Y.send _ _ (T.carried p)⟩⟩
  · exact fun p => ⟨⟨_,hf (mem_range_self p)⟩,rfl,rfl⟩
  · exact fun p => ⟨⟨_,T.marked.2.1 (mem_range_self p)⟩,rfl,rfl⟩
  exact fun p => ⟨⟨_,T.framed.2.1 (mem_range_self p)⟩,rfl,Y.exactTop _⟩

theorem identifyChange {J : Height C} {e : level H.h a ≃ₜ level K.h b}
    (h : Identifies H K a b e) (eq : level K.h b = level J.h b) :
    Identifies H J a b (e.trans (Homeomorph.setCongr eq)) := by
  obtain ⟨he,r,s⟩ := h
  exact ⟨Carries.of_matchesAt (fun z n U f x hx => he.1 z n U f x hx),r,s⟩

/-- The remaining local construction has no preceding or subsequent handles
as inputs. All coordinates of the bottom footprint are prescribed. -/
structure LocalPair (K : Height C) (a b : ℝ) (w : Sheet C (k+1) (r+1)) where
  J : Height C
  t : ℝ
  P : Piece J a t (k+1) (r+1)
  Q : Piece J t b (k+2) r
  before : SameLevels K J 0 a
  after : SameLevels K J b 1
  foot : P.foot = w
  chart : V d → level J.h a
  ball : openProduct (ambient id) (plotsOn C _) chart
  inside : range P.foot ⊆ range (Subtype.val ∘ chart)
  link : ∀ p, Q.foot p ∈ range P.free ∨ ∃ x, P.graph (chart x).val (Q.foot p)
  once : Once P Q

variable {T : Test W F}

theorem assemble (R : Room T) (D : LocalPair R.K R.c W.c R.late) :
    Nonempty (MarkedBirth T) := by
  have hb := increasing R.low
  have bc := increasing R.high
  have eqb := (D.before R.b ⟨hb,bc⟩).1.symm
  have eqc := (D.before R.c ⟨hb.trans bc,le_rfl⟩).1.symm
  refine ⟨⟨D.J,R.b,R.c,D.t,W.c,_,_,_,_,_,_,
    retain R.low (D.before.restrict le_rfl bc),
    retain R.high (D.before.restrict hb le_rfl),D.P,D.Q,R.later.retain D.after,
    D.chart,D.ball,D.inside,D.link,D.once,_,identifyChange R.topId eqc,?_,
    _,identifyChange R.midId eqb,R.chosen,R.mem,R.belt,R.early,R.send,?_⟩⟩
  · rw [D.foot]; exact R.attaching
  rw [D.foot]; exact R.carried

theorem roomDisk (R : Room T) :
    ∃ L : V (r+1) ≃L[ℝ] (ℝ × V r), ∀ ε : ℝ, 0 < ε →
      ∃ (φ : V (k+1) × V r → level R.K.h R.c) (s : ℝ),
        openProduct (ambient id) (plotsOn C _) φ ∧ 0 < s ∧ s < ε ∧
        ∀ p, R.late p = (φ ((1-(L (s • p.2.val)).1) • p.1.val,
          (L (s • p.2.val)).2)).val := by
  obtain ⟨L,h⟩ := fullDisk T
  refine ⟨L,fun ε hε => ?_⟩
  obtain ⟨φ,s,op,hs,lt,eq⟩ := h ε hε
  refine ⟨R.top ∘ φ,s,⟨R.top.isOpenEmbedding.comp op.1,?_⟩,hs,lt,?_⟩
  · intro z n U f y hy
    exact (op.2 _ n U f y hy).trans (R.topId.1.1 _ n U (φ ∘ f) y rfl)
  intro p
  obtain ⟨x,hx,ex⟩ := R.attaching p
  exact ex.symm.trans (congrArg (fun v => (R.top v).val) (Subtype.ext (hx.trans (eq p))))

/-- A local construction valid for sufficiently small positive normal
scales suffices. The input slab may end at the outgoing boundary. -/
def localType : Prop :=
  ∀ {d k r : ℕ} {C : Region.{u} d} (K : Height C) (a b : ℝ),
    6 ≤ d+1 → 1 ≤ k → k ≤ d+1-4 → k+1+r = d →
    0 ≤ a → a < b → b ≤ 1 → regular C K.h a b →
    ∀ L : V (r+1) ≃L[ℝ] (ℝ × V r), ∃ ε : ℝ, 0 < ε ∧
    ∀ (φ : V (k+1) × V r → level K.h a) (s : ℝ),
      openProduct (ambient id) (plotsOn C _) φ → 0 < s → s < ε →
      Nonempty (LocalPair (k := k) (r := r) K a b (fun p =>
        (φ ((1-(L (s • p.2.val)).1) • p.1.val,(L (s • p.2.val)).2)).val))

theorem ofLocal (h : localType.{u}) : birthType.{u} := by
  intro d k r C H W F T hd hk hi
  obtain ⟨R⟩ := makeRoom T
  obtain ⟨L,chart⟩ := roomDisk R
  have dim := (dimLayer W.low).resolve_left (fun h => by
    have m := T.chosen
    rw [h] at m
    exact m)
  obtain ⟨ε,hε,install⟩ := h R.K R.c W.c hd hk hi (by omega)
    ((increasing R.low).trans (increasing R.high)) R.gap W.later.increasing R.reg L
  obtain ⟨φ,s,op,hs,lt,eq⟩ := chart ε hε
  have pair := install φ s op hs lt
  rw [← funext eq] at pair
  exact pair.elim (assemble R)


/-- Choose the birth in the component of the prescribed disk center. The
unchanged bottom level identifies the original chart with a chart for the
new height. Transport keeps both the crossing and the entire linking wall. -/
theorem localPair : localType.{u} := by
  intro d k r C K a b hd hk hi dim ha ab hb reg L
  obtain ⟨ε,hε,move⟩ := BirthTransport.transport (C := C) hd hk hi dim L
  refine ⟨ε,hε,?_⟩
  intro φ s op hs small
  obtain ⟨J,t,P,Q,before,after,once,⟨χ,ball,inside,link⟩,ψ,L₀,hψ,germ,z,hz,path⟩ :=
    BirthBall.linked K a b hd hk hi dim ha ab hb reg (φ 0)
  let e : level K.h a ≃ₜ level J.h a :=
    Homeomorph.setCongr (before a ⟨ha,le_rfl⟩).1.symm
  have chart : openProduct (ambient id) (plotsOn C _) (e ∘ φ) :=
    ⟨e.isOpenEmbedding.comp op.1,fun x n U f y hy => op.2 x n U f y hy⟩
  have center : z = (e ∘ φ) 0 := Subtype.ext hz
  rw [center] at path
  obtain ⟨P',Q',χ',once',ball',inside',link',foot⟩ :=
    move J ha P.interval.2.1 Q.interval.2.1 hb P Q once χ ball inside link
      ψ L₀ hψ germ (e ∘ φ) chart path s hs small
  exact ⟨⟨J,t,P',Q',before,after,funext foot,χ',ball',inside',link',once'⟩⟩

end Recut

namespace Cubic
open Recut

/-- Forgetting the markings also allows insertion without the dimension
inequalities used to transport the specified framing. -/
theorem unmarked {T : Test W F} (R : Room T) :
    ∃ (J : Height C) (t : ℝ) (_P : Piece J R.c t (k+1) (r+1))
      (_Q : Piece J t W.c (k+2) r),
      Layer J k (r+2) 0 R.b W.n R.lowGraph R.feet R.faces ∧
      Layer J (k+1) (r+1) R.b R.c W.m R.highGraph R.nextFeet R.nextFaces ∧
      Runs J W.c 1 W.tail ∧ SameLevels R.K J 0 R.c ∧ SameLevels R.K J W.c 1 := by
  have hb := increasing R.low
  have bc := increasing R.high
  have hc := hb.trans bc
  have hu := W.later.increasing
  obtain ⟨_,h⟩ := roomDisk R
  obtain ⟨φ,_,_,_,_,_⟩ := h 1 one_pos
  have dim := (dimLayer W.low).resolve_left (fun h => by
    have m := T.chosen
    rw [h] at m
    exact m)
  obtain ⟨J,t,P,Q,before,after,_⟩ := crossed hc R.gap hu R.reg (φ 0) (show k+1+r = d by omega)
  exact ⟨J,t,P,Q,retain R.low (before.restrict le_rfl bc),
    retain R.high (before.restrict hb le_rfl),R.later.retain after,before,after⟩

end Cubic

/-- Insert the local pair before reordering, retaining the chosen belt,
the early test and the prescribed parametrization of the late test. -/
theorem birth : birthType.{u} := Recut.ofLocal Recut.localPair

end IndexGeometry.TOP08.TestMarkedBirth
