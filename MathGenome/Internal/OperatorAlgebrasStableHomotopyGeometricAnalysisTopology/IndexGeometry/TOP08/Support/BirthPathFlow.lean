import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BirthPathFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideTracePieces

noncomputable section
namespace IndexGeometry.TOP08.BirthPathFlow
open JointTopology HandleData MorseData SideMorse Set Filter Topology SmoothManifolds
open SideMorse.Trace SideMorse.Transport SmoothHandle.Gluing HandleBlock
universe u
set_option maxHeartbeats 1200000
variable {d : ℕ} {C : Region.{u} d} {J : Height C}
variable (O : Set C.W.X) (move : C.W.X → ℝ → C.W.X)
    (openTube : IsOpen O) (move_zero : ∀ x ∈ O, move x 0 = x)
    (move_plot : ∀ {n} {S : Set (ModelData.Euclidean n)} (h : S → C.W.X) (t : S → ℝ) (x : S),
      charts C.W.smooth S h x → ambient id S t x → h x ∈ O → t x = 0 →
      charts C.W.smooth S (fun y => move (h y) (t y)) x)

variable (B : InteriorField C J.h)

include openTube move_zero move_plot in
theorem insert {χ : C.W.X → ℝ} (sc : IsSmoothReal C.W.smooth χ)
    (supp : ModelData.sectionSupport χ ⊆ O) (P : Shift B.E) :
    ∃ Q : Shift B.E, (∀ x, χ x.val = 0 → ∀ t, Q.q x t = P.q x t) ∧
      ∀ x y : Transport.core C J.h, χ x.val = 1 →
        ∀ t, move x.val t = y.val → Q.q x t = y := by
  classical
  let W := Transport.core C J.h
  let f := fun (x : W) (t : ℝ) => move x.val (χ x.val*t)
  let g := fun (x : W) (t : ℝ) => if h : χ x.val ≠ 0 ∧ f x t ∈ W then
      (⟨_,h.2⟩ : W) else x
  have off (x : W) (h : χ x.val = 0) (t : ℝ) : g x t = x := by simp [g,h]
  have on' (x : W) (hx : x.val ∈ O) t (h : f x t ∈ W) :
      (g x t).val = f x t := by
    by_cases z : χ x.val = 0
    · rw [off x z]; unfold f; rw [z,zero_mul,move_zero _ hx]
    simp [g,z,h]
  have stay (x : W) : g x 0 = x := by
    by_cases z : χ x.val = 0
    · exact off x z _
    have hx := supp (subset_closure z)
    have he : f x 0 = x.val := by unfold f; rw [mul_zero,move_zero _ hx]
    exact Subtype.ext ((on' x hx 0 (he.symm ▸ x.property)).trans he)
  refine ⟨⟨fun x t => P.q (g x t) ((1-χ x.val)*t),
    fun x => by rw [stay,mul_zero,P.zero],?_⟩,?_,?_⟩
  · intro n S u t z hu ht tz
    have cg := (B.plots S u z).mp hu
    have times := Radial.timePlots (C := C) (g := fun y => (u y).val) sc cg ht
    apply P.plot (fun y => g (u y) (t y)) _ z _ times.2 (by rw [tz,mul_zero])
    apply (B.plots S _ z).mpr
    by_cases hz : (u z).val ∈ O
    · have cp := move_plot (fun y => (u y).val) _ z cg times.1 hz (by rw [tz,mul_zero])
      have m : f (u z) (t z) ∈ W := by
        unfold f; rw [tz,mul_zero,move_zero _ hz]; exact (u z).property
      apply plot_congr (C := C) cp
      filter_upwards [cg.1.eventually (openTube.eventually_mem hz),
        cp.1.eventually ((coreOpen J.morse.1).eventually_mem m)] with y i j
      exact (on' _ i _ j).symm
    apply plot_congr (C := C) cg
    have h : (u z).val ∉ ModelData.sectionSupport χ := fun h => hz (supp h)
    filter_upwards [cg.1.eventually (isClosed_closure.isOpen_compl.mem_nhds h)] with y hy
    have e : χ (u y).val = 0 := by by_contra ne; exact hy (subset_closure ne)
    exact congrArg Subtype.val (off _ e _).symm
  · intro x h t; dsimp only; rw [off x h,h,sub_zero,one_mul]
  · intro x y h t e
    have hx := supp (subset_closure (show χ x.val ≠ 0 by simp [h]))
    have eq : f x t = y.val := by unfold f; rw [h,one_mul,e]
    dsimp only
    rw [h,sub_self,zero_mul,P.zero]
    exact Subtype.ext ((on' x hx t (by rw [eq]; exact y.property)).trans eq)

/-- A compact modification away from the boundary may be made after
choosing the widths of the strips for the marked trajectories. -/
theorem compact_change {K : Set C.W.X} (cp : IsCompact K) (sub : K ⊆ Transport.core C J.h)
    (goal : Shift B.E → Prop)
    (modify : ∀ P : Shift B.E, ∃ Q : Shift B.E, goal Q ∧
      ∀ x, x.val ∉ K → ∀ t, Q.q x t = P.q x t) :
    ∃ (w : Radius) (Q : Shift B.E), Strips C J.h w ∧ (corrected B Q).Adapted w ∧ goal Q := by
  obtain ⟨i,ei⟩ := C.escape K cp
  obtain ⟨j,ej⟩ := gap J.morse.1 J.bounds J.bottom J.top cp (fun _ hx => (sub hx).2)
  have low (p) (hp : p.2.val < J.width.val) : J.h (C.left.j p) = p.2.val :=
    ((J.ends ⟨p.2.val,p.2.property.1,(hp.trans J.width.property.2).le⟩ hp).1 p.1 p.2 rfl).1
  have high (p) (hp : p.2.val < J.width.val) : J.h (C.right.j p) = 1-p.2.val :=
    ((J.ends ⟨p.2.val,p.2.property.1,(hp.trans J.width.property.2).le⟩ hp).2 p.1 p.2 rfl).1
  obtain ⟨a,ha,S⟩ := stripsExist (C := C) (f := J.h) (r := J.width) low high
    (fun p hp => (J.side p.1 hp p.2).1)
  let D := S.shrink (min_le_left a (min i j))
  obtain ⟨w,χ,hw,sm,o,z,reg⟩ := cutoff D J.morse.1 J.bounds J.bottom J.top J.finite J.interior
  obtain ⟨P,resp⟩ := shiftExists B D J.morse.1 J.bounds J.bottom J.top hw sm o z
  obtain ⟨Q,g,agree⟩ := modify P
  have m := hw.trans (min_le_right _ _)
  have wi : w.val ≤ i.val := m.trans (min_le_left _ _)
  have wj : w.val ≤ j.val := m.trans (min_le_right _ _)
  have wh : w.val ≤ J.width.val := hw.trans ((min_le_left _ _).trans ha)
  refine ⟨w,Q,D.shrink hw,adapted B Q ?_ (D.shrink hw) J.bounds J.bottom J.top reg
    (fun p hp => (J.side p.1 (hp.trans_le wh) p.2).2.1),g⟩
  intro x y t mark
  refine Eq.trans (agree x ?_ _) (resp _ _ _ mark)
  intro hx
  obtain ⟨l,u⟩ := ej _ hx
  generalize x.val = X, y.val = Y at *
  cases mark with
  | low p v r hv hr =>
    rw [low _ (hv.trans_le wh)] at l
    exact hv.not_ge (wj.trans l)
  | high p v r hv hr =>
    rw [high _ (hv.trans_le wh),sub_sub_cancel] at u
    exact hv.not_ge (wj.trans u)
  | vertical p hp v r => exact ei _ (hp.trans_le wi) hx

variable {i j : ℕ} {x₀ : C.W.X} (L : LocalModel C.W.smooth J.h x₀ i j)

def rimRule (K : Set C.W.X) (Q : Shift B.E) :=
  ∀ x y : Transport.core C J.h, x.val ∈ K → y.val ∈ L.e.source →
    ∀ t, Radial.slide (L.e x.val,t) = L.e y.val → Q.q x t = y

def pathRule (K : Set C.W.X) (Q : Shift B.E) :=
  ∀ x y : Transport.core C J.h, x.val ∈ K →
    ∀ t, move x.val t = y.val → Q.q x t = y

include openTube move_zero move_plot in
theorem joint {R K : Set C.W.X} (cr : IsCompact R) (ck : IsCompact K)
    (sr : R ⊆ Radial.annulus L ∩ Transport.core C J.h)
    (sk : K ⊆ O ∩ Transport.core C J.h) (dis : Disjoint K R) :
    ∃ (w : Radius) (Q : Shift B.E), Strips C J.h w ∧ (corrected B Q).Adapted w ∧
      rimRule B L R Q ∧ pathRule move B K Q := by
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨ρ,⟨sρ,_,⟨_,_,rρ,hρ⟩,supρ⟩,cρ⟩ :=
    exists_compactly_supported_smooth_cutoff C.W.smooth _ _ cr
      ((Radial.openAnnulus L).inter (coreOpen J.morse.1)) sr
  obtain ⟨χ,⟨sχ,_,⟨_,_,kχ,hχ⟩,supχ⟩,cχ⟩ :=
    exists_compactly_supported_smooth_cutoff C.W.smooth K _
      ck ((openTube.inter (coreOpen J.morse.1)).inter cr.isClosed.isOpen_compl)
      (subset_inter sk (disjoint_left.mp dis))
  obtain ⟨T,tz,tm⟩ := Radial.shift L B sρ (supρ.trans inter_subset_left)
  apply compact_change B (cρ.union cχ) (union_subset (supρ.trans inter_subset_right)
    (supχ.trans (inter_subset_left.trans inter_subset_right)))
  intro P
  let F : Shift B.E := {
    q := fun x t => P.q (T.q x t) ((1-ρ x.val)*t)
    zero := fun x => by rw [mul_zero,P.zero,T.zero]
    plot := fun g t x hg ht hx => P.plot _ _ x (T.plot g t x hg ht hx)
      (Radial.timePlots (C := C) sρ (g := fun y => (g y).val)
        ((B.plots _ g x).mp hg) ht).2 (by rw [hx,mul_zero]) }
  obtain ⟨Q,off,on'⟩ := insert O move openTube move_zero move_plot B sχ (supχ.trans (inter_subset_left.trans inter_subset_left)) F
  refine ⟨Q,⟨?_,fun x y hx => on' x y (hχ (kχ hx))⟩,?_⟩
  · intro x y hx hy t e
    have z : χ x.val = 0 := by
      by_contra h
      exact (supχ (subset_closure h)).2 hx
    rw [off x z]
    change P.q _ _ = _
    rw [hρ (rρ hx),sub_self,zero_mul,P.zero]
    exact tm x y (hρ (rρ hx)) hy t e
  · intro x h t
    have a : χ x.val = 0 := by by_contra ne; exact h (.inr (subset_closure ne))
    have b : ρ x.val = 0 := by by_contra ne; exact h (.inl (subset_closure ne))
    rw [off x a]
    simp only [F,tz x b,b,sub_zero,one_mul]

open Radial QuadraticData IntegralCurveData
variable {a b : ℝ}

def lines (Q : Shift B.E) (f : ℝ → C.W.X) (a b : ℝ) : Prop :=
  ∃ l h, l < a ∧ b < h ∧ ContinuousOn f (Ioo l h) ∧
    (∀ t ∈ Ioo l h, J.h (f t) = t) ∧
    ∃ r : ∀ t ∈ Ioo l h, f t ∈ Transport.core C J.h,
    ∀ t (ht : t ∈ Ioo l h) s (hs : s ∈ Ioo l h),
      Q.q ⟨f t,r t ht⟩ (s-t) = ⟨f s,r s hs⟩

theorem follow_lines {w : Radius} {Q : Shift B.E} (S : Strips C J.h w)
    (ad : (corrected B Q).Adapted w) :
    ∃ D : Travel J, ∀ f a b, lines B Q f a b →
      ∀ v ∈ Icc a b, ∀ y ∈ Icc a b, D.m (f v) y = f y := by
  classical
  obtain ⟨D,tr⟩ := travel (corrected B Q) S ad
  refine ⟨D,?_⟩
  rintro f a b ⟨l,h,la,bh,cf,hf,r,along⟩ v hv y hy
  let I := Ioo (l-v) (h-v)
  have mem (t) : t ∈ I ↔ v+t ∈ Ioo l h := by
    simp only [I,mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have iz : (0:ℝ) ∈ I := (mem _).mpr (by rw [add_zero]; exact Icc_subset_Ioo la bh hv)
  have iy : y-v ∈ I := (mem _).mpr (by rw [add_sub_cancel]; exact Icc_subset_Ioo la bh hy)
  let γ : ℝ → Transport.core C J.h := fun t => if e : t ∈ I then
    ⟨_,r _ ((mem t).mp e)⟩ else ⟨_,r v (Icc_subset_Ioo la bh hv)⟩
  have val (t) (e : t ∈ I) : (γ t).val = f (v+t) := by simp [γ,e]
  have cg : ContinuousOn γ I := by
    apply IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
    exact (cf.comp (continuous_const.add continuous_id).continuousOn
      (show MapsTo (fun t => v+t) I (Ioo l h) from fun t => (mem t).mp)).congr
      (fun t ht => val t ht)
  have tm (t) (e : t ∈ I) : J.h (γ t).val = v+t := (congrArg J.h (val t e)).trans
    (hf _ ((mem t).mp e))
  have ic := integral B Q (I := I) isOpen_Ioo γ cg v tm (by
    intro t ht s hs
    simp only [γ,dite_eq_left ht,dite_eq_left hs,← add_sub_add_left_eq_sub s t v]
    exact along _ ((mem t).mp ht) _ ((mem s).mp hs))
  have e := tr ⟨⟨I,⟨0,iz⟩,ordConnected_Ioo⟩,isOpen_Ioo⟩ γ iz ic _ iy
  rw [tm _ iz,val _ iz,val _ iy,add_zero,add_sub_cancel] at e
  exact e

theorem widen {P : ℝ → Prop} (ab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, P s) :
    ∃ l u, l < a ∧ b < u ∧ ∀ t ∈ Ioo l u, P t := by
  obtain ⟨l,v,i,m⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h a (left_mem_Icc.mpr ab))
  obtain ⟨w,u,j,n⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h b (right_mem_Icc.mpr ab))
  refine ⟨l,u,i.1,j.2,fun t ht => ?_⟩
  rcases le_total t a with ta|at'
  · exact m ⟨ht.1,ta.trans_lt i.2⟩
  rcases le_total t b with tb|bt
  · exact (h t ⟨at',tb⟩).self_of_nhds
  exact n ⟨j.1.trans_le bt,ht.2⟩

theorem thick {K U : Set C.W.X} (ck : IsCompact K) (op : IsOpen U) (sub : K ⊆ U) :
    ∃ R, IsCompact R ∧ R ⊆ U ∧ K ⊆ interior R := by
  obtain ⟨χ,⟨_,_,⟨V,o,kv,one⟩,supp⟩,cp⟩ :=
    exists_compactly_supported_smooth_cutoff C.W.smooth K U ck op sub
  exact ⟨_,cp,supp,kv.trans (interior_maximal (fun x hx =>
    subset_closure (show χ x ≠ 0 by rw [one hx]; norm_num)) o)⟩

theorem rayLines {Q : Shift B.E} {R : ℝ} {K : Set C.W.X}
    (hR : 0 < R) (ab : a ≤ b) (u : Rim i j)
    (fit : ∀ v ∈ Icc a b, recover (dirs u,v-J.h x₀,R) ∈ L.e.target)
    (inside : ∀ v ∈ Icc a b, ray L R u v ∈ interior K)
    (reg : K ⊆ Transport.core C J.h) (rule : rimRule B L K Q) :
    lines B Q (ray L R u) a b := by
  let z := fun v : ℝ => recover (dirs u,v-J.h x₀,R)
  have cz : Continuous z :=
    (Quadratic.smooth_recover i j).continuousOn.comp_continuous
      (continuous_const.prodMk ((continuous_id.sub continuous_const).prodMk continuous_const))
      (fun _ => hR)
  have cr (v) (h : z v ∈ L.e.target) : ContinuousAt (ray L R u) v :=
    (L.e.symm.continuousAt h).comp cz.continuousAt
  obtain ⟨l,h,la,bh,good⟩ := widen
    (P := fun v => z v ∈ L.e.target ∧ ray L R u v ∈ interior K) ab (by
      intro v hv
      exact (cz.continuousAt.eventually (L.e.open_target.eventually_mem (fit v hv))).and
        ((cr v (fit v hv)).eventually (isOpen_interior.eventually_mem (inside v hv))))
  have mem (v) (hv : v ∈ Ioo l h) := interior_subset (good v hv).2
  refine ⟨l,h,la,bh,fun v hv => (cr v (good v hv).1).continuousWithinAt,
    fun v hv => onRay L u hR (good v hv).1,fun v hv => reg (mem v hv),?_⟩
  intro t ht s hs
  apply rule
  · exact mem t ht
  · exact L.e.map_target (good s hs).1
  · change slide (L.e (L.e.symm (z t)),s-t) = L.e (L.e.symm (z s))
    rw [L.e.right_inv (good t ht).1,L.e.right_inv (good s hs).1]
    change recover ((QuadraticData.coords (z t)).1,(QuadraticData.coords (z t)).2.1 + (s-t),
      (QuadraticData.coords (z t)).2.2) = z s
    simp only [z,Quadratic.coords_recover u _ R hR]
    congr 2
    ring

theorem exists_prescribed : existsType.{u} := by
  intro d i q C H p _dim _idx M t s A B ht hs l b ha lo ab hi hb only fit
    F T Y dis level cp O g op zero plot motion
  let := C.W.smooth.topologicalManifold.hausdorff
  have regular (x : C.W.X) (hx : H.h x ∈ Icc l b) (ne : x ≠ p) :
      x ∈ Transport.core C H.h := by
    have m := Icc_subset_Icc lo.le hi.le hx
    refine ⟨fun hc => ne (only _ m hc),?_⟩
    rw [← C.ends,← H.bottom,← H.top]
    exact fun he => he.elim (ha.trans_le m.1).ne' (m.2.trans_lt hb).ne
  have py : p ∈ Y := by
    refine ⟨0,?_,?_⟩
    · simp [block,QuadraticData.f,r,hs.le]
    · rw [smul_zero,← M.zero,M.e.left_inv M.center]
  have ts : T ⊆ O ∩ Transport.core C H.h := by
    rintro _ ⟨f,hf,v,hv,rfl⟩
    refine ⟨(motion f hf v hv).self_of_nhds.2.1,regular _ (by rwa [level f hf v hv]) ?_⟩
    exact fun e => disjoint_left.mp dis ⟨f,hf,v,hv,e⟩ py
  let R := s*t^4
  have hR : 0 < R := by unfold R; positivity
  have scale : R/t^4 = s := mul_div_cancel_right₀ _ (by positivity)
  have rf := rayFit M ht hR (by rw [scale]; exact fit)
  have ry (u : Rim i q) (v) (hv : v ∈ Icc l b) : ray M R u v ∈ Y := by
    let w := (v-H.h p)/t^2
    have t2 : 0 < t^2 := by positivity
    have e := scaledRecover ht hR u w
    rw [show t^2*w = v-H.h p from mul_div_cancel₀ _ t2.ne',scale] at e
    refine ⟨recover (dirs u,w,s),?_,congrArg M.e.symm e⟩
    have h := Quadratic.coords_recover u w s hs
    refine ⟨?_,le_of_eq (congrArg (fun z => z.2.2) h)⟩
    rw [show QuadraticData.f (recover (dirs u,w,s)) = w from congrArg (fun z => z.2.1) h]
    change v ∈ Icc (H.h p-t^2) (H.h p+t^2) at hv
    exact ⟨(le_div_iff₀ t2).mpr (by linarith [hv.1]),(div_le_iff₀ t2).mpr (by linarith [hv.2])⟩
  let Z := Rim i q × Icc l b
  let j : Z → C.W.X := fun z => ray M R z.1 z.2.val
  have ct : Continuous j := by
    have cd : Continuous (@dirs i q) := by unfold dirs; fun_prop
    have cz : Continuous (fun z : Z => (dirs z.1,z.2.val-H.h p,R)) :=
      (cd.comp continuous_fst).prodMk
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).prodMk continuous_const)
    exact M.e.symm.continuousOn.comp_continuous
      ((Quadratic.smooth_recover i q).continuousOn.comp_continuous cz (fun _ => hR))
      (fun z => rf _ _ z.2.property)
  let := HandleBlock.compactDirections i q
  have sub : range j ⊆ (annulus M ∩ Transport.core C H.h) ∩ Tᶜ := by
    rintro _ ⟨⟨u,v⟩,rfl⟩
    have hv := rf u _ v.property
    have pos : 0 < r (M.e (ray M R u v.val)) := by
      change 0 < r (M.e (M.e.symm _))
      rw [M.e.right_inv hv]
      exact hR.trans_eq (congrArg (fun z => z.2.2) (Quadratic.coords_recover u _ R hR)).symm
    refine ⟨⟨⟨M.e.map_target hv,pos⟩,regular (ray M R u v.val) ?_ ?_⟩,
      fun h => disjoint_left.mp dis h (ry u _ v.property)⟩
    · rw [onRay M u hR hv]
      exact v.property
    · intro e
      rw [e,M.zero] at pos
      simp [r] at pos
  obtain ⟨D,cd,sd,inD⟩ := thick (C := C) (isCompact_range ct)
    (((openAnnulus M).inter (coreOpen H.morse.1)).inter cp.isClosed.isOpen_compl) sub
  obtain ⟨K,ck,sk,inK⟩ := thick (C := C) cp
    ((op.inter (coreOpen H.morse.1)).inter cd.isClosed.isOpen_compl)
    (subset_inter ts (fun _ hx hy => (sd hy).2 hx))
  obtain ⟨E⟩ := interiorField (C := C) H.morse.1
  obtain ⟨w,Q,S,ad,rimQ,pathQ⟩ := joint O g op zero plot E M cd ck
    (sd.trans inter_subset_left) (sk.trans inter_subset_left)
    (disjoint_left.mpr fun _ hx => (sk hx).2)
  obtain ⟨m,tracks⟩ := follow_lines E S ad
  refine ⟨m.m,m.stay,?_,m.side,?_,?_⟩
  · intro x hx
    obtain ⟨ε,hε⟩ := m.loc x hx
    refine ⟨ε,hε.mono fun y hy => ⟨hy.time,hy.comp,hy.cont,hy.plot⟩⟩
  · intro f hf
    apply tracks f l b
    obtain ⟨a,c,al,bc,good⟩ := widen (P := fun v => ContinuousAt f v ∧
        f v ∈ interior K ∧ H.h (f v) = v ∧ ∀ e : ℝ, g (f v) e = f (v+e)) ab.le (by
      intro v hv
      have h := motion f hf v hv
      filter_upwards [h,h.self_of_nhds.1.eventually
        (isOpen_interior.eventually_mem (inK ⟨f,hf,v,hv,rfl⟩))] with x hx hK
      exact ⟨hx.1,hK,hx.2.2⟩)
    have mem (v) (hv : v ∈ Ioo a c) := interior_subset (good v hv).2.1
    refine ⟨a,c,al,bc,fun v hv => (good v hv).1.continuousWithinAt,
      fun v hv => (good v hv).2.2.1,fun v hv => (sk (mem v hv)).1.2,?_⟩
    intro v hv y hy
    apply pathQ _ _ (mem v hv)
    change g (f v) (y-v) = f y
    rw [(good v hv).2.2.2,add_sub_cancel]
  · intro u
    exact tracks (ray M R u) l b (rayLines E M hR ab.le u (rf u)
      (fun v hv => inD ⟨(u,⟨v,hv⟩),rfl⟩) (fun _ hx => (sd hx).1.2) rimQ)

end IndexGeometry.TOP08.BirthPathFlow
