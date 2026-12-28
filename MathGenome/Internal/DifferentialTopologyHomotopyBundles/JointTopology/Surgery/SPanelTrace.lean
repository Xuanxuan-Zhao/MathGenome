import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPanelMotion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SPanelTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLevelIsotopy

noncomputable section
namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {a : Framing L k q}

theorem wallThin (z : Wall k q) : range (@wall k q) ∉ 𝓝 (wall z) := by
  intro h
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt (show (0:ℝ) < 1 from zero_lt_one)
    (sub_lt_self 1 hε))
  obtain ⟨pos,near⟩ := max_lt_iff.mp ht
  have norm : ‖t • z.1.val‖ = t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,z.1.property,mul_one]
  let p : Handle k q := (⟨t • z.1.val,norm.le.trans ht'.le⟩,z.2)
  have hp : p ∈ Metric.ball (wall z) ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,by simpa [p,wall] using hε⟩
    rw [Subtype.dist_eq,dist_eq_norm]
    change ‖t • z.1.val - z.1.val‖ < ε
    rw [show t • z.1.val - z.1.val = (t-1) • z.1.val by rw [sub_smul,one_smul], norm_smul,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr ht'),
      z.1.property,mul_one,neg_sub]
    exact sub_lt_comm.mp near
  obtain ⟨x,hx⟩ := sub hp
  have e : x.1.val = t • z.1.val := congrArg (fun y : Handle k q => y.1.val) hx
  exact ht'.ne (norm.symm.trans ((congrArg _ e.symm).trans x.1.property))

theorem wallInRight (S : Step F G a) (z : Wall k q) :
    F.map (a.a z) ∈ range S.glue.rounding.left ↔
      wall z ∈ range S.glue.rounding.right := by
  let R := S.glue.rounding
  have hit : S.glue.old (F.map (a.a z)) = S.glue.block (wall z) :=
    (S.glue.meet _ _).mpr ⟨z,rfl,rfl⟩
  constructor
  · rintro ⟨p,hp⟩
    have hzero : p.2.val.1 = 0 := (R.leftFace p).mp (hp.symm ▸ (F.incl _).property)
    have hv : 0 ≤ p.2.val.2 := by
      by_contra! hn
      let j : Rim k q × angle R.radius → Y.X := R.chart ∘ Prod.map id R.change
      have oj : IsOpenEmbedding j :=
        R.product.1.comp (IsOpenEmbedding.id.prodMap R.change.isOpenEmbedding)
      let D : Set (Rim k q × angle R.radius) := {t | t.2.val.2 < 0}
      have od : IsOpen D :=
        isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
      have hj : S.glue.block (wall z) ∈ j '' D :=
        ⟨(p.1,⟨p.2.val,p.2.property.1,Or.inl p.2.property.2⟩),hn,
          (R.oldChart p).symm.trans ((congrArg S.glue.old hp).trans hit)⟩
      apply wallThin z
      apply mem_of_superset (S.glue.blockEmb.continuous.continuousAt.preimage_mem_nhds
        ((oj.isOpenMap _ od).mem_nhds hj))
      rintro b ⟨t,ht,he⟩
      have pos := t.2.property.2.resolve_right (not_le.mpr ht)
      let l : Rim k q × leftHalf R.radius := (t.1,⟨t.2.val,t.2.property.1,pos⟩)
      obtain ⟨w,_,hw⟩ := (S.glue.meet _ _).mp ((R.oldChart l).trans he)
      exact ⟨w,hw⟩
    let t : Rim k q × quadrant R.radius := (p.1,⟨p.2.val,p.2.property.1,hzero.le,hv⟩)
    exact ⟨t,S.glue.blockEmb.injective (((R.blockChart t).trans (R.oldChart p).symm).trans
      ((congrArg S.glue.old hp).trans hit))⟩
  · rintro ⟨p,hp⟩
    have hz := (R.rightWall p).mp ⟨z,hp.symm⟩
    let t : Rim k q × leftHalf R.radius := (p.1,⟨p.2.val,p.2.property.1,hz.ge⟩)
    exact ⟨t,S.glue.oldEmb.injective (((R.oldChart t).trans (R.blockChart p).symm).trans
      ((congrArg S.glue.block hp).trans hit.symm))⟩

open private convertCollar from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
open DCollar
namespace PanelTrace

private theorem faceEmb (F : Face W L) : IsEmbedding F.map := by
  obtain ⟨e,he⟩ := F.embedding.2.2.2
  have eq : F.incl = Subtype.val ∘ e := funext fun x => (he x).symm
  unfold Face.map
  rw [eq]
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)

private theorem faceTest (F : Face W L) (z : L.X) :
    matchesAt (charts L.smooth) (charts W.smooth) F.map z := by
  obtain ⟨C⟩ := DCollar.allDimensions W
  obtain ⟨J,_⟩ := DCollar.restrict (convertCollar C F.induced) L.toBody F.incl
    F.embedding F.components.isOpen
  intro n s f x _
  let g := fun y : s => (f y, (⟨0,le_rfl,J.pos⟩ : Ico (0:ℝ) J.width))
  have h := J.product.2 _ n s g x rfl
  rw [show J.j ∘ g = F.map ∘ f from funext fun y => J.base (f y)] at h
  exact (and_iff_left (show ambient Subtype.val s (Prod.snd ∘ g) x from
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩)).symm.trans h

private theorem freeEmb : IsEmbedding (@free k q) := by
  let i : HandleData.Sphere q → Disk q := fun x => ⟨x.val,x.property.le⟩
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  exact (Homeomorph.prodComm _ _).isEmbedding.comp (hi.prodMap IsEmbedding.id)

private theorem freeTest (z : Wall q k) : matchesAt (wallPlots q k) (handlePlots k q) free z := by
  intro n s f x _
  constructor <;> rintro ⟨U,op,hx,j,hj,e⟩ <;>
    exact ⟨U,op,hx,Prod.swap ∘ j,hj.snd.prodMk hj.fst,e.fun_comp Prod.swap⟩

abbrev subPlots {X : Type*} (P : Plots X) (D : Set X) : Plots D :=
  fun s f x => P s (Subtype.val ∘ f) x

abbrev timed {X : Type*} (P : Plots X) : Plots (ℝ × X) :=
  pair (ambient (id : ℝ → ℝ)) P

private theorem germs (M : Closed.{u} d) : GermPlots (timed (charts M.smooth)) := by
  intro n s f g z h
  obtain ⟨⟨U,op,hz,j,hj,e⟩,ct,p⟩ := h
  have a := ((hj.continuousOn.continuousAt (op.mem_nhds hz)).comp
    (continuousAt_subtype_val (x := z))).congr e
  refine ⟨a.prodMk_nhds ct,fun eg => ⟨⟨U,op,hz,j,hj,e.trans (eg.fun_comp Prod.fst)⟩,
    ct.congr (eg.fun_comp Prod.snd),?_⟩⟩
  intro c hc hx
  obtain ⟨V,ov,hv,l,hl,el⟩ := p c hc (by simpa only [Function.comp_apply,eg.eq_of_nhds] using hx)
  exact ⟨V,ov,hv,l,hl,el.trans ((eg.fun_comp Prod.snd).fun_comp _)⟩

section Patch
variable {X B C T : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace T]
  {P : Plots X} {Q : Plots B} {U : Plots C}
  {A : X → B} {i : C → B} {j : C → M.X} {o : T → M.X}

/-- Pull an ambient chart back to one piece of the replacement. Openness on the
other piece follows because the patch misses the common rim. -/
private theorem patch (ha : openProduct P Q A) (hi : IsEmbedding i) (hj : IsEmbedding j)
    (si : ∀ c, matchesAt U Q i c) (sj : ∀ c, matchesAt U (charts M.smooth) j c)
    (op : ∀ V, IsOpen (j ⁻¹' V) → IsOpen (o ⁻¹' V) → IsOpen V)
    {D O : Set X} (ho : IsOpen O) (mem : ∀ x, x ∈ D ↔ A x ∈ range i ∧ x ∈ O)
    (apart : ∀ x ∈ D, ∀ c, i c = A x → j c ∉ range o) :
    ∃ l : D → M.X, openProduct (subPlots P D) (charts M.smooth) l ∧
      (∀ x : D, ∃ c, i c = A x ∧ l x = j c) ∧ ∀ x, l x ∉ range o := by
  choose v hv using fun x : D => ((mem x).mp x.property).1
  have ev : i ∘ v = A ∘ Subtype.val := funext hv
  have emb : IsEmbedding v := hi.of_comp_iff.mp (ev.symm ▸
    ha.1.isEmbedding.comp IsEmbedding.subtypeVal : IsEmbedding (i ∘ v))
  have dis (x : D) := apart x x.property (v x) (hv x)
  refine ⟨j ∘ v,⟨⟨hj.comp emb,?_⟩,?_⟩,fun x => ⟨v x,hv x,rfl⟩,dis⟩
  · apply op
    · have eq : j ⁻¹' range (j ∘ v) = i ⁻¹' (A '' O) := by
        ext c
        constructor
        · rintro ⟨x,hx⟩
          exact ⟨x,((mem x).mp x.property).2,(hv x).symm.trans (congrArg i (hj.injective hx))⟩
        · rintro ⟨x,hx,e⟩
          let y : D := ⟨x,(mem x).mpr ⟨⟨c,e.symm⟩,hx⟩⟩
          exact ⟨y,congrArg j (hi.injective ((hv y).trans e))⟩
      rw [eq]
      exact (ha.1.isOpenMap _ ho).preimage hi.continuous
    · have e : o ⁻¹' range (j ∘ v) = ∅ := eq_empty_of_forall_notMem fun t ⟨x,hx⟩ =>
        dis x ⟨t,hx.symm⟩
      rw [e]
      exact isOpen_empty
  · intro x n s f z _
    have eq : A ∘ (Subtype.val ∘ f) = i ∘ (v ∘ f) := funext fun y => (hv (f y)).symm
    have h := ha.2 _ n s (Subtype.val ∘ f) z rfl
    rw [eq] at h
    exact h.trans ((si _ n s (v ∘ f) z rfl).symm.trans (sj _ n s (v ∘ f) z rfl))
end Patch

/-- Keep times zero and one and make the track stationary outside [0,2]. -/
private def clock (t : ℝ) := Real.smoothTransition (1 - (t-1)^2)

private theorem clockSmooth : ContDiff ℝ (⊤ : ℕ∞) clock :=
  Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 - (t-1)^2) by fun_prop)

section Track
variable {X : Type*} [TopologicalSpace X] {D : Set X} {P : Plots X}
  (h : ℝ → X → X) (e : (ℝ × X) ≃ₜ (ℝ × X))
  (ev : ∀ p, e p = (p.1,h p.1 p.2))
  (stable : ∀ t x, h t x ∈ D ↔ x ∈ D)

private theorem back (ev : ∀ p, e p = (p.1,h p.1 p.2)) (t : ℝ) (x : X) :
    h t (e.symm (t,x)).2 = x := by
  have a := e.apply_symm_apply (t,x)
  rw [ev,Prod.mk.injEq] at a
  simpa only [a.1] using a.2

private def restrictTrack (ev : ∀ p, e p = (p.1,h p.1 p.2))
    (stable : ∀ t x, h t x ∈ D ↔ x ∈ D) : (ℝ × D) ≃ₜ (ℝ × D) where
  toFun p := (p.1,⟨(e (clock p.1,p.2.val)).2,by
    rw [ev]
    exact (stable _ _).mpr p.2.property⟩)
  invFun p := (p.1,⟨(e.symm (clock p.1,p.2.val)).2,by
    apply (stable (clock p.1) _).mp
    rw [back h e ev]
    exact p.2.property⟩)
  left_inv := by
    rintro ⟨t,x⟩
    have a := e.symm_apply_apply (clock t,x.val)
    rw [ev] at a
    refine Prod.ext rfl (Subtype.ext ?_)
    change (e.symm (clock t,(e (clock t,x.val)).2)).2 = _
    rw [ev]
    exact congrArg Prod.snd a
  right_inv := by
    rintro ⟨t,x⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    change (e (clock t,(e.symm (clock t,x.val)).2)).2 = _
    rw [ev]
    exact back h e ev _ _
  continuous_toFun := by
    have hc := clockSmooth.continuous
    fun_prop
  continuous_invFun := by
    have hc := clockSmooth.continuous
    fun_prop

include ev stable in
private theorem restrictEval (p : ℝ × D) :
    restrictTrack h e ev stable p =
      (p.1,⟨h (clock p.1) p.2.val,(stable _ _).mpr p.2.property⟩) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact congrArg Prod.snd (ev _)

include ev stable in
private theorem restrictProduct (he : openProduct (timed P) (timed P) e) :
    openProduct (timed (subPlots P D)) (timed (subPlots P D)) (restrictTrack h e ev stable) := by
  refine ⟨(restrictTrack h e ev stable).isOpenEmbedding,?_⟩
  intro x n s f z _
  let g := fun y : s => (clock (f y).1,(f y).2.val)
  have equiv := he.2 _ n s g z rfl
  have eq : e ∘ g = fun y => (clock (f y).1,(restrictTrack h e ev stable (f y)).2.val) := by
    funext y
    rw [Function.comp_apply,ev,restrictEval]
  rw [eq] at equiv
  have tm (a : ambient (id : ℝ → ℝ) s (Prod.fst ∘ f) z) :
      ambient (id : ℝ → ℝ) s (Prod.fst ∘ g) z := by
    obtain ⟨V,o,hz,j,hj,r⟩ := a
    exact ⟨V,o,hz,clock ∘ j,clockSmooth.comp_contDiffOn hj,r.fun_comp clock⟩
  exact ⟨fun a => ⟨a.1,(equiv.mp ⟨tm a.1,a.2⟩).2⟩,
    fun a => ⟨a.1,(equiv.mpr ⟨tm a.1,a.2⟩).2⟩⟩

include ev stable in
private theorem transport (he : openProduct (timed P) (timed P) e)
    (h0 : h 0 = id) (m : X ≃ₜ X) (h1 : h 1 = m)
    {K : Set D} (cp : IsCompact K) (fix : ∀ t (x : D), x ∉ K → h t x = x)
    {l : D → M.X} (hl : openProduct (subPlots P D) (charts M.smooth) l) :
    ∃ φ : LevelPath M, (∀ x : D, ∃ y : D, y.val = m.symm x.val ∧ φ.act 1 (l y) = l x) ∧
      ∀ y, y ∉ range l → φ.act 1 y = y := by
  let := M.smooth.topologicalManifold.hausdorff
  let j := Prod.map (id : ℝ → ℝ) l
  have hj : openProduct (timed (subPlots P D)) (timed (charts M.smooth)) j := by
    refine ⟨IsOpenEmbedding.id.prodMap hl.1,?_⟩
    intro x n s f z _
    exact and_congr_right' (hl.2 _ n s (Prod.snd ∘ f) z rfl)
  have zero (x : D) : restrictTrack h e ev stable (0,x) = (0,x) := by
    rw [restrictEval]
    have c : clock 0 = 0 := by norm_num [clock,Real.smoothTransition.zero]
    exact Prod.ext rfl (Subtype.ext (by simp only [c,h0,id_eq]))
  have stat (p : ℝ × D) (hp : p ∉ Icc (0:ℝ) 2 ×ˢ K) :
      restrictTrack h e ev stable p = p := by
    rw [restrictEval]
    refine Prod.ext rfl (Subtype.ext ?_)
    by_cases hx : p.2 ∈ K
    · have ht : p.1 ∉ Icc (0:ℝ) 2 := fun ht => hp ⟨ht,hx⟩
      have c : clock p.1 = 0 := Real.smoothTransition.zero_of_nonpos (by
        simp only [mem_Icc,not_and_or,not_le] at ht
        rcases ht with ht|ht <;> nlinarith)
      change h (clock p.1) _ = _
      rw [c,h0]; rfl
    · exact fix _ _ hx
  obtain ⟨w,hw,onJ,off⟩ := extendMotion (germs M) hj (restrictTrack h e ev stable)
    (restrictProduct h e ev stable he) (isCompact_Icc.prod cp) stat
  have out (t : ℝ) (y : M.X) (hy : y ∉ range l) : w (t,y) = (t,y) :=
    off _ fun ⟨p,hp⟩ => hy ⟨p.2,congrArg Prod.snd hp⟩
  have start : (fun y => (w (0,y)).2) = id := by
    funext y
    by_cases hy : y ∈ range l
    · obtain ⟨x,rfl⟩ := hy
      exact congrArg Prod.snd ((onJ (0,x)).trans (congrArg j (zero x)))
    · exact congrArg Prod.snd (out 0 y hy)
  have eval (p : ℝ × M.X) : w p = (p.1,(w (p.1,p.2)).2) := by
    obtain ⟨t,y⟩ := p
    refine Prod.ext ?_ rfl
    change (w (t,y)).1 = t
    by_cases hy : y ∈ range l
    · obtain ⟨x,rfl⟩ := hy
      exact congrArg Prod.fst (onJ (t,x))
    · exact congrArg Prod.fst (out t y hy)
  refine ⟨⟨fun t y => (w (t,y)).2,start,w,eval,hw⟩,?_,fun y hy => congrArg Prod.snd (out 1 y hy)⟩
  intro x
  have eq : h 1 (m.symm x.val) = x.val := by rw [h1,m.apply_symm_apply]
  let y : D := ⟨m.symm x.val,(stable 1 _).mp (eq.symm ▸ x.property)⟩
  have c : clock 1 = 1 := by norm_num [clock,Real.smoothTransition.one]
  have last : restrictTrack h e ev stable (1,y) = (1,x) := by
    rw [restrictEval]
    exact Prod.ext rfl (Subtype.ext (show h (clock 1) y.val = x.val by rw [c]; exact eq))
  exact ⟨y,rfl,congrArg Prod.snd ((onJ (1,y)).trans (congrArg j last))⟩
end Track

/- Restrict to the exposed locus minus its center. The closed annulus in this
locus gives a compact spatial support for every time slice. -/
open Compression in
private theorem piece {ρ ε b : ℝ} {Z : Set Plane} (panel : Panel ρ Z)
    {B C T : Type*} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace T]
    {Q : Plots B} {U : Plots C}
    {A : Rim k q × Z → B} {i : C → B} {j : C → M.X} {o : T → M.X}
    (ha : openProduct (seamPlots k q Z) Q A) (hi : IsEmbedding i) (hj : IsEmbedding j)
    (si : ∀ c, matchesAt U Q i c) (sj : ∀ c, matchesAt U (charts M.smooth) j c)
    (op : ∀ V, IsOpen (j ⁻¹' V) → IsOpen (o ⁻¹' V) → IsOpen V)
    (apart : ∀ x : Rim k q × Z, x.2.val ≠ 0 → ∀ c, i c = A x → j c ∉ range o)
    (closed : IsClosed (A ⁻¹' range i))
    (h : ℝ → Rim k q × Z → Rim k q × Z)
    (track : ∃ e : (ℝ × Rim k q × Z) ≃ₜ (ℝ × Rim k q × Z),
      (∀ p, e p = (p.1,h p.1 p.2)) ∧ openProduct (timed (seamPlots k q Z)) (timed (seamPlots k q Z)) e)
    (h0 : h 0 = id) (m : (Rim k q × Z) ≃ₜ (Rim k q × Z)) (h1 : h 1 = m)
    (he : 0 < ε) (hb : b < ρ)
    (stat : ∀ t (x : Rim k q × Z), ‖x.2.val‖ ≤ ε ∨ b ≤ ‖x.2.val‖ → h t x = x)
    (stable : ∀ t x, A (h t x) ∈ range i ↔ A x ∈ range i) :
    ∃ φ : LevelPath M,
      (∀ c p, A p = i c → ∃ y, i y = A (m.symm p) ∧ φ.act 1 (j y) = j c) ∧
      (∀ c, i c ∉ range A → φ.act 1 (j c) = j c) ∧
      ∀ z, φ.act 1 (o z) = o z := by
  let D := {x : Rim k q × Z | A x ∈ range i ∧ x.2.val ≠ 0}
  have cont : Continuous (fun x : Rim k q × Z => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  obtain ⟨l,hl,rep,dis⟩ := patch (D := D) ha hi hj si sj op
    (isOpen_ne_fun cont (continuous_const (y := 0))) (fun _ => Iff.rfl)
    (fun x hx => apart x hx.2)
  obtain ⟨e,ev,prod⟩ := track
  have center (t : ℝ) (x : Rim k q × Z) (hx : x.2.val = 0) : h t x = x :=
    stat t x (.inl (by rw [hx,norm_zero]; exact he.le))
  have inv (t : ℝ) (x : Rim k q × Z) : h t x ∈ D ↔ x ∈ D := by
    refine and_congr (stable t x) (not_congr ⟨fun hx => ?_,fun hx => by rw [center t x hx,hx]⟩)
    have eq : (t,h t x) = (t,x) := e.injective (by rw [ev,ev]; exact Prod.ext rfl (center t _ hx))
    exact (congrArg (fun y : ℝ × Rim k q × Z => y.2.2.val) eq).symm.trans hx
  let K := {x : D | ‖x.val.2.val‖ ≤ b ∧ ε ≤ ‖x.val.2.val‖}
  have cp : IsCompact K := by
    let := compactSphere k
    let := compactSphere q
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have eq : Subtype.val '' K =
        ((univ : Set (Rim k q)) ×ˢ {z : Z | ‖z.val‖ ≤ b}) ∩
        ((A ⁻¹' range i) ∩ {x | ε ≤ ‖x.2.val‖}) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨⟨mem_univ _,hy.1⟩,y.property.1,hy.2⟩
      · rintro ⟨⟨_,hb'⟩,hx,he'⟩
        exact ⟨⟨x,hx,norm_pos_iff.mp (he.trans_le he')⟩,⟨hb',he'⟩,rfl⟩
    rw [eq]
    exact (isCompact_univ.prod (panel.compact hb)).inter_right
      (closed.inter (isClosed_le continuous_const cont.norm))
  obtain ⟨φ,onL,off⟩ := transport h e ev inv prod h0 m h1 cp
    (fun t x hx => stat t x (or_iff_not_imp_left.mpr fun a =>
      le_of_not_gt fun b' => hx ⟨b'.le,(lt_of_not_ge a).le⟩)) hl
  have outside (c : C) (hc : j c ∈ range l) : ∃ x : D, A x = i c := by
    obtain ⟨x,hx⟩ := hc
    obtain ⟨y,hy,eq⟩ := rep x
    exact ⟨x,hy.symm.trans (congrArg i (hj.injective (eq.symm.trans hx)))⟩
  refine ⟨φ,?_,fun c hc => off _ fun h' => by
    obtain ⟨x,hx⟩ := outside c h'
    exact hc ⟨x,hx⟩,fun z => off _ fun ⟨x,hx⟩ => dis x ⟨z,hx.symm⟩⟩
  intro c p hp
  by_cases hz : p.2.val = 0
  · have eq : m.symm p = p := m.symm_apply_eq.mpr (by rw [← h1,center 1 p hz])
    refine ⟨c,by rw [eq,hp],off _ fun hit => ?_⟩
    obtain ⟨x,hx⟩ := outside c hit
    exact x.property.2 ((congrArg (fun z : Rim k q × Z => z.2.val)
      (ha.1.injective (hx.trans hp.symm))).trans hz)
  let x : D := ⟨p,⟨c,hp.symm⟩,hz⟩
  obtain ⟨y,hy,act⟩ := onL x
  obtain ⟨v,hv,ey⟩ := rep y
  obtain ⟨w,hw,ex⟩ := rep x
  have wc : w = c := hi.injective (hw.trans hp)
  exact ⟨v,hv.trans (congrArg A hy),by rw [← ey,act,ex,wc]⟩

section Geometry
variable (S : Step F G a)
local notation "Xₗ" => Rim k q × leftHalf S.glue.rounding.radius
local notation "Xᵣ" => Rim k q × quadrant S.glue.rounding.radius

private theorem positiveWall (p : Xₗ) (hu : p.2.val.1 = 0) (hv : 0 ≤ p.2.val.2) :
    ∃ z, F.map (a.a z) = S.glue.rounding.left p ∧ (‖z.2.val‖ = 1 ↔ p.2.val.2 = 0) := by
  let t : Xᵣ := (p.1,⟨p.2.val,p.2.property.1,hu.le,hv⟩)
  have e : S.glue.old (S.glue.rounding.left p) = S.glue.block (S.glue.rounding.right t) :=
    (S.glue.rounding.oldChart p).trans (S.glue.rounding.blockChart t).symm
  obtain ⟨z,hz,hw⟩ := (S.glue.meet _ _).mp e
  refine ⟨z,hz,?_⟩
  have hf := S.glue.rounding.rightFree t
  rw [← hw] at hf
  exact hf

private theorem meetsWall (p : Xₗ) (z : Wall k q) (hz : F.map (a.a z) = S.glue.rounding.left p) :
    0 ≤ p.2.val.2 := by
  obtain ⟨t,ht⟩ := (wallInRight S z).mp ⟨p,hz.symm⟩
  have e : S.glue.old (S.glue.rounding.left p) = S.glue.block (S.glue.rounding.right t) :=
    (S.glue.meet _ _).mpr ⟨z,hz,ht.symm⟩
  rw [S.glue.rounding.oldChart,S.glue.rounding.blockChart] at e
  have eq := S.glue.rounding.change.injective (congrArg Prod.snd (S.glue.rounding.product.1.injective e))
  have h : p.2.val = t.2.val := congrArg Subtype.val eq
  rw [h]
  exact t.2.property.2.2

/-- The full boundary interval through a rim point stays in its clopen face. -/
private theorem inFace (p : Xₗ) (hu : p.2.val.1 = 0) : S.glue.rounding.left p ∈ range F.map := by
  let I := Ioo (-S.glue.rounding.radius) S.glue.rounding.radius
  have pos := S.glue.rounding.pos.trans S.glue.rounding.small
  let z : I := ⟨0,neg_lt_zero.mpr pos,pos⟩
  let b : I → Xₗ := fun t =>
    (p.1,⟨(0,t.val),⟨by simpa using pos,abs_lt.mpr t.property⟩,le_rfl⟩)
  let f : I → JointTopology.boundary W.smooth := fun t =>
    ⟨S.glue.rounding.left (b t),(S.glue.rounding.leftFace _).mpr rfl⟩
  have cb : Continuous b := by unfold b; fun_prop
  have cf : Continuous f := (S.glue.rounding.leftProduct.1.continuous.comp cb).subtype_mk _
  have cl := F.components.preimage cf
  obtain ⟨w,hw,_⟩ := positiveWall S (b z) rfl le_rfl
  have mem : z ∈ f ⁻¹' range F.incl := ⟨a.a w,Subtype.ext hw⟩
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let v : I := ⟨p.2.val.2,abs_lt.mp p.2.property.1.2⟩
  have hv : v ∈ f ⁻¹' range F.incl := (cl.eq_univ ⟨z,mem⟩).symm ▸ mem_univ v
  obtain ⟨x,hx⟩ := hv
  have bv : b v = p := Prod.ext rfl (Subtype.ext (Prod.ext hu.symm rfl))
  exact ⟨x,(show F.map x = S.glue.rounding.left (b v) from congrArg Subtype.val hx).trans (congrArg S.glue.rounding.left bv)⟩

private theorem leftIff (p : Xₗ) :
    S.glue.rounding.left p ∈ range (fun x : SurgeryData.complement a => F.map x.val) ↔
      p.2.val.1 = 0 ∧ p.2.val.2 ≤ 0 := by
  constructor
  · rintro ⟨x,hx⟩
    change F.map x.val = S.glue.rounding.left p at hx
    have hu := (S.glue.rounding.leftFace p).mp (hx ▸ (F.incl x.val).property)
    refine ⟨hu,le_of_not_gt fun hv => ?_⟩
    obtain ⟨z,hz,h⟩ := positiveWall S p hu hv.le
    exact x.property ⟨z,lt_of_le_of_ne z.2.property (mt h.mp hv.ne'),
      (faceEmb F).injective (hz.trans hx.symm)⟩
  · rintro ⟨hu,hv⟩
    obtain ⟨x,hx⟩ := inFace S p hu
    refine ⟨⟨x,?_⟩,hx⟩
    rintro ⟨z,hz,eq⟩
    have ez := (congrArg F.map eq).trans hx
    have zero := le_antisymm hv (meetsWall S p z ez)
    obtain ⟨w,hw,hw'⟩ := positiveWall S p hu zero.ge
    have wz := a.emb.injective ((faceEmb F).injective (hw.trans ez.symm))
    subst w
    exact (ne_of_lt (show ‖z.2.val‖ < 1 from hz)) (hw'.mpr zero)

private theorem rightIff (p : Xᵣ) :
    S.glue.rounding.right p ∈ range free ↔ p.2.val.2 = 0 := by
  rw [← S.glue.rounding.rightFree]
  constructor
  · rintro ⟨x,hx⟩
    rw [← hx]
    exact x.1.property
  · intro h
    exact ⟨(⟨(S.glue.rounding.right p).2.val,h⟩,(S.glue.rounding.right p).1),rfl⟩

private theorem leftApart (p : Xₗ) (ne : p.2.val ≠ 0) (x : SurgeryData.complement a)
    (hx : F.map x.val = S.glue.rounding.left p) : S.endMap.keep x ∉ range S.endMap.insert := by
  rintro ⟨y,hy⟩
  obtain ⟨z,hz,_⟩ := (S.endMap.meet x y).mp hy.symm
  have h := (leftIff S p).mp ⟨x,hx⟩
  exact ne (Prod.ext h.1 (le_antisymm h.2 (meetsWall S p (rim z)
    ((congrArg F.map hz.symm).trans hx))))

private theorem rightApart (p : Xᵣ) (ne : p.2.val ≠ 0) (y : Wall q k)
    (hy : free y = S.glue.rounding.right p) : S.endMap.insert y ∉ range S.endMap.keep := by
  rintro ⟨x,hx⟩
  obtain ⟨z,_,hz⟩ := (S.endMap.meet x y).mp hx
  have h := (rightIff S p).mp ⟨y,hy⟩
  subst y
  exact ne (Prod.ext ((S.glue.rounding.rightWall p).mp ⟨rim z,hy⟩) h)
end Geometry

private def combine (φ ψ : LevelPath M) : LevelPath M where
  act t := ψ.act t ∘ φ.act t
  zero := by rw [φ.zero,ψ.zero]; rfl
  track := φ.track.trans ψ.track
  eval p := by rw [Homeomorph.trans_apply,φ.eval,ψ.eval]; rfl
  product := by
    refine ⟨(φ.track.trans ψ.track).isOpenEmbedding,?_⟩
    intro p n s f z _
    exact (φ.product.2 _ n s f z rfl).trans (ψ.product.2 _ n s (φ.track ∘ f) z rfl)

end PanelTrace
open PanelTrace

set_option maxHeartbeats 1200000 in
theorem panelTrace : panelTraceType.{u} := by
  intro d k q _ _ _ L M W Y F G a S R r δ _ _ _ _ m path
  obtain ⟨l,h,tl,th,l0,h0,l1,h1,⟨ε,b,he,_,hb,fix⟩,sl,sh⟩ := path
  let i := fun x : SurgeryData.complement a => F.map x.val
  have si : ∀ c, matchesAt (fun s f z => charts L.smooth s (Subtype.val ∘ f) z)
      (charts W.smooth) i c := by
    intro c n s f z _
    exact faceTest F _ n s (Subtype.val ∘ f) z rfl
  have op (V : Set M.X) (a' : IsOpen (S.endMap.keep ⁻¹' V))
      (b' : IsOpen (S.endMap.insert ⁻¹' V)) : IsOpen V := by
    rw [← S.endMap.quotientMap.isCoinducing.isOpen_preimage,isOpen_sum_iff]
    exact ⟨a',b'⟩
  have lc : IsClosed (R.left ⁻¹' range i) := by
    rw [show R.left ⁻¹' range i =
      {p | p.2.val.1 = 0} ∩ {p | p.2.val.2 ≤ 0} from Set.ext (leftIff S)]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  have rc : IsClosed (R.right ⁻¹' range free) := by
    rw [show R.right ⁻¹' range free = {p | p.2.val.2 = 0} from Set.ext (rightIff S)]
    exact isClosed_eq (by fun_prop) continuous_const
  have ls (t : ℝ) (x : Rim k q × leftHalf R.radius) :
      R.left (l t x) ∈ range i ↔ R.left x ∈ range i := by
    obtain ⟨_,c,hc,eq⟩ := sl t x
    change S.glue.rounding.left (l t x) ∈ range (fun y : SurgeryData.complement a => F.map y.val) ↔
      S.glue.rounding.left x ∈ range (fun y : SurgeryData.complement a => F.map y.val)
    rw [leftIff S,leftIff S,eq]
    change c * x.2.val.1 = 0 ∧ c * x.2.val.2 ≤ 0 ↔ _
    have sign : c * x.2.val.2 ≤ 0 ↔ x.2.val.2 ≤ 0 := by
      simpa using (show c * x.2.val.2 ≤ c * 0 ↔ x.2.val.2 ≤ 0 from mul_le_mul_iff_right₀ hc)
    simp only [mul_eq_zero,hc.ne',false_or,sign]
  have hs (t : ℝ) (x : Rim k q × quadrant R.radius) :
      R.right (h t x) ∈ range free ↔ R.right x ∈ range free := by
    obtain ⟨_,c,hc,eq⟩ := sh t x
    change S.glue.rounding.right (h t x) ∈ range free ↔ S.glue.rounding.right x ∈ range free
    rw [rightIff S,rightIff S,eq]
    change c * x.2.val.2 = 0 ↔ _
    simp only [mul_eq_zero,hc.ne',false_or]
  obtain ⟨φ,fl,ol,fi⟩ := piece (Compression.left R.radius) R.leftProduct
    ((faceEmb F).comp IsEmbedding.subtypeVal) S.endMap.kept si S.endMap.keepSmooth
    op (leftApart S) lc l tl l0 m.l l1 he hb (fun t => (fix t).1) ls
  obtain ⟨ψ,fr,orr,fk⟩ := piece (Compression.right R.radius) R.rightProduct
    freeEmb S.endMap.inserted freeTest S.endMap.insertSmooth
    (fun V b' a' => op V a' b') (rightApart S) rc h th h0 m.h h1 he hb (fun t => (fix t).2) hs
  refine ⟨combine φ ψ,?_,?_,?_,?_⟩
  · intro x p hp
    obtain ⟨y,hy,e⟩ := fl x p hp
    refine ⟨S.endMap.keep y,(S.oldEnd y).trans (congrArg S.glue.old hy),?_⟩
    change G.map (ψ.act 1 (φ.act 1 (S.endMap.keep y))) = _
    rw [e,fk,S.oldEnd,hp]
  · intro x hx
    refine ⟨S.endMap.keep x,S.oldEnd x,?_⟩
    change G.map (ψ.act 1 (φ.act 1 (S.endMap.keep x))) = _
    rw [ol x hx,fk,S.oldEnd]
  · intro x p hp
    obtain ⟨y,hy,e⟩ := fr x p hp
    refine ⟨S.endMap.insert y,(S.newEnd y).trans (congrArg S.glue.block hy),?_⟩
    change G.map (ψ.act 1 (φ.act 1 (S.endMap.insert y))) = _
    rw [fi,e,S.newEnd,hp]
  · intro x hx
    refine ⟨S.endMap.insert x,S.newEnd x,?_⟩
    change G.map (ψ.act 1 (φ.act 1 (S.endMap.insert x))) = _
    rw [fi,orr x hx,S.newEnd]

end JointTopology.ReorderData.Lower
