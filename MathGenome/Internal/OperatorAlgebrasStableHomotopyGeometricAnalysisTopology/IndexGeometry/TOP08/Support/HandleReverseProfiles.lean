import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseProfiles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleRimIsotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMiddleCollars

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology HandleData Set Topology Filter Surgery.TraceCharts Surgery.Radial
open RelativeTrace.Sharp RelativeTrace.Sharp.Corner RimComparison
open scoped unitInterval ContDiff
attribute [local instance] sphereCompact ballCompact
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {j : Fin m} {r : ℝ}

lemma norm_scale (t : I) (x : HandleData.Sphere k) : ‖(scale t x).val‖ = t.val := by
  simp [scale,norm_smul,x.property,abs_of_nonneg t.property.1]

lemma scale_inj {t u : I} {x y : HandleData.Sphere k} (e : scale t x = scale u y)
    (h : t.val ≠ 0) : t = u ∧ x = y := by
  have et : t = u := Subtype.ext (by rw [← norm_scale t x,e,norm_scale])
  subst u
  have a : t.val • x.val = t.val • y.val := congrArg Subtype.val e
  exact ⟨rfl,Subtype.ext (by simpa only [inv_smul_smul₀ h] using congrArg (t.val⁻¹ • ·) a)⟩

lemma scale_surj (hk : 0 < k) (v : Disk k) : ∃ t x, scale t x = v := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨a,ha⟩ := exists_ne (0 : V k)
  by_cases h : v.val = 0
  · exact ⟨0,⟨_,normalizeV_norm ha⟩,Subtype.ext ((zero_smul ℝ _).trans h.symm)⟩
  exact ⟨⟨_,norm_nonneg _,v.property⟩,⟨_,normalizeV_norm h⟩,
    Subtype.ext (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _)⟩

lemma goodScale {n : ℕ} {s : Set (SmoothManifolds.Euclidean n)} {x : s}
    (t : s → I) (v : s → HandleData.Sphere k) (h : (t x).val ≠ 0) :
    Good x (fun y => (scale (t y) (v y)).val) ↔
    Good x (fun y => (t y).val) ∧ Good x (fun y => (v y).val) := by
  have nz : (scale (t x) (v x)).val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_scale]; exact h)
  refine ⟨fun a => ⟨by simpa only [norm_scale] using a.norm nz,?_⟩,fun a => a.1.smul a.2⟩
  have ev := (ambient_cont IsEmbedding.id (a.norm nz)).eventually
    (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℝ))) |>.mem_nhds
      (norm_ne_zero_iff.mpr nz))
  apply ambient_congr (a.normalized nz)
  filter_upwards [ev] with y hy
  change ‖(scale (t y) (v y)).val‖ ≠ 0 at hy
  change ‖(scale (t y) (v y)).val‖⁻¹ • (scale (t y) (v y)).val = _
  rw [norm_scale] at hy ⊢
  exact inv_smul_smul₀ hy (v y).val

lemma collapse {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [T2Space Z] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : Z → E} (hi : IsEmbedding i) (π : Y → Z) (c : Continuous π)
    (s : Function.Surjective π) (P : Plots Y) (e : Y ≃ₜ Y)
    (sm : ∀ p, matchesAt P P e p) (U : Set Z) (o : IsOpen U)
    (fix : ∀ y, π y ∈ U → e y = y)
    (inj : ∀ y z, π y ∉ U → π y = π z → y = z)
    (reg : ∀ y, π y ∉ U → matchesAt P (ambient i) π y) :
    ∃ g : Z ≃ₜ Z, (∀ y, g (π y) = π (e y)) ∧ ∀ z, matchesAt (ambient i) (ambient i) g z := by
  have desc (f : Y ≃ₜ Y) (hf : ∀ y, π y ∈ U → f y = y) :
      ∃ g : Z → Z, Continuous g ∧ ∀ y, g (π y) = π (f y) := by
    choose l hl using fun z => s z
    let g := π ∘ f ∘ l
    have eq (y) : g (π y) = π (f y) := by
      change π (f (l (π y))) = _
      by_cases h : π y ∈ U
      · rw [hf y h,hf _ (by rw [hl]; exact h),hl]
      rw [← inj y _ h (hl _).symm]
    refine ⟨g,(c.isClosedMap.isQuotientMap c s).continuous_iff.mpr ?_,eq⟩
    rw [show g ∘ π = π ∘ f from funext eq]
    exact c.comp f.continuous
  obtain ⟨g,cg,eg⟩ := desc e fix
  obtain ⟨l,cl,el⟩ := desc e.symm fun y h => e.symm_apply_eq.mpr (fix y h).symm
  let G : Z ≃ₜ Z := {
    toFun := g
    invFun := l
    left_inv := by intro z; obtain ⟨y,rfl⟩ := s z; rw [eg,el,e.symm_apply_apply]
    right_inv := by intro z; obtain ⟨y,rfl⟩ := s z; rw [el,eg,e.apply_symm_apply]
    continuous_toFun := cg
    continuous_invFun := cl }
  refine ⟨G,eg,?_⟩
  intro z n D f x hx
  subst z
  by_cases h : f x ∈ U
  · have ge (z) (hz : z ∈ U) : G z = z := by
      obtain ⟨y,rfl⟩ := s z
      exact (eg y).trans (congrArg π (fix y hz))
    constructor
    · intro a
      apply ambient_congr a
      filter_upwards [(ambient_cont hi a).eventually (o.eventually_mem h)] with y hy
      exact congrArg i (ge _ hy).symm
    · intro a
      have cf : ContinuousAt f x := G.isInducing.continuousAt_iff.mpr (ambient_cont hi a)
      apply ambient_congr a
      filter_upwards [cf.eventually (o.eventually_mem h)] with y hy
      exact congrArg i (ge _ hy)
  choose u hu using fun y => s (f y)
  have a : π (u x) ∉ U := by rwa [hu]
  have b : π (e (u x)) ∉ U := fun hb => a (by
    rwa [← e.injective (fix _ hb)] )
  have t := (reg _ a n D u x rfl).symm.trans
    ((sm _ n D u x rfl).trans (reg _ b n D (e ∘ u) x rfl))
  rw [show π ∘ e ∘ u = G ∘ f from funext fun y => (eg _).symm.trans (congrArg G (hu y)),
    show π ∘ u = f from funext hu] at t
  exact t

def wc (p : Wall q k) := (p.1.val,p.2.val)
def dc (p : Handle q k) := (p.1.val,p.2.val)
def wt (p : Wall q k × I) := (wc p.1,p.2.val)

lemma collar_surj (hk : 0 < k) : Function.Surjective (@collar k q) := by
  rintro ⟨x,v⟩
  obtain ⟨t,y,rfl⟩ := scale_surj hk v
  exact ⟨((x,y),unitInterval.symm t),Prod.ext rfl (by simp [collar])⟩

lemma norm_collar (p : Ann q k) : ‖(collar p).2.val‖ = 1 - p.2.val :=
  norm_scale _ _

lemma collar_inj {p v : Ann q k} (e : collar p = collar v) (h : p.2.val < 1) : p = v := by
  obtain ⟨a,b⟩ := scale_inj (t := unitInterval.symm p.2) (u := unitInterval.symm v.2)
    (x := p.1.2) (y := v.1.2) (congrArg Prod.snd e) (sub_pos.mpr h).ne'
  have c := congrArg Prod.fst e
  exact Prod.ext (Prod.ext c b) (by simpa using congrArg unitInterval.symm a)

lemma collar_zero (z : Rim q k) : collar (z,0) = rim z :=
  Prod.ext rfl (Subtype.ext (by change (1-(0:ℝ)) • z.2.val = _; simp [rim]))

lemma collar_plot {p : Ann q k} (h : p.2.val < 1) :
    matchesAt (ambient annCoord) (wallPlots q k) collar p := by
  intro n s f x hx
  subst p
  change Good x (fun y => (((f y).1.1.val,(f y).1.2.val),(f y).2.val)) ↔
    Good x (fun y => ((f y).1.1.val,(collar (f y)).2.val))
  rw [goodPair,goodPair,goodPair]
  have a := goodScale (x := x) (fun y => unitInterval.symm (f y).2)
    (fun y => (f y).1.2) (sub_pos.mpr h).ne'
  change _ ↔ _ ∧ Good x (fun y => (scale (unitInterval.symm (f y).2) (f y).1.2).val)
  rw [a]
  change _ ↔ _ ∧ Good x (fun y => 1 - (f y).2.val) ∧ _
  rw [goodOneSub]
  tauto

lemma wall_track (hk : 0 < k) (H : RimIsotopy q k)
    (hs : ∀ t p, 1/2 ≤ p.2.val → H.h t p = p) :
    ∃ G : Wall q k × I ≃ₜ Wall q k × I,
      (∀ p t, G (collar p,t) = (collar (H.h t p),t)) ∧
      ∀ p, matchesAt (ambient wt) (ambient wt) G p := by
  let π : Ann q k × I → Wall q k × I := Prod.map collar id
  let U : Set (Wall q k × I) := {z | ‖z.1.2.val‖ < 1/2}
  have hi : IsEmbedding (@wt k q) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal
  have sur : Function.Surjective π := by
    rintro ⟨z,t⟩
    obtain ⟨p,rfl⟩ := collar_surj hk z
    exact ⟨(p,t),rfl⟩
  have small (p) (h : π p ∉ U) : p.1.2.val < 1 := by
    change ¬ ‖(collar p.1).2.val‖ < 1/2 at h
    rw [norm_collar] at h
    linarith
  have fix (p) (h : π p ∈ U) : H.track p = p := by
    change ‖(collar p.1).2.val‖ < 1/2 at h
    rw [norm_collar] at h
    rw [H.track_eq,hs _ _ (by linarith)]
  have inj (p z) (h : π p ∉ U) (e : π p = π z) : p = z :=
    Prod.ext (collar_inj (congrArg Prod.fst e) (small p h)) (show (π p).2 = (π z).2 from congrArg Prod.snd e)
  have reg (p) (h : π p ∉ U) : matchesAt (trackPlots q k) (ambient wt) π p := by
    intro n s f x hx
    change Good x (fun y => (annCoord (f y).1,(f y).2.val)) ↔
      Good x (fun y => (wc (collar (f y).1),(f y).2.val))
    rw [goodPair,goodPair (f := fun y => wc (collar (f y).1))]
    exact and_congr_left' (collar_plot (small p h) n s (Prod.fst ∘ f) x (congrArg Prod.fst hx))
  obtain ⟨G,e,sm⟩ := collapse hi π (by unfold π collar scale; fun_prop) sur _
    H.track H.smooth U (by unfold U; exact isOpen_lt (by fun_prop) continuous_const) fix inj reg
  exact ⟨G,fun p t => (e (p,t)).trans (by rw [H.track_eq]; rfl),sm⟩

section Track
variable {Y E : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : Y → E} {G : Y × I ≃ₜ Y × I}
def withTime (i : Y → E) (p : Y × I) := (i p.1,p.2.val)

lemma track_test (sm : ∀ p, matchesAt (ambient (withTime i)) (ambient (withTime i)) G p)
    (snd : ∀ p, (G p).2 = p.2) {n : ℕ} {s : Set (SmoothManifolds.Euclidean n)} {x : s}
    (f : s → Y) (t : s → I) (ht : Good x (fun y => (t y).val)) :
    ambient i s f x ↔ ambient i s (fun y => (G (f y,t y)).1) x := by
  have a := sm _ n s (fun y => (f y,t y)) x rfl
  change Good x (fun y => (i (f y),(t y).val)) ↔
    Good x (fun y => (i (G (f y,t y)).1,(G (f y,t y)).2.val)) at a
  simp only [snd,goodPair,ht,and_true] at a
  exact a

def slice (G : Y × I ≃ₜ Y × I) (snd : ∀ p, (G p).2 = p.2) (t : I) : Y ≃ₜ Y where
  toFun y := (G (y,t)).1
  invFun y := (G.symm (y,t)).1
  left_inv y := by
    have e : ((G (y,t)).1,t) = G (y,t) := Prod.ext rfl (snd (y,t)).symm
    dsimp only
    rw [e,G.symm_apply_apply]
  right_inv y := by
    have a := snd (G.symm (y,t))
    rw [G.apply_symm_apply] at a
    have e : ((G.symm (y,t)).1,t) = G.symm (y,t) := Prod.ext rfl a
    dsimp only
    rw [e,G.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma slice_test (sm : ∀ p, matchesAt (ambient (withTime i)) (ambient (withTime i)) G p)
    (snd : ∀ p, (G p).2 = p.2) (t : I) (p : Y) :
    matchesAt (ambient i) (ambient i) (slice G snd t) p := by
  intro n s f x _
  exact track_test sm snd f (fun _ => t)
    ⟨univ,isOpen_univ,mem_univ _,fun _ => t.val,contDiffOn_const,EventuallyEq.rfl⟩
end Track

def cut (t : I) : I := ⟨Real.smoothTransition (6*t.val-1),
  Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma cut_zero (t : I) (h : t.val ≤ 1/6) : cut t = 0 :=
  Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))
lemma cut_one (t : I) (h : 1/3 ≤ t.val) : cut t = 1 :=
  Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))
lemma cut_smooth : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (6*t-1)) :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 6*t-1))

variable (G : Wall q k × I ≃ₜ Wall q k × I) (snd : ∀ p, (G p).2 = p.2)
def slowed : Wall q k × I ≃ₜ Wall q k × I where
  toFun p := (slice G snd (cut p.2) p.1,p.2)
  invFun p := ((slice G snd (cut p.2)).symm p.1,p.2)
  left_inv p := Prod.ext ((slice G snd _).symm_apply_apply _) rfl
  right_inv p := Prod.ext ((slice G snd _).apply_symm_apply _) rfl
  continuous_toFun := by
    have c : Continuous cut := (cut_smooth.continuous.comp continuous_subtype_val).subtype_mk _
    exact (G.continuous.comp (continuous_fst.prodMk (c.comp continuous_snd))).fst.prodMk continuous_snd
  continuous_invFun := by
    have c : Continuous cut := (cut_smooth.continuous.comp continuous_subtype_val).subtype_mk _
    exact (G.symm.continuous.comp (continuous_fst.prodMk (c.comp continuous_snd))).fst.prodMk continuous_snd

lemma slowed_test (sm : ∀ p, matchesAt (ambient wt) (ambient wt) G p) (p : Wall q k × I) :
    matchesAt (ambient wt) (ambient wt) (slowed G snd) p := by
  intro n s f x _
  change Good x (fun y => (wc (f y).1,(f y).2.val)) ↔
    Good x (fun y => (wc (G ((f y).1,cut (f y).2)).1,(f y).2.val))
  rw [goodPair,goodPair (f := fun y => wc (G ((f y).1,cut (f y).2)).1)]
  apply and_congr_left
  intro ht
  exact track_test (i := wc) sm snd (fun y => (f y).1) (fun y => cut (f y).2)
    (post (i := id) ht _ cut_smooth)

lemma disk_map (hq : 0 < q) (sm : ∀ p, matchesAt (ambient wt) (ambient wt) G p)
    (start : ∀ w, G (w,0) = (w,0)) (hs : ∀ p, (G p).2 = p.2) :
    ∃ g : Handle q k ≃ₜ Handle q k,
      (∀ t w, g (expand t w) = expand t (G (w,cut t)).1) ∧
      ∀ z, matchesAt (handlePlots q k) (handlePlots q k) g z := by
  let π : Wall q k × I → Handle q k := fun p => expand p.2 p.1
  let U : Set (Handle q k) := {z | ‖z.1.val‖ < 1/6}
  have hi : IsEmbedding (@dc k q) := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have sur : Function.Surjective π := by
    rintro ⟨v,z⟩
    obtain ⟨t,y,rfl⟩ := scale_surj hq v
    exact ⟨((y,z),t),rfl⟩
  have nz (p) (h : π p ∉ U) : p.2.val ≠ 0 := by
    change ¬ ‖(scale p.2 p.1.1).val‖ < 1/6 at h
    rw [norm_scale] at h
    linarith
  have fix (p) (h : π p ∈ U) : slowed G hs p = p := by
    change ‖(scale p.2 p.1.1).val‖ < 1/6 at h
    rw [norm_scale] at h
    change ((G (p.1,cut p.2)).1,p.2) = p
    rw [cut_zero _ h.le,start]
  have inj (p z) (h : π p ∉ U) (e : π p = π z) : p = z := by
    have a : scale p.2 p.1.1 = scale z.2 z.1.1 := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    obtain ⟨t,x⟩ := scale_inj a (nz p h)
    exact Prod.ext (Prod.ext x b) t
  have reg (p) (h : π p ∉ U) : matchesAt (ambient wt) (ambient dc) π p := by
    intro n s f x hx
    subst p
    change Good x (fun y => (((f y).1.1.val,(f y).1.2.val),(f y).2.val)) ↔
      Good x (fun y => ((scale (f y).2 (f y).1.1).val,(f y).1.2.val))
    rw [goodPair,goodPair,goodPair,goodScale (fun y => (f y).2) (fun y => (f y).1.1) (nz _ h)]
    tauto
  obtain ⟨g,e,a⟩ := collapse hi π (by unfold π expand scale; fun_prop) sur _
    (slowed G hs) (slowed_test G hs sm) U
    (by unfold U; exact isOpen_lt (by fun_prop) continuous_const) fix inj reg
  exact ⟨g,fun t w => e (w,t),a⟩

def negative (p : Neck k q r) : RimPlane.PolarStrip k q r :=
  (p.1.1,p.1.2,⟨-p.2.val,by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩)

lemma neg_emb : IsEmbedding (@negative k q r) := by
  let g : RimPlane.PolarStrip k q r → (V k × V q) × ℝ :=
    fun p => ((p.1.val,p.2.1.val),-p.2.2.val)
  have e : g ∘ negative = @nc k q r := funext fun p =>
    Prod.ext rfl (neg_neg p.2.val)
  apply IsEmbedding.of_comp (g := g) (by unfold negative; fun_prop) (by unfold g; fun_prop)
  rw [e]
  exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal

lemma lower_chart (E : T.Enlargement) (D : RimPlane.Coordinates C)
    (sub : range (D.incoming j).map ⊆ interior (E.footprint j)) :
    ∃ f : Neck k q (2*D.radius) → Ann k q,
      openProduct (ambient nc) (ambient annCoord) f ∧
      (∀ z, f (z,⟨0,le_rfl,by linarith [D.pos]⟩) = (z,0)) ∧
      ∀ p, E.band j (f p) = (D.incoming j).map (negative p) := by
  let L := D.incoming j
  have center (z : Rim k q) (t : Both (2*D.radius)) (ht : t.val = 0) :
      L.map (z.1,z.2,t) = E.band j (z,0) := by
    rw [E.start]
    exact L.radial _ _ (by change z.2.val = (1-t.val) • z.2.val; simp [ht])
  have hit (p : Neck k q (2*D.radius)) : L.map (negative p) ∈ range (E.band j) := by
    rcases (show L.map (negative p) ∈ E.footprint j from
      interior_subset (sub (mem_range_self _))) with h|h
    · have a := (L.side _).mp h
      change 0 ≤ -p.2.val at a
      exact ⟨(p.1,0),(center p.1 (negative p).2.2 (le_antisymm (neg_nonpos.mpr p.2.property.1) a)).symm⟩
    exact h
  choose f hf using hit
  have eq : E.band j ∘ f = L.map ∘ negative := funext hf
  have em : IsEmbedding f := (E.emb j).of_comp_iff.mp (by
    rw [eq]; exact L.product.1.isEmbedding.comp neg_emb)
  have ran : range f = E.band j ⁻¹' range L.map := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,(hf p).symm⟩
    rintro ⟨p,hp⟩
    have nonpos : p.2.2.val ≤ 0 := by
      by_contra! h
      have a := (E.meet j y).mp (hp ▸ (L.side p).mpr h.le)
      let t : Both (2*D.radius) := ⟨0,by constructor <;> linarith [D.pos]⟩
      have ey : y = (y.1,0) := Prod.ext rfl a
      have b := L.product.1.injective (hp.trans
        ((congrArg (E.band j) ey).trans (center y.1 t rfl).symm))
      exact h.ne' (congrArg (fun z => z.2.2.val) b)
    let u : Neck k q (2*D.radius) :=
      ((p.1,p.2.1),⟨-p.2.2.val,neg_nonneg.mpr nonpos,by linarith [p.2.2.property.1]⟩)
    have eu : negative u = p :=
      Prod.ext rfl (Prod.ext rfl (Subtype.ext (neg_neg _)))
    exact ⟨u,(E.emb j).injective ((hf u).trans (by rw [eu,hp]))⟩
  refine ⟨f,⟨⟨em,ran.symm ▸ L.product.1.isOpen_range.preimage (E.emb j).continuous⟩,?_⟩,
    fun z => (E.emb j).injective ((hf _).trans (center z _ (neg_zero))),hf⟩
  intro p n s F x _
  have a : ambient nc s F x ↔
      ambient (fun z : RimPlane.PolarStrip k q (2*D.radius) =>
        (z.1.val,z.2.1.val,z.2.2.val)) s (negative ∘ F) x := by
    refine ⟨fun h => post h (fun z => (z.1.1,z.1.2,-z.2)) (by fun_prop),fun h => ?_⟩
    have b := post h (fun z => ((z.1,z.2.1),-z.2.2)) (by fun_prop)
    exact ambient_congr b (Eventually.of_forall fun y => Prod.ext rfl (neg_neg _))
  have b := (a.trans (L.product.2 _ n s (negative ∘ F) x rfl))
  rw [← Function.comp_assoc,← eq,Function.comp_assoc,← E.smooth j _ n s (f ∘ F) x rfl] at b
  exact b.trans ⟨fun h => post h (fun z => ((z.1,z.2.1),z.2.2)) (by fun_prop),
    fun h => post h (fun z => (z.1.1,z.1.2,z.2)) (by fun_prop)⟩

def widen {a b : ℝ} (h : a ≤ b) : Neck q k a → Neck q k b :=
  Prod.map id (Set.inclusion (Ico_subset_Ico le_rfl h))

lemma widen_open {a b : ℝ} (h : a ≤ b) : IsOpenEmbedding (widen (q := q) (k := k) h) := by
  apply IsOpenEmbedding.id.prodMap
  apply IsOpenEmbedding.inclusion
  have eq : (Subtype.val : Half b → ℝ) ⁻¹' Half a = {t | t.val < a} :=
    Set.ext fun t => ⟨fun h => h.2,fun h => ⟨t.property.1,h⟩⟩
  rw [eq]
  exact isOpen_lt continuous_subtype_val continuous_const

def halfAnn : Neck q k (1/2) → Ann q k :=
  standard ∘ widen (by norm_num : (1:ℝ)/2 ≤ 1)

lemma half_open : IsOpenEmbedding (collar ∘ (halfAnn (q := q) (k := k))) :=
  (IsOpenEmbedding.id.prodMap (halfOpen (k := k) (by norm_num : (1:ℝ)/2 < 1))).comp
    (Homeomorph.prodAssoc (HandleData.Sphere q) (HandleData.Sphere k) (Half (1/2))).isOpenEmbedding

lemma shrink_neck (hr : 0 < r) {U : Set (Neck q k r)} (o : IsOpen U)
    (h : ∀ z, (z,⟨0,le_rfl,hr⟩) ∈ U) :
    ∃ a, 0 < a ∧ ∃ l : a ≤ r, ∀ p : Neck q k a, widen l p ∈ U := by
  let t : Half r := ⟨0,le_rfl,hr⟩
  obtain ⟨W,Z,_,oz,hw,hz,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim q k)) (isCompact_singleton (x := t)) o (by
      rintro ⟨p,s⟩ ⟨_,hs⟩
      change s = t at hs
      subst s
      exact h p)
  obtain ⟨ε,he,small⟩ := Metric.isOpen_iff.mp oz t (hz (mem_singleton _))
  refine ⟨min ε r,lt_min he hr,min_le_right _ _,fun p => sub ⟨hw (mem_univ _),small ?_⟩⟩
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
  change |p.2.val - 0| < ε
  rw [sub_zero,abs_of_nonneg p.2.property.1]
  exact (lt_min_iff.mp p.2.property.2).1

lemma upper_iso (hk : 0 < k) (hq : 0 < q) (hr : 0 < r) (B : RimPlane.Upper C j r) :
    ∃ H : RimIsotopy q k, (∀ t p, 1/2 ≤ p.2.val → H.h t p = p) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∀ (z : Rim q k) (s : I), s.val < δ →
        ∀ u : Both r, u.val = s.val →
          C.H.insert j (collar (H.h 1 (z,s))) = B.map (z.1,z.2,u) := by
  let F : Neck q k r → Wall q k := B.face ∘ (Homeomorph.prodAssoc _ _ _)
  have of' : IsOpenEmbedding F := B.faceProd.1.comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding
  have zero (z : Rim q k) : F (z,⟨0,le_rfl,hr⟩) = rim z :=
    B.face_zero (z.1,z.2,⟨0,le_rfl,hr⟩) rfl
  obtain ⟨a,ha,l,hit⟩ := shrink_neck hr
    (half_open.isOpen_range.preimage of'.continuous) (by
      intro z
      exact ⟨(z,⟨0,le_rfl,by norm_num⟩),(collar_zero z).trans (zero z).symm⟩)
  choose f hf using show ∀ p : Neck q k a, ∃ v, collar (halfAnn v) = F (widen l p) from hit
  have eq : (collar ∘ halfAnn) ∘ f = F ∘ widen l := funext hf
  have oe : IsOpenEmbedding f := by
    have e := of'.comp (widen_open l)
    rw [← eq] at e
    refine ⟨half_open.isEmbedding.of_comp_iff.mp e.isEmbedding,?_⟩
    have o := e.isOpen_range
    rw [range_comp] at o
    exact half_open.isEmbedding.isInducing.isOpen_iff.mpr
      ⟨_,o,half_open.injective.preimage_image _⟩
  have op : openProduct (ambient nc) (ambient annCoord) (halfAnn ∘ f) := by
    refine ⟨(standard_open.1.comp (widen_open _)).comp oe,?_⟩
    intro p n s v x hx
    have small : (halfAnn (f p)).2.val < 1 :=
      (f p).2.property.2.trans (by norm_num)
    refine Iff.trans ?_ (collar_plot small n s ((halfAnn ∘ f) ∘ v) x
      (congrArg (halfAnn ∘ f) hx)).symm
    rw [show collar ∘ (halfAnn ∘ f) ∘ v = (F ∘ widen l) ∘ v from
      funext fun y => hf (v y)]
    let w : s → RimPlane.Upper.Side q k r := (Homeomorph.prodAssoc _ _ _) ∘ widen l ∘ v
    refine Iff.trans ?_ (B.faceProd.2 _ n s w x rfl)
    exact ⟨fun h => post h (fun z => (z.1.1,z.1.2,z.2)) (by fun_prop),
      fun h => post h (fun z => ((z.1,z.2.1),z.2.2)) (by fun_prop)⟩
  have z0 (z) : (halfAnn ∘ f) (z,⟨0,le_rfl,ha⟩) = (z,0) := by
    apply collar_inj
    · exact (hf _).trans ((zero z).trans (collar_zero z).symm)
    exact (f _).2.property.2.trans (by norm_num)
  obtain ⟨H,supp,δ,hδ,lt,ag⟩ := rim_isotopy hq hk ha _ op z0 (1/2) (by norm_num) (by norm_num)
  have lt' := (lt_min_iff.mp lt).1
  refine ⟨H,supp,δ,hδ,lt'.trans_le l,?_⟩
  intro z s hs u eu
  let t : Half a := ⟨s.val,s.property.1,hs.trans lt'⟩
  rw [ag z s t rfl hs,Function.comp_apply,hf]
  let w : RimPlane.Upper.Side q k r := (z.1,z.2,(widen l (z,t)).2)
  exact (B.face_eq w).trans (congrArg B.map
    (Prod.ext rfl (Prod.ext rfl (Subtype.ext eu.symm))))

theorem parameters {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
    {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
    (hk : 0 < k) (hq : 0 < q) (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m)
    (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius)
    (_align : D.Aligned B) (inside : range (D.incoming j).map ⊆ interior (E.footprint j))
    (_sub : ∀ l, E.footprint l ⊆ C.tube l) : Nonempty (Parameters C E j D B) := by
  obtain ⟨f,op,z0,ef⟩ := lower_chart E D inside
  obtain ⟨L,ls,b,hb,lb,ag⟩ := rim_isotopy hk hq (by linarith [D.pos] : 0 < 2*D.radius)
    f op z0 (1/2) (by norm_num) (by norm_num)
  obtain ⟨H,supp,a,ha,la,up⟩ := upper_iso hk hq D.pos B
  obtain ⟨W,ew,sw⟩ := wall_track hk H supp
  have sndW (p) : (W p).2 = p.2 := by
    obtain ⟨w,t⟩ := p
    obtain ⟨v,rfl⟩ := collar_surj hk w
    rw [ew]
  have start (w) : W (w,0) = (w,0) := by
    obtain ⟨v,rfl⟩ := collar_surj hk w
    rw [ew,H.start]
  have rimW (z t) : W (rim z,t) = (rim z,t) := by
    rw [← collar_zero,ew,H.fixed]
  obtain ⟨g,eg,sg⟩ := disk_map W hq sw start sndW
  have sndL (p) : (L.track p).2 = p.2 := by rw [L.track_eq]
  have aeq : L.h 1 = slice L.track sndL 1 := by
    apply Homeomorph.ext
    intro p
    change L.h 1 p = (L.track (p,1)).1
    rw [L.track_eq]
  refine ⟨{
    bandIso := L
    a := L.h 1
    a_eq := rfl
    a_zero := L.fixed 1
    a_far := ls 1
    a_smooth := by rw [aeq]; exact slice_test (i := annCoord) L.smooth sndL 1
    wallIso := H
    support := supp
    w := slice W sndW 1
    w_eq := fun p => congrArg Prod.fst (ew p 1)
    w_rim := fun z => congrArg Prod.fst (rimW z 1)
    w_center := ?_
    w_smooth := slice_test (i := wc) sw sndW 1
    dsk := g
    dsk_fixed := ?_
    dsk_wall := ?_
    dsk_smooth := sg
    cutoff := cut
    cutoff_zero := cut_zero
    cutoff_one := cut_one
    dsk_eq := ?_
    width := min b a
    pos := lt_min hb ha
    small := lt_of_le_of_lt (min_le_right _ _) la
    lower := ?_
    upper := fun z s h u eu => (congrArg (C.H.insert j) (congrArg Prod.fst (ew (z,s) 1))).trans
      (up z s (lt_min_iff.mp h).2 u eu) }⟩
  · intro w h
    obtain ⟨v,rfl⟩ := collar_surj hk w
    rw [norm_collar] at h
    change (W (collar v,1)).1 = _
    rw [ew,supp _ _ (by linarith)]
  · rintro ⟨v,u⟩ h
    obtain ⟨t,y,rfl⟩ := scale_surj hq v
    let z : Rim q k := (y,⟨u.val,h⟩)
    change g (expand t (rim z)) = expand t (rim z)
    rw [eg,rimW]
  · intro t h w
    rw [eg,cut_one _ h]
    rfl
  · intro t p
    rw [eg,ew]
  · intro z s hs u eu
    have h := (lt_min_iff.mp hs).1
    let t : Half (2*D.radius) := ⟨s.val,s.property.1,h.trans (lt_min_iff.mp lb).1⟩
    rw [ag z s t rfl h,ef]
    exact congrArg (D.incoming j).map (Prod.ext rfl (Prod.ext rfl (Subtype.ext eu.symm)))

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
