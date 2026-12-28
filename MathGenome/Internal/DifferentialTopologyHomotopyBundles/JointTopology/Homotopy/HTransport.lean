import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped unitInterval
universe u v
namespace JointTopology.Homotopy.HTransport
open HCG HCGMaps HPrism.Spec C1_5 HTransport.Spec
open private square square_faces from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  [Generated E] [Generated B] {p : C(E,B)}
  {A : Type u} [TopologicalSpace A] [Generated A]

private theorem lift (hp : IsHurewiczFibration.{u,v,u} p)
    (b : C(A × I,B)) (e : C(A,E)) (h : ∀ x, p (e x) = b (x,0)) :
    ∃ L : C(A × I,E), (∀ x, L (x,0) = e x) ∧ ∀ x t, p (L (x,t)) = b (x,t) := by
  obtain ⟨L,h₀,hL⟩ := hp A ⟨_,b.continuous.comp forgetContinuous⟩ e h
  exact ⟨⟨_,L.continuous.comp (product A I)⟩,h₀,hL⟩

private theorem compareEnds (hp : IsHurewiczFibration.{u,v,u} p)
    (L R : C(A × I,E)) (b : C(A × (I × I),B)) (y : A → B)
    (start : ∀ x, L (x,0) = R (x,0))
    (bot : ∀ x s, p (L (x,0)) = b (x,s,0))
    (left : ∀ x t, p (L (x,t)) = b (x,0,t))
    (right : ∀ x t, p (R (x,t)) = b (x,1,t))
    (top : ∀ x s, b (x,s,1) = y x) :
    ∃ H : C(A × I,E), (∀ x, H (x,0) = L (x,1)) ∧
      (∀ x, H (x,1) = R (x,1)) ∧ ∀ x s, p (H (x,s)) = y x := by
  let d (s : I) := square (s,0)
  have cd : Continuous d := square.continuous.comp (continuous_id.prodMk continuous_const)
  have edge (s : I) := (square_faces (s,0)).mpr rfl
  let g (z : A × I) := if ((d z.2).1 : ℝ) ≤ 1/2 then
      L (z.1,(d z.2).2) else R (z.1,(d z.2).2)
  have cg : Continuous g := by
    refine Continuous.if_le (L.continuous.comp (continuous_fst.prodMk (cd.comp continuous_snd).snd))
      (R.continuous.comp (continuous_fst.prodMk (cd.comp continuous_snd).snd))
      (continuous_subtype_val.comp (cd.comp continuous_snd).fst) continuous_const ?_
    intro z hz
    change ((d z.2).1 : ℝ) = 1/2 at hz
    have h : (d z.2).2 = 0 := by
      rcases edge z.2 with h|h|h
      · exact h
      all_goals change (d z.2).1 = _ at h; rw [h] at hz; norm_num at hz
    change L (_, (d z.2).2) = R (_, (d z.2).2)
    rw [h,start]
  let := generatedProduct A I
  let D : C((A × I) × I,B) := ⟨fun z => b (z.1.1,square (z.1.2,z.2)),
    b.continuous.comp (continuous_fst.fst.prodMk
      (square.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))⟩
  have hg (z : A × I) : p (g z) = D (z,0) := by
    change p (g z) = b (z.1,d z.2)
    unfold g
    generalize he : d z.2 = w
    have hw : w.2 = 0 ∨ w.1 = 0 ∨ w.1 = 1 := he ▸ show (d z.2).2 = 0 ∨
      (d z.2).1 = 0 ∨ (d z.2).1 = 1 from edge _
    rcases w with ⟨s,t⟩
    rcases hw with h|h|h
    · change t = 0 at h
      subst t
      split <;> simp only [← start] <;> exact bot _ _
    · change s = 0 at h
      subst s
      norm_num [left]
    · change s = 1 at h
      subst s
      norm_num [right]
  obtain ⟨W,W0,proj⟩ := lift hp D ⟨g,cg⟩ hg
  let H : C(A × I,E) := ⟨fun z => W ((z.1,(square.symm (z.2,1)).1),(square.symm (z.2,1)).2),
    by fun_prop⟩
  have ends (x : A) (s : I) (hs : s = 0 ∨ s = 1) :
      H (x,s) = if (s : ℝ) ≤ 1/2 then L (x,1) else R (x,1) := by
    have h := (square_faces (square.symm (s,1))).mp (by rw [square.apply_symm_apply]; exact .inr hs)
    have hd : d (square.symm (s,1)).1 = (s,1) := by
      unfold d
      rw [← h, Prod.mk.eta, square.apply_symm_apply]
    change W ((x,_),(square.symm (s,1)).2) = _
    rw [h,W0]
    change g (x,_) = _
    simp only [g,hd]
  refine ⟨H,fun x => by rw [ends x 0 (.inl rfl)]; norm_num,
    fun x => by rw [ends x 1 (.inr rfl)]; norm_num, ?_⟩
  intro x s
  refine (proj (x,(square.symm (s,1)).1) (square.symm (s,1)).2).trans ?_
  change b (x,square (square.symm (s,1))) = _
  rw [square.apply_symm_apply,top]

variable {x y z : B}
omit [Generated E] [Generated B] in
private theorem cv : Continuous (val (p := p) (x := x)) :=
  continuous_subtype_val.comp forgetContinuous

omit [Generated E] [Generated B] in
private theorem ve {a b : Fiber p x} (h : val a = val b) : a = b :=
  forgetK.injective (Subtype.ext h)

private def into (L : C(A,E)) (h : ∀ a, p (L a) = x) : C(A,Fiber p x) :=
  ⟨fun a => forgetK.symm ⟨L a,h a⟩, liftContinuous (L.continuous.subtype_mk h)⟩

private theorem uniqueEnds (hp : IsHurewiczFibration.{u,v,u} p)
    {γ δ : Path x y} {f g} (hf : Along p γ f) (hg : Along p δ g)
    (h : γ.Homotopic δ) : ContinuousMap.Homotopic f g := by
  obtain ⟨L,l0,l,l1⟩ := hf
  obtain ⟨R,r0,r,r1⟩ := hg
  obtain ⟨W⟩ := h
  obtain ⟨H,h0,h1,hp'⟩ := compareEnds hp L R
    ⟨fun q => W q.2,W.continuous.comp continuous_snd⟩ (fun _ => y)
    (fun a => (l0 a).trans (r0 a).symm)
    (fun a s => (l a 0).trans (γ.source.trans (W.source s).symm))
    (fun a t => (l a t).trans (W.apply_zero t).symm)
    (fun a t => (r a t).trans (W.apply_one t).symm) (fun _ s => W.target s)
  let := generatedProduct (Fiber p x) I
  let k := into (p := p) H (fun a => hp' a.1 a.2)
  exact ⟨{ toFun := fun q => k q.swap
           continuous_toFun := k.continuous.comp continuous_swap
           map_zero_left := fun a => ve ((h0 a).trans (l1 a))
           map_one_left := fun a => ve ((h1 a).trans (r1 a)) }⟩

omit [Generated E] [Generated B] in
private theorem composeAlong {γ : Path x y} {δ : Path y z} {f g}
    (hf : Along p γ f) (hg : Along p δ g) : Along p (γ.trans δ) (g.comp f) := by
  obtain ⟨L,l0,l,l1⟩ := hf
  obtain ⟨R,r0,r,r1⟩ := hg
  let U (a : Fiber p x) : Path (val a) (val (f a)) :=
    ⟨⟨fun t => L (a,t),by fun_prop⟩,l0 a,l1 a⟩
  let V (a : Fiber p x) : Path (val (f a)) (val (g (f a))) :=
    ⟨⟨fun t => R (f a,t),by fun_prop⟩,r0 _,r1 _⟩
  refine ⟨⟨fun q => ((U q.1).trans (V q.1)) q.2,
    Path.trans_continuous_family U L.continuous V
      (R.continuous.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd))⟩,
    fun a => ((U a).trans (V a)).source, ?_, fun a => ((U a).trans (V a)).target⟩
  intro a t
  change p (((U a).trans (V a)) t) = _
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact l _ _
  · exact r _ _

theorem transport : Spec.transportType.{u,v} := by
  intro E B _ _ _ _ p hp
  have refl (x : B) : Along p (Path.refl x) (ContinuousMap.id _) :=
    ⟨⟨fun z => val z.1,cv.comp continuous_fst⟩,fun _ => rfl,
      fun a _ => (forgetK a).property,fun _ => rfl⟩
  refine ⟨?_,fun h k => uniqueEnds hp h k,refl,fun h k => composeAlong h k,?_⟩
  · intro x y γ
    obtain ⟨L,h0,h⟩ := lift hp (A := Fiber p x)
      ⟨fun z => γ z.2,γ.continuous.comp continuous_snd⟩ ⟨val,cv⟩
      (fun a => (forgetK a).property.trans γ.source.symm)
    exact ⟨into (p := p) ⟨fun a => L (a,1),by fun_prop⟩
      (fun a => (h a 1).trans γ.target),L,h0,h,fun _ => rfl⟩
  · intro x y γ f g h k
    exact ⟨uniqueEnds hp (composeAlong h k) (refl x) (Path.Homotopic.trans_symm γ),
      uniqueEnds hp (composeAlong k h) (refl y) (Path.Homotopic.symm_trans γ)⟩

private theorem roundTrip (hp : IsHurewiczFibration.{u,v,u} p)
    (L R : C(A × I,E)) (y : A → B)
    (seam : ∀ x, R (x,0) = L (x,1))
    (rev : ∀ x t, p (R (x,t)) = p (L (x,σ t)))
    (base : ∀ x, p (L (x,0)) = y x) :
    ∃ H : C(A × I,E), (∀ x, H (x,0) = R (x,1)) ∧
      (∀ x, H (x,1) = L (x,0)) ∧ ∀ x s, p (H (x,s)) = y x := by
  obtain ⟨H,h0,h1,h⟩ := compareEnds hp R
    ⟨fun q => L (q.1,σ q.2),by fun_prop⟩
    ⟨fun q => p (R (q.1,q.2.2)),by fun_prop⟩ y
    (fun x => by simpa using seam x) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x t => (rev x t).symm)
    (fun x _ => (rev x 1).trans (by simpa using base x))
  exact ⟨H,h0,fun x => by simpa using h1 x,h⟩

variable {m : ℕ} {a : C(Cube m,B)}
omit [Generated E] [Generated B] in
private theorem cp : Continuous (point (p := p) (a := a)) :=
  (continuous_subtype_val.comp forgetContinuous).snd

omit [Generated E] [Generated B] in
private theorem ce : Continuous (entry (p := p) (a := a)) :=
  (continuous_subtype_val.comp forgetContinuous).fst

private def sectionMap {D : Type*} [TopologicalSpace D] [UCompactlyGeneratedSpace.{u} D]
    (e : C(D,E)) (d : C(D,Cube m)) (h : ∀ x, p (e x) = a (d x)) :
    C(D,Total p a) :=
  ⟨fun x => pair (e x) (d x) (h x),
    liftContinuous ((e.continuous.prodMk d.continuous).subtype_mk h)⟩

theorem disk : Spec.diskType.{u,v} := by
  intro E B _ _ _ _ p hp m a c
  let b : C(Cube m × I,B) := ⟨fun z => a (fun i => Set.Icc.convexComb (z.1 i) (c i) z.2),
    a.continuous.comp (continuous_pi fun i =>
      Set.Icc.continuous_convexComb_prod.comp (f := fun z : Cube m × I => (z.1 i,c i,z.2))
        (((continuous_apply i).comp continuous_fst).prodMk
          (continuous_const.prodMk continuous_snd)))⟩
  have b0 (x : Cube m) : b (x,0) = a x := by simp [b]
  have b1 (x : Cube m) : b (x,1) = a c := by simp [b]
  obtain ⟨L,l0,l⟩ := lift hp (A := Total p a)
    ⟨fun q => b (point q.1,q.2),b.continuous.comp ((cp.comp continuous_fst).prodMk continuous_snd)⟩
    ⟨entry,ce⟩ (fun z => (forgetK z).property.trans (b0 _).symm)
  change ∀ z t, p (L (z,t)) = b (point z,t) at l
  let f : C(Total p a,Fiber p (a c)) := into (p := p) ⟨fun z => L (z,1),by fun_prop⟩
    (fun z => (l z 1).trans (b1 _))
  let := generatedProduct (Fiber p (a c)) (Cube m)
  obtain ⟨R,r0,r⟩ := lift hp (A := Fiber p (a c) × Cube m)
    ⟨fun q => b (q.1.2,σ q.2),by fun_prop⟩
    ⟨fun q => val q.1,cv.comp continuous_fst⟩
    (fun z => (forgetK z.1).property.trans (by simp [b1]))
  change ∀ z t, p (R (z,t)) = b (z.2,σ t) at r
  let g : C(Fiber p (a c) × Cube m,E) := ⟨fun z => R (z,1),by fun_prop⟩
  have hg (z : Fiber p (a c) × Cube m) : p (g z) = a z.2 :=
    (r z 1).trans (by simp [b0])
  refine ⟨f,g,fun y x => hg (y,x),?_,?_⟩
  · let k : C(Total p a,Fiber p (a c) × Cube m) :=
      ⟨fun z => (f z,point z),f.continuous.prodMk cp⟩
    obtain ⟨H,h0,h1,h⟩ := roundTrip hp L ⟨fun q => R (k q.1,q.2),by fun_prop⟩
      (fun z => a (point z)) (fun z => r0 (k z))
      (fun z t => (r (k z) t).trans (l z (σ t)).symm)
      (fun z => (l z 0).trans (b0 _))
    exact ⟨H,h0,fun z => (h1 z).trans (l0 z),h⟩
  · let k := sectionMap (p := p) (a := a) g ⟨Prod.snd,continuous_snd⟩ hg
    obtain ⟨H,h0,h1,h⟩ := roundTrip hp R ⟨fun q => L (k q.1,q.2),by fun_prop⟩
      (fun _ => a c) (fun z => l0 (k z))
      (fun z t => (l (k z) t).trans (by
        rw [r,unitInterval.symm_symm]; rfl))
      (fun z => (r z 0).trans (by simp [b1]))
    let := generatedProduct (Fiber p (a c) × Cube m) I
    exact ⟨into (p := p) H (fun q => h q.1 q.2),fun y x => ve (h0 (y,x)),
      fun y x => ve ((h1 (y,x)).trans (r0 _))⟩

private theorem serre (hp : IsHurewiczFibration.{u,v,u} p) : IsSerreFibration p := by
  intro n b g h
  obtain ⟨L,h0,hL⟩ := lift hp (A := ULift.{u} (Cube n))
    ⟨fun z => b (forgetK.symm (z.1.down,z.2)), b.continuous.comp
      ((product (Cube n) I).comp ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd))⟩
    ⟨fun x => g x.down,g.continuous.comp continuous_uliftDown⟩ (fun x => h x.down)
  exact ⟨⟨fun z => L (ULift.up (forgetK z).1,(forgetK z).2),
    L.continuous.comp ((continuous_uliftUp.comp forgetContinuous.fst).prodMk forgetContinuous.snd)⟩,
    fun x => h0 (ULift.up x),fun x t => hL (ULift.up x) t⟩

private theorem closedBd (n : ℕ) : IsClosed (bd n) := by
  unfold bd
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

omit [Generated E] in
private theorem pasteFaces (l : C(Cube m,E)) (H : C(↥(bd m) × I,E))
    (seam : ∀ x, H (x,0) = l x.val) :
    ∃ G : C(↥(faces m),E), (∀ z, z.val.2 = 0 → G z = l z.val.1) ∧
      ∀ z (h : z.val.1 ∈ bd m), G z = H (⟨z.val.1,h⟩,z.val.2) := by
  classical
  let G (z : faces m) := if h : z.val.1 ∈ bd m then H (⟨z.val.1,h⟩,z.val.2)
    else l z.val.1
  have h0 (z : faces m) (hz : z.val.2 = 0) : G z = l z.val.1 := by
    unfold G
    split
    · rw [hz,seam]
    · rfl
  have hs (z : faces m) (h : z.val.1 ∈ bd m) :
      G z = H (⟨z.val.1,h⟩,z.val.2) := dite_eq_left h
  refine ⟨⟨G,?_⟩,h0,hs⟩
  let S := {z : faces m | z.val.1 ∈ bd m}
  let T := {z : faces m | z.val.2 = 0}
  have cs : ContinuousOn G S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have c : Continuous fun z : S => z.val.val :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (H.continuous.comp ((c.fst.subtype_mk (fun z => z.property)).prodMk c.snd)).congr
      (fun z => (hs z.val z.property).symm)
  have ct : ContinuousOn G T :=
    (l.continuous.comp continuous_subtype_val.fst).continuousOn.congr
      (fun z h => h0 z h)
  have cov : S ∪ T = Set.univ := Set.eq_univ_of_forall fun z => Or.symm z.property
  rw [← continuousOn_univ,← cov]
  exact cs.union_of_isClosed ct ((closedBd m).preimage continuous_subtype_val.fst)
    (isClosed_eq continuous_subtype_val.snd continuous_const)

theorem extension : Spec.extensionType.{u,v} := by
  intro E B _ _ _ _ p hp m a c f hf s hs
  let := raiseProbes.{0,u} (Cube m)
  let := raiseProbes.{0,u} ↥(bd m)
  constructor
  · rintro ⟨l,hl,e⟩
    let k := sectionMap (p := p) (a := a) l (ContinuousMap.id _) hl
    refine ⟨f.comp k,fun x => congrArg f ?_⟩
    exact forgetK.injective (Subtype.ext (Prod.ext (e x) rfl))
  rintro ⟨k,hk⟩
  obtain ⟨g,hg,⟨H,h0,h1,hH⟩,_⟩ := hf
  let d := sectionMap (p := p) (a := a) s ⟨Subtype.val,continuous_subtype_val⟩ hs
  let l : C(Cube m,E) := ⟨fun x => g (k x,x),by fun_prop⟩
  let W : C(↥(bd m) × I,E) := ⟨fun q => H (d q.1,q.2),by fun_prop⟩
  have seam (x : bd m) : W (x,0) = l x.val := by
    refine (h0 (d x)).trans ?_
    change g (f (d x),x.val) = g (k x.val,x.val)
    rw [hk]
    rfl
  obtain ⟨G,G0,Gs⟩ := pasteFaces l W seam
  have proj (z : faces m) : p (G z) = a z.val.1 := by
    rcases z.property with h|h
    · rw [G0 z h]
      exact hg _ _
    · rw [Gs z h]
      exact hH (d ⟨_,h⟩) _
  obtain ⟨L,e,q⟩ := HPrism.relativeDiskLift p (serre hp) m
    ⟨fun z => a z.1,a.continuous.comp continuous_fst⟩ G proj
  refine ⟨⟨fun x => L (x,1),by fun_prop⟩,fun x => q (x,1),?_⟩
  intro x
  let z : faces m := ⟨(x.val,1),Or.inr x.property⟩
  exact (e z).trans ((Gs z x.property).trans (h1 (d x)))

end JointTopology.Homotopy.HTransport
