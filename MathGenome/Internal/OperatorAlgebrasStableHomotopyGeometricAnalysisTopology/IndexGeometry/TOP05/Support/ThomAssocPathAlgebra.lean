import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocPathAlgebra
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomAssocGlue

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.PathAlgebra
open ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Exports
abbrev Relative := @PathAlgebra.Relative
abbrev Path := @PathAlgebra.Path
abbrev cls := @PathAlgebra.cls
abbrev ident := @PathAlgebra.ident
abbrev comp := @PathAlgebra.comp
abbrev inv := @PathAlgebra.inv
abbrev res := @PathAlgebra.res
abbrev restrictStep := @PathAlgebra.restrictStep
abbrev Corrections := @PathAlgebra.Corrections
end Exports

section
variable [ModelCategory Sp.{0}] {V X Y : Sp.{0}} (K : PathObject V)
  {a b c d : X ⟶ V}

lemma cls_h {p q : K.RightHomotopy a b} (e : p.h = q.h) : cls K p = cls K q := by
  cases p
  cases q
  cases e
  rfl

@[simp] lemma cls_out (x : Path K a b) : cls K (Quot.out x) = x := Quot.out_eq x

lemma cong_cls {T : Sort*} (f : K.RightHomotopy a b → T)
    (hf : ∀ p q, Relative K p q → f p = f q)
    {p q : K.RightHomotopy a b} (e : cls K p = cls K q) : f p = f q :=
  congrArg (Quot.lift f (fun p q => hf p q)) e

lemma cylLift {A B : Sp.{0}} (D : Cylinder X) [D.IsGood] (p : A ⟶ B)
    [Fibration p] [WeakEquivalence p] (u v : X ⟶ A) (w : D.I ⟶ B)
    (e : D.i₀ ≫ w = u ≫ p) (f : D.i₁ ≫ w = v ≫ p) :
    ∃ l : D.I ⟶ A, D.i₀ ≫ l = u ∧ D.i₁ ≫ l = v ∧ l ≫ p = w := by
  have sq : CommSq (coprod.desc u v) D.i p w := by
    constructor
    apply coprod.hom_ext <;> simp only [coprod.inl_desc_assoc,coprod.inr_desc_assoc,
      Precylinder.inl_i_assoc,Precylinder.inr_i_assoc,e,f]
  exact ⟨sq.lift,by rw [← D.inl_i,Category.assoc,sq.fac_left,coprod.inl_desc],
    by rw [← D.inr_i,Category.assoc,sq.fac_left,coprod.inr_desc],sq.fac_right⟩

lemma res_cls (u : Y ⟶ X) {a' b' : Y ⟶ V} (ea : u ≫ a = a') (eb : u ≫ b = b')
    (p : K.RightHomotopy a b) : res K u ea eb (cls K p) = cls K (pre K u ea eb p) := by
  unfold res
  refine cong_cls K (fun t => cls K (pre K u ea eb t)) ?_ (cls_out K (cls K p))
  rintro h k ⟨D,hD,H,e,f⟩
  obtain ⟨E,hE⟩ := Cylinder.exists_very_good Y
  obtain ⟨l,l₀,l₁,lp⟩ := cylLift E D.π (u ≫ D.i₀) (u ≫ D.i₁) (E.π ≫ u)
    (by simp) (by simp)
  apply Quot.sound
  exact ⟨E,hE,pre K l (by rw [← Category.assoc,lp,Category.assoc,ea])
    (by rw [← Category.assoc,lp,Category.assoc,eb]) H,
    by simp only [pre,← Category.assoc,l₀]; rw [Category.assoc,e],
    by simp only [pre,← Category.assoc,l₁]; rw [Category.assoc,f]⟩

lemma res_id (x : Path K a b) :
    res K (𝟙 X) (Category.id_comp a) (Category.id_comp b) x = x := by
  unfold res
  refine (cls_h K (q := Quot.out x) ?_).trans (cls_out K x)
  exact Category.id_comp _

lemma res_res {W : Sp.{0}} (u : Y ⟶ X) (w : W ⟶ Y) (x : Path K a b) :
    res K w rfl rfl (res K u rfl rfl x) =
      res K (w ≫ u) (Category.assoc w u a) (Category.assoc w u b) x := by
  unfold res
  change res K w rfl rfl (cls K (pre K u rfl rfl (Quot.out x))) = _
  rw [res_cls]
  exact cls_h K (Category.assoc w u _).symm

variable [K.IsVeryGood] [IsCofibrant X]

lemma relative_related {h k : K.RightHomotopy a b} (r : Relative K h k) :
    Glue.Related K h.h k.h := by
  obtain ⟨D,hD,H,e,f⟩ := r
  let t := factorizationData (trivialCofibrations _) (fibrations _)
    (pullback.lift (𝟙 K.P) (𝟙 K.P) (by simp) : K.P ⟶ pullback K.p K.p)
  have ep : (D.π ≫ h.h) ≫ K.p = H.h ≫ K.p := by
    apply prod.hom_ext <;> simp
  have sq : CommSq (h.h ≫ t.i) D.i₀ t.p (pullback.lift _ _ ep) := by
    constructor
    rw [Category.assoc,t.fac]
    apply pullback.hom_ext <;> simp [e]
  let u := D.i₁ ≫ sq.lift
  have eu : u ≫ t.p = pullback.lift h.h k.h (by apply prod.hom_ext <;> simp :
      h.h ≫ K.p = k.h ≫ K.p) := by
    unfold u
    rw [Category.assoc,sq.fac_right]
    apply pullback.hom_ext <;> simp [f]
  let s := t.p ≫ pullback.fst K.p K.p
  let r := t.p ≫ pullback.snd K.p K.p
  have es : t.i ≫ s = 𝟙 _ := by rw [← Category.assoc,t.fac]; exact pullback.lift_fst _ _ _
  have er : t.i ≫ r = 𝟙 _ := by rw [← Category.assoc,t.fac]; exact pullback.lift_snd _ _ _
  have eq : s ≫ K.p = r ≫ K.p := by simp only [s,r,Category.assoc,pullback.condition]
  refine .single ⟨_,u,s,r,by unfold s; infer_instance,weakEquivalence_of_precomp_of_fac es,
    by unfold r; infer_instance,weakEquivalence_of_precomp_of_fac er,?_,?_,?_,?_⟩
  · simpa only [Category.assoc,PrepathObject.p_fst] using congrArg (· ≫ prod.fst) eq
  · simpa only [Category.assoc,PrepathObject.p_snd] using congrArg (· ≫ prod.snd) eq
  · rw [← Category.assoc,eu,pullback.lift_fst]
  · rw [← Category.assoc,eu,pullback.lift_snd]

lemma related_of_eq (h k : K.RightHomotopy a b) (e : cls K h = cls K k) :
    Glue.Related K h.h k.h := by
  have r := Quot.eqvGen_exact e
  clear e
  induction r with
  | rel _ _ r => exact relative_related K r
  | refl => exact .refl
  | symm _ _ _ ih => exact Glue.reverse K ih
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

omit [K.IsVeryGood] [IsCofibrant X] in
lemma through_trivial {A B : Sp.{0}} (p : A ⟶ B) [Fibration p] [WeakEquivalence p]
    (l : A ⟶ K.P) (r : B ⟶ V ⨯ V) (e : l ≫ K.p = p ≫ r)
    (u v : X ⟶ A) (h : u ≫ p = v ≫ p) (s t : K.RightHomotopy a b)
    (es : u ≫ l = s.h) (et : v ≫ l = t.h) : cls K s = cls K t := by
  obtain ⟨D,hD⟩ := Cylinder.exists_very_good X
  obtain ⟨w,w₀,w₁,wp⟩ := cylLift D p u v (D.π ≫ u ≫ p) (by simp) (by simp [h])
  have eq : (w ≫ l) ≫ K.p = D.π ≫ s.h ≫ K.p := by
    rw [← es,Category.assoc,Category.assoc,e,← Category.assoc w,wp]
    simp only [Category.assoc]
  apply Quot.sound
  refine ⟨D,hD,⟨w ≫ l,?_,?_⟩,by rw [← Category.assoc,w₀,es],
    by rw [← Category.assoc,w₁,et]⟩
  · simpa only [Category.assoc,PrepathObject.p_fst,s.h₀] using congrArg (· ≫ prod.fst) eq
  · simpa only [Category.assoc,PrepathObject.p_snd,s.h₁] using congrArg (· ≫ prod.snd) eq

omit [IsCofibrant X] in
lemma unique_fill {s t : K.RightHomotopy a b} (i : Y ⟶ X) [Cofibration i]
    [WeakEquivalence i] (e : i ≫ s.h = i ≫ t.h) : cls K s = cls K t := by
  let m := factorizationData (trivialCofibrations _) (fibrations _)
    (pullback.lift (𝟙 K.P) (𝟙 K.P) (by simp) : K.P ⟶ pullback K.p K.p)
  have ep : s.h ≫ K.p = t.h ≫ K.p := by apply prod.hom_ext <;> simp
  have sq : CommSq (i ≫ s.h ≫ m.i) i m.p (pullback.lift _ _ ep) := by
    constructor
    rw [Category.assoc,Category.assoc,m.fac]
    apply pullback.hom_ext <;> simp [e]
  let p := m.p ≫ pullback.fst K.p K.p
  let l := m.p ≫ pullback.snd K.p K.p
  have fac : m.i ≫ p = 𝟙 _ := by rw [← Category.assoc,m.fac]; exact pullback.lift_fst _ _ _
  have : WeakEquivalence p := weakEquivalence_of_precomp_of_fac fac
  refine through_trivial K p l K.p (by simp only [l,p,Category.assoc,pullback.condition])
    (s.h ≫ m.i) sq.lift ?_ s t ?_ ?_
  · rw [Category.assoc,fac,Category.comp_id]
    unfold p
    rw [← Category.assoc,sq.fac_right,pullback.lift_fst]
  · unfold l
    rw [Category.assoc,← Category.assoc m.i,m.fac,pullback.lift_snd,Category.comp_id]
  · unfold l
    rw [← Category.assoc,sq.fac_right,pullback.lift_snd]

lemma normal_lift (J : PathObject V) (h : J.RightHomotopy a b)
    (u : X ⟶ (span J).Z) (e : u ≫ (span J).p = h.h)
    (t : K.RightHomotopy a b)
    (et : letI : WeakEquivalence (span J).i := weakEquivalence_of_postcomp_of_fac (span J).fac
          u ≫ (compareSq K J).lift = t.h) : cls K (normalize K J h) = cls K t := by
  have : WeakEquivalence (span J).i := weakEquivalence_of_postcomp_of_fac (span J).fac
  have sq : CommSq (initial.to _) (initial.to X) (span J).p h.h := ⟨Subsingleton.elim _ _⟩
  exact through_trivial K (span J).p (compareSq K J).lift J.p (compareSq K J).fac_right
    sq.lift u (sq.fac_right.trans e.symm) _ _ rfl et

lemma normal_res [IsCofibrant Y] (J : PathObject V) (u : Y ⟶ X) {a' b' : Y ⟶ V}
    (ea : u ≫ a = a') (eb : u ≫ b = b') (h : J.RightHomotopy a b) :
    res K u ea eb (cls K (normalize K J h)) = cls K (normalize K J (pre J u ea eb h)) := by
  rw [res_cls]
  have sq : CommSq (initial.to _) (initial.to X) (span J).p h.h := ⟨Subsingleton.elim _ _⟩
  exact (normal_lift K J _ (u ≫ sq.lift) (by rw [Category.assoc,sq.fac_right]; rfl)
    _ (Category.assoc _ _ _)).symm

lemma normal_cong (J : PathObject V) (p q : J.RightHomotopy a b) (r : Relative J p q) :
    cls K (normalize K J p) = cls K (normalize K J q) := by
  obtain ⟨D,hD,H,e,f⟩ := r
  have s : CommSq (initial.to _) (initial.to X) (span J).p p.h := ⟨Subsingleton.elim _ _⟩
  have t : CommSq (initial.to _) (initial.to X) (span J).p q.h := ⟨Subsingleton.elim _ _⟩
  obtain ⟨w,w₀,w₁,wp⟩ := cylLift D (span J).p s.lift t.lift H.h
    (e.trans s.fac_right.symm) (f.trans t.fac_right.symm)
  have : WeakEquivalence (span J).i := weakEquivalence_of_postcomp_of_fac (span J).fac
  let l := (compareSq K J).lift
  have eq : (w ≫ l) ≫ K.p = H.h ≫ J.p := by
    rw [Category.assoc,(compareSq K J).fac_right,← Category.assoc,wp]
  apply Quot.sound
  refine ⟨D,hD,⟨w ≫ l,?_,?_⟩,by rw [← Category.assoc,w₀]; rfl,
    by rw [← Category.assoc,w₁]; rfl⟩
  · simpa only [Category.assoc,PrepathObject.p_fst,H.h₀] using congrArg (· ≫ prod.fst) eq
  · simpa only [Category.assoc,PrepathObject.p_snd,H.h₁] using congrArg (· ≫ prod.snd) eq

lemma inv_cls (p : K.RightHomotopy a b) :
    inv K (cls K p) = cls K (normalize K K.symm p.symm) := by
  refine cong_cls K (fun h => cls K (normalize K K.symm h.symm)) ?_ (cls_out K (cls K p))
  rintro x y ⟨D,hD,H,e,f⟩
  exact normal_cong K K.symm _ _ ⟨D,hD,H.symm,e,f⟩

variable [IsFibrant V]

lemma comp_cls (p : K.RightHomotopy a b) (q : K.RightHomotopy b c) :
    comp K (cls K p) (cls K q) = cls K (normalize K (K.trans K) (p.trans q)) := by
  let F := fun (x : K.RightHomotopy a b) (y : K.RightHomotopy b c) =>
    cls K (normalize K (K.trans K) (x.trans y))
  refine Eq.trans (cong_cls K (fun x => F x (Quot.out (cls K q))) ?_ (cls_out K (cls K p)))
    (cong_cls K (F p) ?_ (cls_out K (cls K q)))
  · rintro x y ⟨D,hD,H,e,f⟩
    let z := Quot.out (cls K q)
    apply normal_cong
    refine ⟨D,hD,H.trans (pre K D.π rfl rfl z),?_,?_⟩ <;>
      apply pullback.hom_ext <;>
      simp only [PrepathObject.RightHomotopy.trans_h,Category.assoc,pullback.lift_fst,
        pullback.lift_snd,e,f,pre,Precylinder.i₀_π_assoc,Precylinder.i₁_π_assoc,z]
  · rintro x y ⟨D,hD,H,e,f⟩
    apply normal_cong
    refine ⟨D,hD,(pre K D.π rfl rfl p).trans H,?_,?_⟩ <;>
      apply pullback.hom_ext <;>
      simp only [PrepathObject.RightHomotopy.trans_h,Category.assoc,pullback.lift_fst,
        pullback.lift_snd,e,f,pre,Precylinder.i₀_π_assoc,Precylinder.i₁_π_assoc]

section
variable [IsCofibrant Y] (u : Y ⟶ X) {a' b' c' : Y ⟶ V}
    (ea : u ≫ a = a') (eb : u ≫ b = b') (ec : u ≫ c = c')

lemma res_comp (x : Path K a b) (y : Path K b c) :
    res K u ea ec (comp K x y) = comp K (res K u ea eb x) (res K u eb ec y) := by
  obtain ⟨p,rfl⟩ := Quot.exists_rep x
  obtain ⟨q,rfl⟩ := Quot.exists_rep y
  change res K u ea ec (comp K (cls K p) (cls K q)) =
    comp K (res K u ea eb (cls K p)) (res K u eb ec (cls K q))
  rw [comp_cls,normal_res,res_cls,res_cls,comp_cls]
  congr 2
  have he : pre (K.trans K) u ea ec (p.trans q) =
      (pre K u ea eb p).trans (pre K u eb ec q) := by
    have ext {s t : (K.trans K).RightHomotopy a' c'} (h : s.h = t.h) : s = t := by
      cases s; cases t; cases h; rfl
    apply ext
    apply pullback.hom_ext <;> simp [pre]
  exact he

omit [IsFibrant V] in
lemma res_inv (x : Path K a b) :
    res K u eb ea (inv K x) = inv K (res K u ea eb x) := by
  obtain ⟨p,rfl⟩ := Quot.exists_rep x
  change res K u eb ea (inv K (cls K p)) = inv K (res K u ea eb (cls K p))
  rw [inv_cls,normal_res,res_cls,inv_cls]
  rfl

omit [K.IsVeryGood] [IsFibrant V] [IsCofibrant X] [IsCofibrant Y] in
lemma res_ident : res K u ea ea (ident K a) = ident K a' := by
  unfold ident
  rw [res_cls]
  apply cls_h
  simp [pre,← Category.assoc,ea]

theorem restrict_all (x : Path K a b) (y : Path K b c) (p : K.RightHomotopy a b) :
    res K u ea eb (cls K p) = cls K (pre K u ea eb p) ∧
    res K u ea ec (comp K x y) = comp K (res K u ea eb x) (res K u eb ec y) ∧
    res K u eb ea (inv K x) = inv K (res K u ea eb x) ∧
    res K u ea ea (ident K a) = ident K a' :=
  ⟨res_cls K u ea eb p,res_comp K u ea eb ec x y,res_inv K u ea eb x,res_ident K u ea⟩
end

omit [IsFibrant V] in
lemma normal_based (J : PathObject V) (h : J.RightHomotopy a b)
    (i : Y ⟶ X) [Cofibration i] (v : Y ⟶ V) (e : i ≫ h.h = v ≫ J.ι) :
    ∃ t : K.RightHomotopy a b, i ≫ t.h = v ≫ K.ι ∧ cls K (normalize K J h) = cls K t := by
  have sq : CommSq (v ≫ (span J).i) i (span J).p h.h := by
    constructor
    rw [Category.assoc,(span J).fac,e]
  have : WeakEquivalence (span J).i := weakEquivalence_of_postcomp_of_fac (span J).fac
  let l := (compareSq K J).lift
  have eq : (sq.lift ≫ l) ≫ K.p = h.h ≫ J.p := by
    rw [Category.assoc,(compareSq K J).fac_right,← Category.assoc,sq.fac_right]
  refine ⟨⟨sq.lift ≫ l,?_,?_⟩,?_,normal_lift K J h sq.lift sq.fac_right _ rfl⟩
  · simpa only [Category.assoc,PrepathObject.p_fst,h.h₀] using congrArg (· ≫ prod.fst) eq
  · simpa only [Category.assoc,PrepathObject.p_snd,h.h₁] using congrArg (· ≫ prod.snd) eq
  · dsimp only [l]
    rw [← Category.assoc,sq.fac_left,Category.assoc,(compareSq K J).fac_left]

/-- A path on the cylinder, constant at the first face and representing x at the last. -/
def Tracks (D : Cylinder X) (v : X ⟶ V) (A B : D.I ⟶ V) (x : Path K a b) : Prop :=
  ∃ p : K.RightHomotopy A B, D.i₀ ≫ p.h = v ≫ K.ι ∧
    ∃ (ea : D.i₁ ≫ A = a) (eb : D.i₁ ≫ B = b), res K D.i₁ ea eb (cls K p) = x

section
variable {D : Cylinder X} [D.IsVeryGood] {v : X ⟶ V} {A B C : D.I ⟶ V}
  {x : Path K a b} {y : Path K b c}
omit [IsFibrant V] in
lemma Tracks.eq {z : Path K a b} (p : Tracks K D v A B x) (q : Tracks K D v A B z) :
    x = z := by
  obtain ⟨s,es,ea,eb,rfl⟩ := p
  obtain ⟨t,et,_,_,rfl⟩ := q
  rw [unique_fill K D.i₀ (es.trans et.symm)]

omit [IsFibrant V] in
lemma Tracks.inverse (p : Tracks K D v A B x) : Tracks K D v B A (inv K x) := by
  obtain ⟨s,es,ea,eb,rfl⟩ := p
  obtain ⟨t,et,e⟩ := normal_based K K.symm s.symm D.i₀ v es
  exact ⟨t,et,eb,ea,by rw [← e,← inv_cls,res_inv]⟩

lemma Tracks.mul (p : Tracks K D v A B x) (q : Tracks K D v B C y) :
    Tracks K D v A C (comp K x y) := by
  obtain ⟨s,es,ea,eb,rfl⟩ := p
  obtain ⟨t,et,_,ec,rfl⟩ := q
  have h : D.i₀ ≫ (s.trans t).h = v ≫ (K.trans K).ι := by
    apply pullback.hom_ext <;> simp [PathObject.trans,PrepathObject.trans,es,et]
  obtain ⟨r,er,e⟩ := normal_based K (K.trans K) (s.trans t) D.i₀ v h
  exact ⟨r,er,ea,ec,by rw [← e,← comp_cls,res_comp K D.i₁ ea eb ec]⟩

omit [K.IsVeryGood] [IsFibrant V] [IsCofibrant X] [D.IsVeryGood] in
lemma tracks_id (e : D.i₀ ≫ A = v) (f : D.i₁ ≫ A = a) : Tracks K D v A A (ident K a) :=
  ⟨.refl K A,by simp [← Category.assoc,e],f,f,res_ident K D.i₁ f⟩

omit [IsCofibrant X] in
lemma track (x : Path K a b) (e : D.i₀ ≫ A = v) (f : D.i₁ ≫ A = a) :
    ∃ B : D.I ⟶ V, D.i₀ ≫ B = v ∧ D.i₁ ≫ B = b ∧ Tracks K D v A B x := by
  let t := Quot.out x
  obtain ⟨l,l₀,l₁,lp⟩ := cylLift D K.p₀ (v ≫ K.ι) t.h A (by simp [e]) (by simp [f])
  have g : D.i₁ ≫ l ≫ K.p₁ = b := by rw [← Category.assoc,l₁,t.h₁]
  refine ⟨l ≫ K.p₁,by rw [← Category.assoc,l₀]; simp,g,⟨l,lp,rfl⟩,l₀,f,g,?_⟩
  rw [res_cls]
  exact (cls_h K (q := t) l₁).trans (cls_out K x)
end

lemma all_laws (x : Path K a b) (y : Path K b c) (z : Path K c d) :
    comp K (comp K x y) z = comp K x (comp K y z) ∧
    comp K (ident K a) x = x ∧ comp K x (ident K b) = x ∧
    comp K x (inv K x) = ident K a ∧ comp K (inv K x) x = ident K b := by
  obtain ⟨D,hD⟩ := Cylinder.exists_very_good X
  have e : D.i₀ ≫ D.π ≫ a = a := by simp
  have f : D.i₁ ≫ D.π ≫ a = a := by simp
  obtain ⟨B,b₀,b₁,p⟩ := track K x e f
  obtain ⟨C,c₀,c₁,q⟩ := track K y b₀ b₁
  obtain ⟨E,_,_,r⟩ := track K z c₀ c₁
  have i := tracks_id K e f
  have j := tracks_id K b₀ b₁
  have s := Tracks.inverse K p
  exact ⟨Tracks.eq K (Tracks.mul K (Tracks.mul K p q) r) (Tracks.mul K p (Tracks.mul K q r)),
    Tracks.eq K (Tracks.mul K i p) p,Tracks.eq K (Tracks.mul K p j) p,
    Tracks.eq K (Tracks.mul K p s) i,Tracks.eq K (Tracks.mul K s p) j⟩

lemma assoc (x : Path K a b) (y : Path K b c) (z : Path K c d) :
    comp K (comp K x y) z = comp K x (comp K y z) := (all_laws K x y z).1

@[simp] lemma id_comp (x : Path K a b) : comp K (ident K a) x = x :=
  (all_laws K x (ident K b) (ident K b)).2.1

@[simp] lemma comp_id (x : Path K a b) : comp K x (ident K b) = x :=
  (all_laws K x (ident K b) (ident K b)).2.2.1

@[simp] lemma comp_inv (x : Path K a b) : comp K x (inv K x) = ident K a :=
  (all_laws K x (ident K b) (ident K b)).2.2.2.1

@[simp] lemma inv_comp (x : Path K a b) : comp K (inv K x) x = ident K b :=
  (all_laws K x (ident K b) (ident K b)).2.2.2.2

end
open TelescopeSpec (next)

theorem related [ModelCategory Sp.{0}] {V X : Sp.{0}} (K : PathObject V)
    [K.IsVeryGood] [IsCofibrant X] {a b : X ⟶ V} (h k : K.RightHomotopy a b) :
    cls K h = cls K k → Glue.Related K h.h k.h := related_of_eq K h k

theorem laws [ModelCategory Sp.{0}] {V X : Sp.{0}} (K : PathObject V)
    [K.IsVeryGood] [IsFibrant V] [IsCofibrant X] {a b c d : X ⟶ V}
    (x : Path K a b) (y : Path K b c) (z : Path K c d) :
    comp K (comp K x y) z = comp K x (comp K y z) ∧
    comp K (ident K a) x = x ∧ comp K x (ident K b) = x ∧
    comp K x (inv K x) = ident K a ∧ comp K (inv K x) x = ident K b := all_laws K x y z

theorem restriction [ModelCategory Sp.{0}] {V X Y : Sp.{0}} (K : PathObject V)
    [K.IsVeryGood] [IsFibrant V] [IsCofibrant X] [IsCofibrant Y] {a b c : X ⟶ V}
    (u : Y ⟶ X) {a' b' c' : Y ⟶ V} (ea : u ≫ a = a') (eb : u ≫ b = b')
    (ec : u ≫ c = c') (x : Path K a b) (y : Path K b c) (p : K.RightHomotopy a b) :
    res K u ea eb (cls K p) = cls K (pre K u ea eb p) ∧
    res K u ea ec (comp K x y) = comp K (res K u ea eb x) (res K u eb ec y) ∧
    res K u eb ea (inv K x) = inv K (res K u ea eb x) ∧
    res K u ea ea (ident K a) = ident K a' := restrict_all K u ea eb ec x y p

theorem corrections_iff [ModelCategory Sp.{0}] {V : Sp.{0}} (K : PathObject V)
    [K.IsVeryGood] [IsFibrant V] (Z : Glue.SeqDiagram) (f g : Z ⟶ (Functor.const _).obj V)
    [∀ i, IsCofibrant (Z.obj i)] (h : ∀ i, K.RightHomotopy (f.app i) (g.app i)) :
    Corrections K Z f g h ↔ ∃ x : ∀ i, Path K (f.app i) (g.app i),
      ∀ i, restrictStep K Z f g i (x (next i)) = x i := by
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨fun i => comp K (l i) (cls K (h i)),fun i => ?_⟩
    have e := hl i
    unfold restrictStep at *
    rw [res_comp K _ (edge Z f i) (edge Z f i) (edge Z g i),← e,
      assoc,assoc,inv_comp,comp_id]
  · rintro ⟨x,hx⟩
    refine ⟨fun i => comp K (x i) (inv K (cls K (h i))),fun i => ?_⟩
    have e := hx i
    unfold restrictStep at *
    rw [res_comp K _ (edge Z f i) (edge Z g i) (edge Z f i),res_inv,e,
      assoc,← assoc K (inv K (cls K (h i))),inv_comp,id_comp]

theorem corrections_paths [ModelCategory Sp.{0}] {V : Sp.{0}} (K : PathObject V)
    [K.IsVeryGood] [IsFibrant V] (Z : Glue.SeqDiagram) (f g : Z ⟶ (Functor.const _).obj V)
    [∀ i, IsCofibrant (Z.obj i)] (h : ∀ i, K.RightHomotopy (f.app i) (g.app i)) :
    Corrections K Z f g h → ∃ t : ∀ i, K.RightHomotopy (f.app i) (g.app i),
      ∀ i, Glue.Related K (t i).h (Z.map (TelescopeSpec.step i) ≫ (t (next i)).h) := by
  intro c
  obtain ⟨x,hx⟩ := (corrections_iff K Z f g h).mp c
  refine ⟨fun i => Quot.out (x i),fun i => ?_⟩
  apply related K (Quot.out (x i)) (pre K (Z.map (TelescopeSpec.step i)) (edge Z f i) (edge Z g i) (Quot.out (x (next i))))
  rw [← res_cls,cls_out,cls_out]
  exact (hx i).symm
end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.PathAlgebra
