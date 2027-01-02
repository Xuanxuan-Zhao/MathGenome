import Mathlib.Analysis.Complex.Tietze
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Gluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RelativeK
import Mathlib.Topology.UrysohnsLemma

noncomputable section
namespace IndexGeometry.TOP05.Gluing
open RelativeKSpec BundleKSpec GluingSpec JointGeometry.Spectra.Specs
open BundleGroup
universe u
variable {X : Type u} [TopologicalSpace X] {A : Set X}
set_option maxHeartbeats 800000

def joinRep {D H : Family X} {E F : PlaneBundle ℂ X}
    (l : Identification D (single E) (ContinuousMap.id X) (ContinuousMap.id X))
    (k : Identification H (single F) (ContinuousMap.id X) (ContinuousMap.id X)) :
    Identification (whitney D H) (single (E.sum F)) (ContinuousMap.id X) (ContinuousMap.id X) where
  e x := ((l.e x).prodCongr (k.e x)).trans (BundleGroup.join E F x)
  cont := by
    intro T _ b v hv
    exact (joinCont E F b b.continuous _ _).mpr
      ⟨l.cont b (fun t => (v t).1) hv.1,k.cont b (fun t => (v t).2) hv.2⟩
  back := by
    intro T _ b v hv
    have c := (parts E F b b.continuous v).mp hv
    exact ⟨l.back b _ c.1,k.back b _ c.2⟩

lemma atomRep (E : PlaneBundle ℂ X) : Represents (single E) E :=
  ⟨⟨fun _ => LinearEquiv.refl _ _, by intro T _ b v h; exact h,
    by intro T _ b v h; exact h⟩⟩

lemma represent {D : Family X} (h : Presented D) : ∃ E, Represents D E := by
  induction h with
  | atom E => exact ⟨E,atomRep E⟩
  | sum _ _ i j =>
    obtain ⟨E,⟨l⟩⟩ := i
    obtain ⟨F,⟨k⟩⟩ := j
    exact ⟨_,⟨joinRep l k⟩⟩


lemma uniqueRep {D : Family X} {E F : PlaneBundle ℂ X}
    (i : Represents D E) (j : Represents D F) : Nonempty (E.Iso F) := by
  obtain ⟨l⟩ := i
  obtain ⟨k⟩ := j
  refine ⟨isoOf (fun x => (l.e x).symm.trans (k.e x)) ?_⟩
  intro T _ x hx v
  let b : C(T,X) := ⟨x,hx⟩
  let w := fun t => (l.e (x t)).symm (v t)
  constructor
  · intro hv
    exact k.cont b w (l.back b v hv)
  · intro hv
    have hc := k.back b (fun t => k.e (x t) (w t)) hv
    change D.test ((ContinuousMap.id X).comp b)
      (fun t => (k.e (x t)).symm (k.e (x t) (w t))) at hc
    simp only [LinearEquiv.symm_apply_apply] at hc
    have hd := l.cont b w hc
    change Good E x (fun t => l.e (x t) ((l.e (x t)).symm (v t))) at hd
    have he : (fun t => l.e (x t) ((l.e (x t)).symm (v t))) = v :=
      funext fun t => (l.e (x t)).apply_symm_apply (v t)
    exact he ▸ hd

lemma pullRep {Y : Type u} [TopologicalSpace Y] {D : Family X}
    {G : PlaneBundle ℂ Y} {f : C(X,Y)}
    (l : Identification D (single G) (ContinuousMap.id X) f) :
    Represents D (G.pullback f) := by
  refine ⟨⟨l.e, ?_, ?_⟩⟩
  · intro T _ b v hv
    exact (pulled G f b b.continuous _).mpr (l.cont b v hv)
  · intro T _ b v hv
    exact l.back b v ((pulled G f b b.continuous v).mp hv)

variable [T2Space X] [CompactSpace X]

omit [T2Space X] in
lemma compactPair (h : IsClosed A) : CompactSpace (pairSpace A h) := by
  classical
  unfold pairSpace
  by_cases ha : A.Nonempty
  · rw [dite_eq_left ha]
    exact inferInstanceAs (CompactSpace (Quot (collapseRel (· ∈ A))))
  · rw [dite_eq_right ha]
    exact inferInstanceAs (CompactSpace (X ⊕ (PUnit : Type u)))

lemma hausdorffQuot (h : IsClosed A) : T2Space (Quot (collapseRel (· ∈ A))) := by
  let q := Quot.mk (collapseRel (· ∈ A))
  have sep (x y : X) (hx : x ∉ A) (hne : x ≠ y) :
      ∃ f : C(Quot (collapseRel (· ∈ A)), ℝ), f (q x) ≠ f (q y) := by
    obtain ⟨g,hg,hxg,_⟩ := exists_continuous_zero_one_of_isClosed
      (h.union (isClosed_singleton (x := y))) (isClosed_singleton (x := x))
      (by simp [hx,hne])
    have eq : ∀ a b, collapseRel (· ∈ A) a b → g a = g b :=
      fun a b hab => (hg (Set.mem_union_left _ hab.1)).trans (hg (Set.mem_union_left _ hab.2)).symm
    refine ⟨⟨Quot.lift g eq, continuous_quot_lift _ g.continuous⟩, ?_⟩
    change g x ≠ g y
    rw [hxg (Set.mem_singleton x), hg (Set.mem_union_right A (Set.mem_singleton y))]
    exact one_ne_zero
  constructor
  rintro ⟨x⟩ ⟨y⟩ hxy
  have ne : x ≠ y := fun he => hxy (congrArg q he)
  have ex : ∃ f : C(Quot (collapseRel (· ∈ A)), ℝ), f (q x) ≠ f (q y) := by
    by_cases hx : x ∈ A
    · obtain ⟨f,hf⟩ := sep y x (fun hy => hxy (Quot.sound ⟨hx,hy⟩)) ne.symm
      exact ⟨f,hf.symm⟩
    exact sep x y hx ne
  obtain ⟨f,hf⟩ := ex
  obtain ⟨U,V,hu,hv,hm,hn,hd⟩ := t2_separation hf
  exact ⟨f ⁻¹' U, f ⁻¹' V, hu.preimage f.continuous, hv.preimage f.continuous,
    hm,hn,hd.preimage f⟩

lemma hausdorffPair (h : IsClosed A) : T2Space (pairSpace A h) := by
  classical
  unfold pairSpace
  by_cases ha : A.Nonempty
  · rw [dite_eq_left ha]
    exact hausdorffQuot h
  · rw [dite_eq_right ha]
    exact inferInstanceAs (T2Space (X ⊕ (PUnit : Type u)))

def pullTrivial {Y : Type u} [TopologicalSpace Y] (f : C(X,Y)) (r : ℕ) :
    ((PlaneBundle.trivial ℂ Y r).pullback f).Iso (.trivial ℂ X r) :=
  isoOf (fun _ => LinearEquiv.refl _ _) (by
    intro T _ x hx a
    exact (pulled (.trivial ℂ Y r) f x hx a).trans ((trivialGood r _ (f.continuous.comp hx) a).trans
      (trivialGood r x hx a).symm))

lemma forget {h : IsClosed A} {a : Triple A} {G : PlaneBundle ℂ (pairSpace A h)}
    {r : ℕ} (d : Descends h a G r)
    (p : BundleKSpec.Group ℂ (pairSpace A h) →+ K0 X)
    (hp : ∀ G, p (ofBundle G) = ofBundle (G.pullback (collapse A h)))
    {E F : PlaneBundle ℂ X} (i : Represents a.E E) (j : Represents a.F F) :
    p (ofBundle G - ofBundle (.trivial ℂ (pairSpace A h) r)) = ofBundle E - ofBundle F := by
  obtain ⟨D,l,k,_⟩ := d
  obtain ⟨m⟩ := atomRep D
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  obtain ⟨u⟩ := uniqueRep (pullRep l) ⟨joinRep i m⟩
  obtain ⟨v⟩ := uniqueRep ⟨k⟩ ⟨joinRep j m⟩
  obtain ⟨hs,hi,_⟩ := @completion.{u,u} X _ _ _
  rw [map_sub,hp,hp,hi u,hi (pullTrivial _ _),
    hi v,hs,hs,add_sub_add_right_eq_sub]

omit [T2Space X] [CompactSpace X] in
lemma cast_point {B C : BasedSpace.{u}} (e : B = C) (g : C(X,C)) (x : X)
    (h : g x = C.point) : (Eq.mpr (congrArg (fun Y : BasedSpace.{u} => C(X,Y)) e) g) x = B.point := by
  subst C; exact h

lemma collapse_on (h : IsClosed A) (x : A) :
    collapse A h x.val = (pairSpace A h).point := by
  classical
  have ha : A.Nonempty := ⟨x,x.property⟩
  unfold collapse pairSpace
  simp only [ha, dite_eq_left]
  apply cast_point (B := pairSpace A h) (C := based (Quot (collapseRel (· ∈ A))) (Quot.mk _ ha.choose)) (by unfold pairSpace; rw [dite_eq_left ha]) ⟨Quot.mk (collapseRel (· ∈ A)), continuous_quot_mk⟩
  exact Quot.sound (r := collapseRel (· ∈ A)) (a := x.val) (b := ha.choose) ⟨x.property,ha.choose_spec⟩

omit [T2Space X] [CompactSpace X] in
lemma rankBundle (E : PlaneBundle ℂ X) (x : X) :
    rankAt ℂ x (ofBundle E) = (E.rank x : ℤ) := by
  change (E.rank x : ℤ) - (0 : ℕ) = _
  simp

lemma reducedNormal (h : IsClosed A) (z : RelativeKSpec.relative A h) :
    ∃ G : PlaneBundle ℂ (pairSpace A h), z.val = ofBundle G -
      ofBundle (.trivial ℂ (pairSpace A h) (G.rank (pairSpace A h).point)) := by
  let := compactPair h
  let := hausdorffPair h
  obtain ⟨G,r,e⟩ := normal z.val
  have hz : rankAt ℂ (pairSpace A h).point z.val •
      ofBundle (.trivial ℂ Unit 1) = 0 := z.property
  have ht := congrArg (rankAt ℂ ()) hz
  rw [map_zsmul,map_zero,rankBundle] at ht
  change rankAt ℂ (pairSpace A h).point z.val • (1 : ℤ) = 0 at ht
  rw [zsmul_eq_mul,mul_one,e,map_sub,rankBundle,rankBundle] at ht
  change (G.rank (pairSpace A h).point : ℤ) - (r : ℤ) = 0 at ht
  have he : G.rank (pairSpace A h).point = r := by omega
  exact ⟨G,by rw [he]; exact e⟩

section Frames
variable {Y : Type u} [TopologicalSpace Y]

def frame (G : PlaneBundle ℂ Y) (y : Y) : (Fin (G.rank y) → ℂ) ≃L[ℂ] G.Fiber y :=
  let c := VectorBundle.continuousLinearEquivAt ℂ (G.part (G.rank y)).F
    (G.part (G.rank y)).E ⟨y,rfl⟩
  (ContinuousLinearEquiv.ofFinrankEq ((Module.finrank_fin_fun ℂ).trans
    (G.dimension (G.rank y)).symm)).trans c.symm

lemma fixedGood (G : PlaneBundle ℂ Y) (y : Y) {T : Type u} [TopologicalSpace T]
    (v : T → G.Fiber y) :
    Continuous (fun t => G.point y (v t)) ↔ Continuous v :=
  ((Topology.IsEmbedding.sigmaMk («σ» := fun n => (G.part n).Total)
    (i := G.rank y)).isInducing.comp
      (totalSpaceMk_isInducing (G.part (G.rank y)).F (G.part (G.rank y)).E
        ⟨y,rfl⟩)).continuous_iff.symm

def move (G : PlaneBundle ℂ Y) {x y : Y} (e : x = y) : G.Fiber x ≃ₗ[ℂ] G.Fiber y := by
  subst y; exact LinearEquiv.refl _ _

lemma move_point (G : PlaneBundle ℂ Y) {x y : Y} (e : x = y) (v : G.Fiber x) :
    G.point y (move G e v) = G.point x v := by subst y; rfl

end Frames

def seamOf (h : IsClosed A) (G : PlaneBundle ℂ (pairSpace A h)) :
    Identification (single (G.pullback (collapse A h)))
      (single (.trivial ℂ X (G.rank (pairSpace A h).point))) (inc A) (inc A) where
  e x := (move G (collapse_on h x)).trans (frame G _).symm.toLinearEquiv
  cont := by
    intro T _ b v hv
    let x := (inc A).comp b
    let w := fun t => move G (collapse_on h (b t)) (v t)
    have c := (pulled G (collapse A h) x x.continuous v).mp hv
    have cw : Continuous w := (fixedGood G _ w).mp
      (c.congr fun t => (move_point G (collapse_on h (b t)) (v t)).symm)
    exact (trivialGood _ x x.continuous _).mpr ((frame G _).symm.continuous.comp cw)
  back := by
    intro T _ b v hv
    let x := (inc A).comp b
    have cv := (trivialGood (G.rank (pairSpace A h).point) x x.continuous v).mp hv
    have c := (fixedGood G _ _).mpr ((frame G (pairSpace A h).point).continuous.comp cv)
    apply (pulled G (collapse A h) x x.continuous _).mpr
    refine c.congr fun t => ?_
    let e := move G (collapse_on h (b t))
    let w := frame G (pairSpace A h).point (v t)
    exact (congrArg (G.point (pairSpace A h).point) (e.apply_symm_apply w).symm).trans
      (move_point G (collapse_on h (b t)) (e.symm w))

def fromQuotient (h : IsClosed A) (G : PlaneBundle ℂ (pairSpace A h)) : Triple A :=
  ofBundles _ _ (seamOf h G)

def dropZero {Y : Type u} [TopologicalSpace Y] (E : PlaneBundle ℂ Y) (f : C(X,Y)) :
    Identification (whitney (single (E.pullback f)) (single (.trivial ℂ X 0)))
      (single E) (ContinuousMap.id X) f where
  e x := {
    toFun := Prod.fst
    invFun := fun v => (v,0)
    left_inv := fun _ => Prod.ext rfl (funext fun i => Fin.elim0 i)
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  cont := by
    intro T _ b v hv
    exact (pulled E f b b.continuous (fun t => (v t).1)).mp hv.1
  back := by
    intro T _ b v hv
    exact ⟨(pulled E f b b.continuous v).mpr hv,zeroContinuous (.trivial ℂ X 0) b⟩

def dropZeroTrivial (X : Type u) [TopologicalSpace X] (r : ℕ) :
    Identification (whitney (single (.trivial ℂ X r)) (single (.trivial ℂ X 0)))
      (single (.trivial ℂ X r)) (ContinuousMap.id X) (ContinuousMap.id X) where
  e x := {
    toFun := Prod.fst
    invFun := fun v => (v,0)
    left_inv := fun _ => Prod.ext rfl (funext fun i => Fin.elim0 i)
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  cont := by intro T _ b v hv; exact hv.1
  back := by intro T _ b v hv; exact ⟨hv,zeroContinuous (.trivial ℂ X 0) b⟩

lemma descendsFrom (h : IsClosed A) (G : PlaneBundle ℂ (pairSpace A h)) :
    Descends h (fromQuotient h G) G (G.rank (pairSpace A h).point) := by
  refine ⟨.trivial ℂ X 0, dropZero G (collapse A h), dropZeroTrivial X _,
    (frame G _).toLinearEquiv, ?_⟩
  intro x v
  let w := move G (collapse_on h x) v.1
  exact (move_point G (collapse_on h x) v.1).symm.trans
    (congrArg (G.point (pairSpace A h).point) ((frame G _).apply_symm_apply w).symm)

def Graph (h : IsClosed A) (a : Triple A) (z : RelativeKSpec.relative A h) : Prop :=
  ∃ G r, Descends h a G r ∧ z.val = ofBundle G - ofBundle (.trivial ℂ (pairSpace A h) r)

lemma onto (h : IsClosed A) (z : RelativeKSpec.relative A h) :
    ∃ a, Graph h a z := by
  obtain ⟨G,e⟩ := reducedNormal h z
  exact ⟨_,G,_,descendsFrom h G,e⟩

section Combining
variable {Y : Type u} [TopologicalSpace Y]
local notation "ι" => ContinuousMap.id X
local notation "triv" => PlaneBundle.trivial ℂ

def combine {D H : Family X} {P Q : PlaneBundle ℂ X}
    {E F : PlaneBundle ℂ Y} {f : C(X,Y)}
    (l : Identification (whitney D (single P)) (single E) ι f)
    (k : Identification (whitney H (single Q)) (single F) ι f) :
    Identification (whitney (whitney D H) (single (P.sum Q))) (single (E.sum F)) ι f where
  e x := ((LinearEquiv.refl ℂ _).prodCongr (BundleGroup.join P Q x).symm).trans
    ((LinearEquiv.prodProdProdComm ℂ _ _ _ _).trans
      (((l.e x).prodCongr (k.e x)).trans (BundleGroup.join E F (f x))))
  cont := by
    intro T _ b v hv
    have c := (parts P Q b b.continuous (fun t => (v t).2)).mp hv.2
    let w := fun t => (BundleGroup.join P Q (b t)).symm (v t).2
    exact (joinCont E F (f.comp b) (f.comp b).continuous _ _).mpr
      ⟨l.cont b (fun t => ((v t).1.1,(w t).1)) ⟨hv.1.1,c.1⟩,
       k.cont b (fun t => ((v t).1.2,(w t).2)) ⟨hv.1.2,c.2⟩⟩
  back := by
    intro T _ b v hv
    have c := (parts E F (f.comp b) (f.comp b).continuous v).mp hv
    let w := fun t => (BundleGroup.join E F (f (b t))).symm (v t)
    have a := l.back b (fun t => (w t).1) c.1
    have d := k.back b (fun t => (w t).2) c.2
    exact ⟨⟨a.1,d.1⟩,(joinCont P Q b b.continuous _ _).mpr ⟨a.2,d.2⟩⟩

def concat (r s : ℕ) :
    ((Fin r → ℂ) × (Fin s → ℂ)) ≃L[ℂ] (Fin (r+s) → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

def trivialSum (Y : Type u) [TopologicalSpace Y] (r s : ℕ) :
    ((triv Y r).sum (triv Y s)).Iso (triv Y (r+s)) :=
  isoOf (fun x => (BundleGroup.join _ _ x).symm.trans (concat r s).toLinearEquiv) (by
    intro T _ x hx v
    let w : T → (Fin r → ℂ) × (Fin s → ℂ) := fun t => (BundleGroup.join (triv Y r) (triv Y s) (x t)).symm (v t)
    refine (parts _ _ x hx v).trans ?_
    erw [trivialGood r x hx, trivialGood s x hx, trivialGood (r+s) x hx]
    exact ⟨fun h => (concat r s).continuous.comp (show Continuous w from h.1.prodMk h.2),
      fun h => by
        have c : Continuous w := ((concat r s).symm.continuous.comp h).congr
          (fun t => (concat r s).symm_apply_apply (w t))
        exact ⟨c.fst,c.snd⟩⟩)

def post {D : Family X} {E F : PlaneBundle ℂ X}
    (l : Identification D (single E) ι ι) (k : E.Iso F) :
    Identification D (single F) ι ι where
  e x := (l.e x).trans (Transport.fiberIso k x)
  cont := by
    intro T _ b v hv
    exact (isoGood k b _).mp (l.cont b v hv)
  back := by
    intro T _ b v hv
    exact l.back b _ ((isoGood (isoSymm k) b v).mp hv)

lemma join_point (G H : PlaneBundle ℂ Y) {x y : Y}
    {v : G.Fiber x} {w : H.Fiber x} {a : G.Fiber y} {b : H.Fiber y}
    (e : G.point x v = G.point y a) (d : H.point x w = H.point y b) :
    (G.sum H).point x (BundleGroup.join G H x (v,w)) =
      (G.sum H).point y (BundleGroup.join G H y (a,b)) := by
  have xy : x = y := congrArg G.proj e
  subst y
  have inj (D : PlaneBundle ℂ Y) : Function.Injective (D.point x) := by
    intro u t he
    exact Bundle.TotalSpace.mk_injective (F := (D.part (D.rank x)).F) (E := (D.part (D.rank x)).E) ⟨x,rfl⟩ (Sigma.mk.inj he).2.eq
  rw [inj G e, inj H d]

omit [T2Space X] [CompactSpace X] in
lemma descends_add {h : IsClosed A} {a b : Triple A}
    {G H : PlaneBundle ℂ (pairSpace A h)} {r s : ℕ}
    (i : Descends h a G r) (j : Descends h b H s) :
    Descends h (directSum a b) (G.sum H) (r+s) := by
  obtain ⟨P,l,k,f,hf⟩ := i
  obtain ⟨Q,m,n,g,hg⟩ := j
  let y := (pairSpace A h).point
  let t := (f.prodCongr g).trans (BundleGroup.join G H y)
  refine ⟨P.sum Q, combine l m, post (combine k n) (trivialSum X r s),
    (concat r s).symm.toLinearEquiv.trans t, ?_⟩
  intro x v
  let w := (BundleGroup.join P Q x.val).symm v.2
  let u := (v.1.1,w.1)
  let z := (v.1.2,w.2)
  let p : Fin r → ℂ := k.e x.val (a.seam.e x u.1,u.2)
  let q : Fin s → ℂ := n.e x.val (b.seam.e x z.1,z.2)
  refine (join_point G H (hf x u) (hg x z)).trans ?_
  let J := BundleGroup.join (triv X r) (triv X s) x.val
  change (G.sum H).point y (t (p,q)) =
    (G.sum H).point y (t ((concat r s).symm (concat r s (J.symm (J (p,q))))))
  erw [J.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma graph_add {h : IsClosed A} {a b : Triple A} {z w : RelativeKSpec.relative A h}
    (i : Graph h a z) (j : Graph h b w) : Graph h (directSum a b) (z+w) := by
  obtain ⟨G,r,d,e⟩ := i
  obtain ⟨H,s,c,f⟩ := j
  refine ⟨_,_,descends_add d c,?_⟩
  let := compactPair h
  let := hausdorffPair h
  obtain ⟨hs,hi,_⟩ := @completion.{u,u} (pairSpace A h) _ _ _
  change z.val + w.val = _
  rw [e,f,← hi (trivialSum (pairSpace A h) r s),hs,hs]
  abel
end Combining

theorem assemble
    (total : ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
      {A : Set X} (h : IsClosed A) (a : Triple A), ∃ z, Graph h a z)
    (classification : ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
      {A : Set X} {h : IsClosed A} {a b : Triple A} {z w : RelativeKSpec.relative A h},
      Graph h a z → Graph h b w → (RelativeKSpec.Rel a b ↔ z = w)) :
    gluingType.{u} := by
  intro X _ _ _ A h
  choose f hf using total h
  let g : RelativeKSpec.Classes A → RelativeKSpec.relative A h :=
    Quotient.lift f (fun a b hab => (classification (hf a) (hf b)).mp hab)
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ e
      exact Quotient.sound ((classification (hf a) (hf b)).mpr e)
    · intro z
      obtain ⟨a,d⟩ := onto h z
      exact ⟨RelativeKSpec.mk a,(classification (hf a) d).mp (.refl _)⟩
  let := compactPair h
  let := hausdorffPair h
  obtain ⟨p,hp,_⟩ := pull (collapse A h)
  refine ⟨Equiv.ofBijective g bij,p,hp,?_,?_,?_⟩
  · rintro ⟨a⟩ ⟨b⟩
    exact (classification (hf (directSum a b)) (graph_add (hf a) (hf b))).mp (.refl _)
  · intro a
    obtain ⟨E,i⟩ := represent a.even
    obtain ⟨F,j⟩ := represent a.odd
    obtain ⟨G,r,d,e⟩ := hf a
    refine ⟨E,F,i,j,?_⟩
    change p (f a).val = _
    rw [e]
    exact forget d p hp i j
  · intro a z
    change f a = z ↔ Graph h a z
    exact ⟨fun e => e ▸ hf a,fun d => (classification (hf a) d).mp (.refl _)⟩

/-- The remaining geometric extension problem for one ordinary bundle
with a specified trivialization along the closed set. -/
def Extension (h : IsClosed A) : Prop :=
  ∀ (E : PlaneBundle ℂ X) (r : ℕ)
    (α : Identification (single E) (single (.trivial ℂ X r)) (inc A) (inc A)),
  ∃ (G : PlaneBundle ℂ (pairSpace A h))
    (l : Identification (single E) (single G) (ContinuousMap.id X) (collapse A h))
    (s : (Fin r → ℂ) ≃ₗ[ℂ] G.Fiber (pairSpace A h).point),
    ∀ (x : A) v, G.point (collapse A h x.val) (l.e x.val v) =
      G.point (pairSpace A h).point (s (α.e x v))

def transferSeam (b : Triple A) {E F : PlaneBundle ℂ X}
    (i : Identification b.E (single E) (ContinuousMap.id X) (ContinuousMap.id X))
    (j : Identification b.F (single F) (ContinuousMap.id X) (ContinuousMap.id X)) :
    Identification (single E) (single F) (inc A) (inc A) where
  e x := (i.e x.val).symm.trans ((b.seam.e x).trans (j.e x.val))
  cont := by
    intro T _ x v hv
    let p := (inc A).comp x
    exact j.cont p _ (b.seam.cont x _ (i.back p v hv))
  back := by
    intro T _ x v hv
    let p := (inc A).comp x
    exact i.cont p _ (b.seam.back x _ (j.back p v hv))

def pre {Y : Type u} [TopologicalSpace Y] {D : Family X}
    {E : PlaneBundle ℂ X} {G : PlaneBundle ℂ Y} {f : C(X,Y)}
    (i : Identification D (single E) (ContinuousMap.id X) (ContinuousMap.id X))
    (l : Identification (single E) (single G) (ContinuousMap.id X) f) :
    Identification D (single G) (ContinuousMap.id X) f where
  e x := (i.e x).trans (l.e x)
  cont := by intro T _ x v hv; exact l.cont x _ (i.cont x v hv)
  back := by intro T _ x v hv; exact i.back x _ (l.back x v hv)

lemma descend_of_extension {h : IsClosed A} (ext : Extension h) (a : Triple A) :
    ∃ G r, Descends h a G r := by
  obtain ⟨E,⟨l⟩⟩ := represent a.even
  obtain ⟨F,⟨k⟩⟩ := represent a.odd
  obtain ⟨D,r,⟨c⟩⟩ := complement F
  obtain ⟨m⟩ := atomRep D
  let b := directSum a (neutral A (single D) (.atom D))
  let i := joinRep l m
  let j := post (joinRep k m) c
  obtain ⟨G,g,s,e⟩ := ext (E.sum D) r (transferSeam b i j)
  refine ⟨G,r,D,pre i g,j,s,?_⟩
  intro x v
  refine (e x (i.e x.val v)).trans ?_
  change G.point _ (s (j.e x.val (b.seam.e x ((i.e x.val).symm (i.e x.val v))))) =
    G.point _ (s (j.e x.val (b.seam.e x v)))
  erw [LinearEquiv.symm_apply_apply]

lemma frame_rank {Y : Type u} [TopologicalSpace Y] (G : PlaneBundle ℂ Y)
    (y : Y) {r : ℕ} (s : (Fin r → ℂ) ≃ₗ[ℂ] G.Fiber y) : G.rank y = r := by
  have e := (s.trans (frame G y).symm.toLinearEquiv).finrank_eq
  simpa only [Module.finrank_fin_fun] using e.symm

lemma reducedWitness {h : IsClosed A} {a : Triple A} {G : PlaneBundle ℂ (pairSpace A h)}
    {r : ℕ} (d : Descends h a G r) :
    ∃ z, Graph h a z ∧ z.val = ofBundle G - ofBundle (.trivial ℂ (pairSpace A h) r) := by
  have hd := d
  obtain ⟨D,i,j,s,_⟩ := hd
  let := compactPair h
  let := hausdorffPair h
  let z := ofBundle G - ofBundle (.trivial ℂ (pairSpace A h) r)
  have hz : rankAt ℂ (pairSpace A h).point z = 0 := by
    unfold z
    rw [map_sub,rankBundle,rankBundle,frame_rank G _ s]
    exact sub_self _
  have hm : z ∈ (evaluation ℂ (pairSpace A h).point).ker := by
    change rankAt ℂ (pairSpace A h).point z • ofBundle (.trivial ℂ Unit 1) = 0
    rw [hz,zero_smul]
  exact ⟨⟨z,hm⟩,⟨G,r,d,rfl⟩,rfl⟩

lemma total_of_extension {h : IsClosed A} (ext : Extension h) (a : Triple A) :
    ∃ z, Graph h a z := by
  obtain ⟨G,r,d⟩ := descend_of_extension ext a
  obtain ⟨z,g,_⟩ := reducedWitness d
  exact ⟨z,g⟩

namespace Descent
open JointTopology
variable {E : PlaneBundle ℂ X} {r N : ℕ}
local notation "τ" => PlaneBundle.trivial ℂ X

lemma extendMatrices (h : IsClosed A) (R : Realization E N)
    (α : Identification (single E) (single (τ r)) (inc A) (inc A)) :
    ∃ (a : C(X, Vec N →L[ℂ] Vec r)) (b : C(X, Vec r →L[ℂ] Vec N)),
      (∀ (x : A) v, a x.val v = α.e x (R.p x.val v)) ∧
      (∀ (x : A) v, b x.val v = R.i x.val ((α.e x).symm v)) := by
  let wrap : (Vec N →ₗ[ℂ] Vec r) → Vec N →L[ℂ] Vec r := fun l => l.toContinuousLinearMap
  let a : A → Vec N →L[ℂ] Vec r := fun x =>
    wrap ((α.e x).toLinearMap.comp (R.p x.val))
  let b : A → Vec r →L[ℂ] Vec N := fun x =>
    (((R.i x.val).comp (α.e x).symm.toLinearMap) : Vec r →ₗ[ℂ] Vec N).toContinuousLinearMap
  have ca : Continuous a := by
    rw [continuous_clm_apply]
    intro v
    exact (trivialGood r (inc A) continuous_subtype_val _).mp
      (α.cont (ContinuousMap.id A) (fun x => R.p x.val v)
        (R.cp (inc A) continuous_subtype_val (fun _ => v) continuous_const))
  have cb : Continuous b := by
    rw [continuous_clm_apply]
    intro v
    exact R.ci (inc A) continuous_subtype_val _ (α.back (ContinuousMap.id A) (fun _ => v)
      ((trivialGood r (inc A) continuous_subtype_val _).mpr continuous_const))
  let : TietzeExtension.{u,0} (Vec N →L[ℂ] Vec r) := TietzeExtension.of_tvs ℂ
  let : TietzeExtension.{u,0} (Vec r →L[ℂ] Vec N) := TietzeExtension.of_tvs ℂ
  obtain ⟨f,hf⟩ := ContinuousMap.exists_restrict_eq h ⟨a,ca⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq h ⟨b,cb⟩
  exact ⟨f,g,fun x v => congrArg (fun l : Vec N →L[ℂ] Vec r => l v)
    (DFunLike.congr_fun hf x),fun x v => congrArg (fun l : Vec r →L[ℂ] Vec N => l v)
    (DFunLike.congr_fun hg x)⟩

structure Ambient (E : PlaneBundle ℂ X) (n : ℕ) where
  i : ∀ x, E.Fiber x →ₗ[ℂ] Vec n
  p : ∀ x, Vec n →ₗ[ℂ] E.Fiber x
  left : ∀ x v, p x (i x v) = v
  ci : ∀ {T : Type u} [TopologicalSpace T] (x : T → X), Continuous x →
    ∀ v, Good E x v → Continuous (fun z => i (x z) (v z))
  cp : ∀ {T : Type u} [TopologicalSpace T] (x : T → X), Continuous x →
    ∀ v : T → Vec n, Continuous v → Good E x (fun z => p (x z) (v z))

/-- Two extended matrices need only be inverse on the seam. For an input
vector with ambient coordinate w the new coordinates are (a w, w - b (a w)).
On decoding (u,v), first form t = v + b u. Adding b (u - a t) to t
leaves encoded vectors unchanged and makes the retraction on the seam
depend only on u. Thus the resulting projection is constant there. -/
def modify (R : Realization E N) (a : C(X, Vec N →L[ℂ] Vec r))
    (b : C(X, Vec r →L[ℂ] Vec N)) : Ambient E (r+N) where
  i x :=
    let u := (a x).toLinearMap.comp (R.i x)
    (concat r N).toLinearEquiv.toLinearMap.comp
      (u.prod (R.i x - (b x).toLinearMap.comp u))
  p x :=
    let u := (LinearMap.fst ℂ (Vec r) (Vec N)).comp
      (concat r N).symm.toLinearEquiv.toLinearMap
    let v := (LinearMap.snd ℂ (Vec r) (Vec N)).comp
      (concat r N).symm.toLinearEquiv.toLinearMap
    let t := v + (b x).toLinearMap.comp u
    (R.p x).comp (t + (b x).toLinearMap.comp (u - (a x).toLinearMap.comp t))
  left := by
    intro x v
    simp [LinearMap.comp_apply,R.left]
  ci := by
    intro T _ x hx v hv
    have c := R.ci x hx v hv
    have d := (a.continuous.comp hx).clm_apply c
    exact (concat r N).continuous.comp (d.prodMk (c.sub ((b.continuous.comp hx).clm_apply d)))
  cp := by
    intro T _ x hx v hv
    have c := (concat r N).symm.continuous.comp hv
    have t := c.snd.add ((b.continuous.comp hx).clm_apply c.fst)
    exact R.cp x hx _ (t.add ((b.continuous.comp hx).clm_apply
      (c.fst.sub ((a.continuous.comp hx).clm_apply t))))

def baseIn (r N : ℕ) : Vec r →ₗ[ℂ] Vec (r+N) :=
  (concat r N).toLinearEquiv.toLinearMap.comp (LinearMap.inl ℂ _ _)
def baseOut (r N : ℕ) : Vec (r+N) →ₗ[ℂ] Vec r :=
  (LinearMap.fst ℂ _ _).comp (concat r N).symm.toLinearEquiv.toLinearMap

lemma modified (h : IsClosed A) (R : Realization E N)
    (α : Identification (single E) (single (τ r)) (inc A) (inc A)) :
    ∃ S : Ambient E (r+N),
      (∀ (x : A) v, S.i x.val v = baseIn r N (α.e x v)) ∧
      (∀ (x : A) w, S.p x.val w = (α.e x).symm (baseOut r N w)) := by
  obtain ⟨a,b,ha,hb⟩ := extendMatrices h R α
  refine ⟨modify R a b,?_,?_⟩
  · intro x v
    change concat r N (a x.val (R.i x.val v),
      R.i x.val v - b x.val (a x.val (R.i x.val v))) = concat r N (α.e x v,0)
    erw [ha,R.left,hb,LinearEquiv.symm_apply_apply,sub_self]
  · intro x w
    let u := baseOut r N w
    let t := ((concat r N).symm w).2 + b x.val u
    change R.p x.val (t + b x.val (u - a x.val t)) = (α.e x).symm u
    erw [hb,map_add,R.left,ha]
    erw [map_sub,LinearEquiv.symm_apply_apply,add_sub_cancel]

omit [T2Space X] [CompactSpace X] in
lemma liftCast {Y : Type*} [TopologicalSpace Y] {B D : BasedSpace.{u}}
    (e : B = D) (q : C(X,D)) (f : C(X,Y)) (y : Y)
    (g : C(D,Y)) (hg : ∀ x, g (q x) = f x) (hy : g D.point = y) :
    ∃ l : C(B,Y), (∀ x, l ((Eq.mpr (congrArg (fun W : BasedSpace.{u} => C(X,W)) e) q) x) = f x)
      ∧ l B.point = y := by
  subst D; exact ⟨g,hg,hy⟩

lemma liftPair {Y : Type*} [TopologicalSpace Y] (h : IsClosed A)
    (f : C(X,Y)) (y : Y) (c : ∀ x : A, f x.val = y) :
    ∃ l : C(pairSpace A h,Y), (∀ x, l (collapse A h x) = f x) ∧
      l (pairSpace A h).point = y := by
  classical
  unfold collapse
  by_cases ha : A.Nonempty
  · simp only [ha,dite_eq_left]
    let D := based (Quot (collapseRel (· ∈ A))) (Quot.mk _ ha.choose)
    have hc : ∀ a b, collapseRel (· ∈ A) a b → f a = f b :=
      fun a b hab => (c ⟨a,hab.1⟩).trans (c ⟨b,hab.2⟩).symm
    exact liftCast (B := pairSpace A h) (D := D) (by unfold pairSpace; rw [dite_eq_left ha])
      ⟨Quot.mk _,continuous_quot_mk⟩ f y ⟨Quot.lift f hc,continuous_quot_lift hc f.continuous⟩
      (fun _ => rfl) (c ⟨_,ha.choose_spec⟩)
  · simp only [ha]
    exact liftCast (B := pairSpace A h) (D := Spaces.plus (TopCat.of X))
      (by unfold pairSpace; rw [dite_eq_right ha]) ⟨Sum.inl,continuous_inl⟩ f y
      ⟨Sum.elim f (fun _ => y),continuous_sum_dom.mpr ⟨f.continuous,continuous_const⟩⟩
      (fun _ => rfl) rfl

abbrev Proj (n : ℕ) := {M : Complement.Mat ℂ n //
  ∀ v, M.mulVecLin (M.mulVecLin v) = M.mulVecLin v}

def projOf {n : ℕ} (p : Vec n →ₗ[ℂ] Vec n) (hp : ∀ v, p (p v) = p v) : Proj n :=
  ⟨LinearMap.toMatrix' p,by
    intro v
    change (LinearMap.toMatrix' p).mulVec ((LinearMap.toMatrix' p).mulVec v) =
      (LinearMap.toMatrix' p).mulVec v
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,hp]⟩

lemma projOf_eval {n : ℕ} (p : Vec n →ₗ[ℂ] Vec n) (hp : ∀ v, p (p v) = p v) (v) :
    (projOf p hp).val.mulVecLin v = p v := LinearMap.toMatrix'_mulVec p v

lemma base_left (r N : ℕ) (v : Vec r) : baseOut r N (baseIn r N v) = v :=
  congrArg Prod.fst ((concat r N).symm_apply_apply (v,0))

lemma project (h : IsClosed A) (S : Ambient E (r+N))
    (α : Identification (single E) (single (τ r)) (inc A) (inc A))
    (hi : ∀ (x : A) v, S.i x.val v = baseIn r N (α.e x v))
    (hp : ∀ (x : A) w, S.p x.val w = (α.e x).symm (baseOut r N w)) :
    ∃ l : C(pairSpace A h, Proj (r+N)),
      (∀ x v, (l (collapse A h x)).val.mulVecLin v = S.i x (S.p x v)) ∧
      (∀ v, (l (pairSpace A h).point).val.mulVecLin v = baseIn r N (baseOut r N v)) := by
  let p := fun x => (S.i x).comp (S.p x)
  let q := (baseIn r N).comp (baseOut r N)
  have hid (x : X) (v) : p x (p x v) = p x v := by simp [p,S.left]
  have hq (v) : q (q v) = q v := by simp [q,base_left]
  let f := fun x => projOf (p x) (hid x)
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp (S.ci id continuous_id _
      (S.cp id continuous_id (fun _ => Pi.single j 1) continuous_const))
  have hf (x : A) : f x.val = projOf q hq := by
    apply Subtype.ext
    change LinearMap.toMatrix' (p x.val) = LinearMap.toMatrix' q
    apply congrArg
    apply LinearMap.ext
    intro w
    change S.i x.val (S.p x.val w) = baseIn r N (baseOut r N w)
    erw [hi,hp,LinearEquiv.apply_symm_apply]
  obtain ⟨l,hl,hy⟩ := liftPair h ⟨f,cf⟩ (projOf q hq) hf
  refine ⟨l,fun x v => ?_,fun v => ?_⟩
  · rw [hl]; exact projOf_eval (p x) (hid x) v
  · rw [hy]; exact projOf_eval q hq v

lemma image {Y : Type u} [TopologicalSpace Y] (l : C(Y,Proj N)) :
    ∃ (G : PlaneBundle ℂ Y) (S : Ambient G N), ∀ y v,
      S.i y (S.p y v) = (l y).val.mulVecLin v := by
  let M : C(Y,Complement.Mat ℂ N) := ⟨fun y => (l y).val,continuous_subtype_val.comp l.continuous⟩
  have hs := (Complement.splits M (fun y => (l y).property)).1
  obtain ⟨G,j,k,hk,hj,hr,c⟩ := kernel _ hs
  let p := fun y => (k y).comp (M y).mulVecLin
  have e (y : Y) (v : Vec N) : j y (p y v) = (M y).mulVecLin v :=
    hr y _ ⟨v,rfl⟩
  refine ⟨G,⟨j,p,?_,?_,?_⟩,e⟩
  · intro y v
    obtain ⟨w,hw⟩ := hj y v
    have he : (M y).mulVecLin (j y v) = j y v := by
      rw [← hw]; exact (l y).property w
    exact (congrArg (k y) he).trans (hk y v)
  · intro T _ x hx v hv
    exact (c x hx v).mp hv
  · intro T _ x hx v hv
    apply (c x hx _).mpr
    exact ((M.continuous.comp hx).matrix_mulVec hv).congr fun z => (e _ _).symm

lemma extension (h : IsClosed A) : Extension h := by
  intro E r α
  obtain ⟨N,⟨R⟩⟩ := realization E
  obtain ⟨S,hi,hp⟩ := modified h R α
  obtain ⟨l,hl,hy⟩ := project h S α hi hp
  obtain ⟨G,D,hd⟩ := image l
  let q := collapse A h
  let y := (pairSpace A h).point
  have e (x : X) (w) : D.i (q x) (D.p (q x) w) = S.i x (S.p x w) :=
    (hd _ _).trans (hl _ _)
  have d (w) : D.i y (D.p y w) = baseIn r N (baseOut r N w) :=
    (hd _ _).trans (hy _)
  let g : Identification (single E) (single G) (ContinuousMap.id X) q := {
    e x := {
      toLinearMap := (D.p (q x)).comp (S.i x)
      invFun := fun v => S.p x (D.i (q x) v)
      left_inv := by
        intro v
        change S.p x (D.i (q x) (D.p (q x) (S.i x v))) = v
        erw [e,S.left,S.left]
      right_inv := by
        intro v
        change D.p (q x) (S.i x (S.p x (D.i (q x) v))) = v
        erw [← e,D.left,D.left] }
    cont := by
      intro T _ b v hv
      exact D.cp (q.comp b) (q.comp b).continuous _ (S.ci b b.continuous v hv)
    back := by
      intro T _ b v hv
      exact S.cp b b.continuous _ (D.ci (q.comp b) (q.comp b).continuous v hv) }
  let s : Vec r ≃ₗ[ℂ] G.Fiber y := {
    toLinearMap := (D.p y).comp (baseIn r N)
    invFun := fun v => baseOut r N (D.i y v)
    left_inv := by
      intro v
      change baseOut r N (D.i y (D.p y (baseIn r N v))) = v
      rw [d,base_left,base_left]
    right_inv := by
      intro v
      change D.p y (baseIn r N (baseOut r N (D.i y v))) = v
      rw [← d,D.left,D.left] }
  refine ⟨G,g,s,?_⟩
  intro x v
  change G.point (q x.val) (D.p (q x.val) (S.i x.val v)) =
    G.point y (D.p y (baseIn r N (α.e x v)))
  erw [hi]
  exact congrArg (fun z => G.point z (D.p z (baseIn r N (α.e x v)))) (collapse_on h x)

end Descent

theorem total (h : IsClosed A) (a : Triple A) : ∃ z, Graph h a z :=
  total_of_extension (Descent.extension h) a


namespace Classification
open RelativeKSpec
local notation "ι" => ContinuousMap.id X
local notation "R" => RelativeKSpec.Rel

def Extensible (a : Triple A) : Prop :=
  ∃ e : Identification a.E a.F ι ι, ∀ (x : A) v, e.e x.val v = a.seam.e x v

omit [T2Space X] [CompactSpace X] in
lemma neutralExt (D : Family X) (d : Presented D) : Extensible (neutral A D d) :=
  ⟨⟨fun _ => LinearEquiv.refl _ _,by intro T _ b v hv; exact hv,
    by intro T _ b v hv; exact hv⟩,fun _ _ => rfl⟩

omit [T2Space X] [CompactSpace X] in
lemma neutralRel {a : Triple A} (h : Extensible a) :
    R a (neutral A a.F a.odd) := by
  obtain ⟨e,c⟩ := h
  exact .iso ⟨e,⟨fun _ => LinearEquiv.refl _ _,by intro T _ b v hv; exact hv,
    by intro T _ b v hv; exact hv⟩,fun x v => (c x v).symm⟩

def swap (D H : Family X) : Identification (whitney D H) (whitney H D) ι ι where
  e _ := LinearEquiv.prodComm ℂ _ _
  cont := by intro T _ b v hv; exact ⟨hv.2,hv.1⟩
  back := by intro T _ b v hv; exact ⟨hv.2,hv.1⟩

def assoc (D H K : Family X) :
    Identification (whitney (whitney D H) K) (whitney D (whitney H K)) ι ι where
  e _ := LinearEquiv.prodAssoc ℂ _ _ _
  cont := by intro T _ b v hv; exact ⟨hv.1.1,hv.1.2,hv.2⟩
  back := by intro T _ b v hv; exact ⟨⟨hv.1,hv.2.1⟩,hv.2.2⟩

omit [T2Space X] [CompactSpace X] in
lemma comm (a b : Triple A) : R (directSum a b) (directSum b a) :=
  .iso ⟨swap _ _,swap _ _,fun _ _ => rfl⟩

omit [T2Space X] [CompactSpace X] in
lemma reassoc (a b c : Triple A) :
    R (directSum (directSum a b) c) (directSum a (directSum b c)) :=
  .iso ⟨assoc _ _ _,assoc _ _ _,fun _ _ => rfl⟩

def StableExt (a : Triple A) : Prop :=
  ∃ (D : Family X) (d : Presented D), Extensible (directSum a (neutral A D d))

lemma cancel_ext {a b : Triple A} (h : StableExt b) : R (directSum a b) a := by
  obtain ⟨D,d,e⟩ := h
  exact (RelativeKSpec.Rel.stabilize (directSum a b) D d).trans ((reassoc _ _ _).trans
    ((RelativeKSpec.Rel.add (.refl a) (neutralRel e)).trans (RelativeKSpec.Rel.stabilize a _ _).symm))

lemma compare {a b c : Triple A} (i : StableExt (directSum a c))
    (j : StableExt (directSum b c)) : R a b :=
  (cancel_ext j).symm.trans ((RelativeKSpec.Rel.add (.refl a) (comm b c)).trans
    ((reassoc a c b).symm.trans ((comm _ b).trans (cancel_ext i))))

def Vanishes (h : IsClosed A) : Prop :=
  ∀ {a : Triple A} {z}, Graph h a z → Extensible a → z = 0

def Detects (h : IsClosed A) : Prop :=
  ∀ {a : Triple A}, Graph h a 0 → StableExt a

lemma neutralGraph {h : IsClosed A} (v : Vanishes h) (D : Family X) (d : Presented D) :
    Graph h (neutral A D d) 0 := by
  obtain ⟨z,e⟩ := total h (neutral A D d)
  exact (v e (neutralExt D d)) ▸ e

/-- Add a triple realizing the negative of one value. The resulting
zero value forces an extendible seam after stabilization, so the other
value also vanishes after the same addition. -/
lemma unique {h : IsClosed A} (v : Vanishes h) (d : Detects h)
    {a : Triple A} {z w} (f : Graph h a z) (g : Graph h a w) : z = w := by
  obtain ⟨b,k⟩ := onto h (-z)
  have hz := graph_add f k
  rw [add_neg_cancel] at hz
  obtain ⟨D,p,e⟩ := d hz
  have he := v (graph_add (graph_add g k) (neutralGraph v D p)) e
  rw [add_zero,← sub_eq_add_neg,sub_eq_zero] at he
  exact he.symm

lemma injective {h : IsClosed A} (d : Detects h)
    {a b : Triple A} {z} (f : Graph h a z) (g : Graph h b z) : R a b := by
  obtain ⟨c,k⟩ := onto h (-z)
  have i := graph_add f k
  have j := graph_add g k
  rw [add_neg_cancel] at i j
  exact compare (d i) (d j)


omit [T2Space X] [CompactSpace X] in
lemma coverCast {B D : BasedSpace.{u}} (e : B = D) (q : C(X,D))
    (s : ∀ y : D, y = D.point ∨ ∃ x, q x = y) :
    ∀ y : B, y = B.point ∨ ∃ x,
      (Eq.mpr (congrArg (fun W : BasedSpace.{u} => C(X,W)) e) q) x = y := by
  subst D; exact s

lemma cover (h : IsClosed A) :
    ∀ y : pairSpace A h, y = (pairSpace A h).point ∨ ∃ x, collapse A h x = y := by
  classical
  unfold collapse
  by_cases ha : A.Nonempty
  · simp only [ha,dite_eq_left]
    exact coverCast (B := pairSpace A h)
      (D := based (Quot (collapseRel (· ∈ A))) (Quot.mk _ ha.choose))
      (by unfold pairSpace; rw [dite_eq_left ha]) ⟨Quot.mk _,continuous_quot_mk⟩
      (by rintro ⟨x⟩; exact .inr ⟨x,rfl⟩)
  · simp only [ha]
    exact coverCast (B := pairSpace A h) (D := Spaces.plus (TopCat.of X))
      (by unfold pairSpace; rw [dite_eq_right ha]) ⟨Sum.inl,continuous_inl⟩
      (by rintro (x|⟨⟩); exact .inr ⟨x,rfl⟩; exact .inl rfl)

lemma point_inj {Y : Type u} [TopologicalSpace Y] (G : PlaneBundle ℂ Y) (y : Y) :
    Function.Injective (G.point y) := by
  intro u t he
  exact Bundle.TotalSpace.mk_injective (F := (G.part (G.rank y)).F)
    (E := (G.part (G.rank y)).E) ⟨y,rfl⟩ (Sigma.mk.inj he).2.eq

lemma project_point {Y : Type u} [TopologicalSpace Y] {G : PlaneBundle ℂ Y}
    {N : ℕ} (J : Realization G N) {x y : Y} {v : G.Fiber x} {w : G.Fiber y}
    (h : G.point x v = G.point y w) : J.i x v = J.i y w := by
  have xy : x = y := congrArg G.proj h
  subst y
  rw [point_inj _ _ h]

lemma trivialize {h : IsClosed A} {G : PlaneBundle ℂ (pairSpace A h)} {r : ℕ}
    (e : ∀ x, Vec r ≃ₗ[ℂ] G.Fiber (collapse A h x))
    (s : Vec r ≃ₗ[ℂ] G.Fiber (pairSpace A h).point)
    (es : ∀ (x : A) v, G.point (collapse A h x.val) (e x.val v) =
      G.point (pairSpace A h).point (s v))
    (cf : ∀ v, Good G (collapse A h) (fun x => e x v))
    (cb : ∀ v, Good G (collapse A h) v → Continuous (fun x => (e x).symm (v x))) :
    Nonempty ((PlaneBundle.trivial ℂ (pairSpace A h) r).Iso G) := by
  let := compactPair h
  let := hausdorffPair h
  obtain ⟨N,⟨J⟩⟩ := realization G
  let q := collapse A h
  let y := (pairSpace A h).point
  let a : X → Vec r →L[ℂ] Vec N := fun x =>
    ((J.i (q x)).comp (e x).toLinearMap).toContinuousLinearMap
  let b : X → Vec N →L[ℂ] Vec r := fun x =>
    ((e x).symm.toLinearMap.comp (J.p (q x))).toContinuousLinearMap
  let a₀ := ((J.i y).comp s.toLinearMap).toContinuousLinearMap
  let b₀ := (s.symm.toLinearMap.comp (J.p y)).toContinuousLinearMap
  have ca : Continuous a := by
    rw [continuous_clm_apply]
    exact fun v => J.ci q q.continuous _ (cf v)
  have cb' : Continuous b := by
    rw [continuous_clm_apply]
    exact fun w => cb _ (J.cp q q.continuous (fun _ => w) continuous_const)
  have ha (x : A) : a x.val = a₀ := by
    apply ContinuousLinearMap.ext
    intro v
    exact project_point J (es x v)
  have hb (x : A) : b x.val = b₀ := by
    apply ContinuousLinearMap.ext
    intro v
    apply s.injective
    apply point_inj G y
    change G.point y (s ((e x.val).symm (J.p (q x.val) v))) =
      G.point y (s (s.symm (J.p y v)))
    rw [← es,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact congrArg (fun z => G.point z (J.p z v)) (collapse_on h x)
  obtain ⟨f,hf,fy⟩ := Descent.liftPair h ⟨a,ca⟩ a₀ ha
  obtain ⟨g,hg,gy⟩ := Descent.liftPair h ⟨b,cb'⟩ b₀ hb
  let u := fun z => (J.p z).comp (f z).toLinearMap
  let v := fun z => (g z).toLinearMap.comp (J.i z)
  have left (z : pairSpace A h) : Function.LeftInverse (v z) (u z) := by
    intro t
    change g z (J.i z (J.p z (f z t))) = t
    rcases cover h z with rfl|⟨x,rfl⟩
    · rw [fy,gy]
      change s.symm (J.p y (J.i y (J.p y (J.i y (s t))))) = t
      rw [J.left,J.left,s.symm_apply_apply]
    · rw [hf,hg]
      change (e x).symm (J.p (q x) (J.i (q x) (J.p (q x) (J.i (q x) (e x t))))) = t
      rw [J.left,J.left,LinearEquiv.symm_apply_apply]
  have right (z : pairSpace A h) : Function.RightInverse (v z) (u z) := by
    intro t
    change J.p z (f z (g z (J.i z t))) = t
    rcases cover h z with rfl|⟨x,rfl⟩
    · rw [fy,gy]
      change J.p y (J.i y (s (s.symm (J.p y (J.i y t))))) = t
      rw [s.apply_symm_apply,J.left,J.left]
    · rw [hf,hg]
      change J.p (q x) (J.i (q x) (e x ((e x).symm (J.p (q x) (J.i (q x) t))))) = t
      rw [LinearEquiv.apply_symm_apply,J.left,J.left]
  refine ⟨isoOf (fun z => LinearEquiv.ofLinearMap (u z) (v z)
    (LinearMap.ext (right z)) (LinearMap.ext (left z))) ?_⟩
  intro T _ x hx w
  erw [trivialGood r x hx]
  constructor
  · intro hw
    exact J.cp x hx _ ((f.continuous.comp hx).clm_apply hw)
  · intro hw
    exact ((g.continuous.comp hx).clm_apply (J.ci x hx _ hw)).congr
      (fun t => left (x t) (w t))

omit [T2Space X] [CompactSpace X] in
lemma extendSum {a : Triple A} (e : Extensible a) (D : Family X) (d : Presented D) :
    Extensible (directSum a (neutral A D d)) := by
  obtain ⟨i,c⟩ := e
  refine ⟨⟨fun x => (i.e x).prodCongr (LinearEquiv.refl ℂ _),?_,?_⟩,?_⟩
  · intro T _ b v hv; exact ⟨i.cont b (fun t => (v t).1) hv.1,hv.2⟩
  · intro T _ b v hv; exact ⟨i.back b (fun t => (v t).1) hv.1,hv.2⟩
  · intro x v; exact Prod.ext (c x v.1) rfl

lemma vanishes (h : IsClosed A) : Vanishes h := by
  rintro a z ⟨G,r,⟨D,l,k,s,seam⟩,hz⟩ ha
  obtain ⟨i,c⟩ := extendSum ha (single D) (.atom D)
  let e := fun x => (k.e x).symm.trans ((i.e x).symm.trans (l.e x))
  have t : Nonempty ((PlaneBundle.trivial ℂ (pairSpace A h) r).Iso G) := by
    apply trivialize (h := h) e s
    · intro x v
      let w := (i.e x.val).symm ((k.e x.val).symm v)
      refine (seam x w).trans ?_
      rw [← c]
      unfold w
      erw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    · intro v
      exact l.cont ι _ (i.back ι _ (k.back ι (fun _ => v)
        ((trivialGood r id continuous_id _).mpr continuous_const)))
    · intro v hv
      exact (trivialGood r id continuous_id _).mp (k.cont ι _ (i.cont ι _ (l.back ι v hv)))
  obtain ⟨t⟩ := t
  let := compactPair h
  let := hausdorffPair h
  apply Subtype.ext
  rw [hz,(@completion.{u,u} (pairSpace A h) _ _ _).2.1 t,sub_self]
  rfl

lemma stableTriv {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {G : PlaneBundle ℂ Y} {r : ℕ} (h : ofBundle G - ofBundle (.trivial ℂ Y r) = 0) :
    ∃ n, Nonempty ((G.sum (.trivial ℂ Y n)).Iso
      ((PlaneBundle.trivial ℂ Y r).sum (.trivial ℂ Y n))) := by
  let Z := PlaneBundle.trivial ℂ Y 0
  let T := PlaneBundle.trivial ℂ Y r
  obtain ⟨n,⟨i⟩⟩ := (equality G T Z Z).mp (h.trans (sub_self _).symm)
  let j := isoRefl (PlaneBundle.trivial ℂ Y n)
  exact ⟨n,⟨isoTrans (sumIso (isoSymm (isoTrans (commIso G Z) (unitIso G))) j)
    (isoTrans i (sumIso (unitIso T) j))⟩⟩

omit [T2Space X] [CompactSpace X] in
lemma stableNest {a : Triple A} {D H : Family X} {d : Presented D} {k : Presented H}
    (e : Extensible (directSum (directSum a (neutral A D d)) (neutral A H k))) :
    StableExt a := by
  obtain ⟨i,c⟩ := e
  let u := assoc a.E D H
  let v := assoc a.F D H
  refine ⟨whitney D H,.sum d k,⟨fun x =>
    (u.e x).symm.trans ((i.e x).trans (v.e x)),?_,?_⟩,?_⟩
  · intro T _ b w hw; exact v.cont b _ (i.cont b _ (u.back b w hw))
  · intro T _ b w hw; exact u.cont b _ (i.back b _ (v.back b w hw))
  · intro x w
    exact congrArg (v.e x.val) (c x ((u.e x.val).symm w))

local notation "triv" => PlaneBundle.trivial ℂ

def augment {Y : Type u} [TopologicalSpace Y] {B : Family X} {G : PlaneBundle ℂ Y}
    {q : C(X,Y)} (l : Identification B (single G) ι q) (n : ℕ) :
    Identification (whitney B (single (triv X n))) (single (G.sum (triv Y n))) ι q where
  e x := ((l.e x).prodCongr (LinearEquiv.refl ℂ (Vec n))).trans
    (BundleGroup.join G (triv Y n) (q x))
  cont := by
    intro T _ x v hv
    let p := q.comp x
    exact (joinCont G (triv Y n) p p.continuous _ _).mpr
      ⟨l.cont x (fun t => (v t).1) hv.1, (trivialGood n p p.continuous _).mpr
        ((trivialGood n x x.continuous (fun t => (v t).2)).mp hv.2)⟩
  back := by
    intro T _ x v hv
    let p := q.comp x
    have c := (parts G (triv Y n) p p.continuous v).mp hv
    exact ⟨l.back x _ c.1,(trivialGood n x x.continuous _).mpr
      ((trivialGood n p p.continuous _).mp c.2)⟩

def adjust {Y : Type u} [TopologicalSpace Y] {B : Family X} {G : PlaneBundle ℂ Y}
    {q : C(X,Y)} {r : ℕ} (l : Identification B (single G) ι q)
    (i : G.Iso (triv Y r)) (y : Y) (s : Vec r ≃ₗ[ℂ] G.Fiber y) :
    Identification B (single (triv X r)) ι ι :=
  let m : Vec r ≃ₗ[ℂ] Vec r := s.trans (Transport.fiberIso i y)
  let c := m.toContinuousLinearEquiv
  { e := fun x => (l.e x).trans ((Transport.fiberIso i (q x)).trans m.symm)
    cont := by
      intro T _ b v hv
      let p := q.comp b
      have a := (isoGood i p _).mp (l.cont b v hv)
      exact (trivialGood r b b.continuous _).mpr
        (c.symm.continuous.comp ((trivialGood r p p.continuous _).mp a))
    back := by
      intro T _ b v hv
      let p := q.comp b
      have a := (trivialGood r p p.continuous _).mpr
        (c.continuous.comp ((trivialGood r b b.continuous v).mp hv))
      exact l.back b _ ((isoGood (isoSymm i) p _).mp a) }

omit [T2Space X] [CompactSpace X] in
lemma adjust_apply {Y : Type u} [TopologicalSpace Y] {B : Family X} {G : PlaneBundle ℂ Y}
    {q : C(X,Y)} {r : ℕ} (l : Identification B (single G) ι q)
    (i : G.Iso (triv Y r)) (y : Y) (s : Vec r ≃ₗ[ℂ] G.Fiber y)
    (x : X) (v : B.V x) (w : Vec r)
    (e : G.point (q x) (l.e x v) = G.point y (s w)) :
    (adjust l i y s).e x v = w := by
  have he : q x = y := congrArg G.proj e
  subst y
  let m : Vec r ≃ₗ[ℂ] Vec r := s.trans (Transport.fiberIso i (q x))
  exact (congrArg (fun u => m.symm (Transport.fiberIso i (q x) u))
    (point_inj _ _ e)).trans (m.symm_apply_apply w)

lemma detects (h : IsClosed A) : Detects h := by
  rintro a ⟨G,r,⟨D,l,k,s,seam⟩,hz⟩
  let := compactPair h
  let := hausdorffPair h
  obtain ⟨n,⟨i⟩⟩ := stableTriv (G := G) (r := r) hz.symm
  let Y := pairSpace A h
  let y := Y.point
  let b := directSum a (neutral A (single D) (.atom D))
  let m := isoTrans i (trivialSum Y r n)
  let t : Vec (r+n) ≃ₗ[ℂ] (G.sum (triv Y n)).Fiber y :=
    (concat r n).symm.toLinearEquiv.trans
      ((s.prodCongr (LinearEquiv.refl ℂ (Vec n))).trans (BundleGroup.join G (triv Y n) y))
  let u := adjust (augment l n) m y t
  let v := post (augment k n) (trivialSum X r n)
  apply stableNest (D := single D) (d := .atom D)
    (H := single (triv X n)) (k := .atom _)
  refine ⟨⟨fun x => (u.e x).trans (v.e x).symm,?_,?_⟩,?_⟩
  · intro T _ x w hw; exact v.back x _ (u.cont x w hw)
  · intro T _ x w hw; exact u.back x _ (v.cont x w hw)
  · intro x w
    let p : Vec r := k.e x.val (b.seam.e x w.1)
    let z : Vec n := w.2
    have he : (triv Y n).point (collapse A h x.val) z = (triv Y n).point y z :=
      congrArg (fun a => (triv Y n).point a z) (collapse_on h x)
    have e : u.e x.val w = concat r n (p,z) := by
      apply adjust_apply
      change (G.sum (triv Y n)).point _ _ =
        (G.sum (triv Y n)).point y (BundleGroup.join G (triv Y n) y
          (s ((concat r n).symm (concat r n (p,z))).1,((concat r n).symm (concat r n (p,z))).2))
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact join_point G (triv Y n) (seam x w.1) he
    apply (v.e x.val).injective
    refine ((v.e x.val).apply_symm_apply _).trans (e.trans ?_)
    let J := BundleGroup.join (triv X r) (triv X n) x.val
    exact congrArg (concat r n) (J.symm_apply_apply (p,z)).symm

section Restrict
variable {Y Z W : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  {B : Set Y}

def restrictPlus {D : Family X} {F : Family Y} {f : C(X,Y)}
    (i : Identification D F ι f) (P : PlaneBundle ℂ Y) :
    Identification (whitney D (single (P.pullback f))) (whitney F (single P)) ι f where
  e x := (i.e x).prodCongr (LinearEquiv.refl ℂ _)
  cont := by
    intro T _ b v hv
    exact ⟨i.cont b (fun t => (v t).1) hv.1,
      (pulled P f b b.continuous (fun t => (v t).2)).mp hv.2⟩
  back := by
    intro T _ b v hv
    exact ⟨i.back b (fun t => (v t).1) hv.1,
      (pulled P f b b.continuous (fun t => (v t).2)).mpr hv.2⟩

def chain {D : Family X} {F : Family Y} {H : Family Z}
    {f : C(X,Y)} {g : C(Y,Z)}
    (i : Identification D F ι f) (j : Identification F H (ContinuousMap.id Y) g) :
    Identification D H ι (g.comp f) where
  e x := (i.e x).trans (j.e (f x))
  cont := by intro T _ b v hv; exact j.cont (f.comp b) _ (i.cont b v hv)
  back := by intro T _ b v hv; exact i.back b _ (j.back (f.comp b) v hv)

def toTrivial {D : Family X} {r : ℕ} {f : C(X,Y)}
    (i : Identification D (single (triv Y r)) ι f) :
    Identification D (single (triv X r)) ι ι where
  e := i.e
  cont := by
    intro T _ b v hv
    exact (trivialGood r b b.continuous _).mpr
      ((trivialGood r (f.comp b) (f.comp b).continuous _).mp (i.cont b v hv))
  back := by
    intro T _ b v hv
    exact i.back b v ((trivialGood r (f.comp b) (f.comp b).continuous v).mpr
      ((trivialGood r b b.continuous v).mp hv))

def rebase {D : Family X} {G : PlaneBundle ℂ Z} {g : C(X,Z)}
    (i : Identification D (single G) ι g)
    (p : C(W,Z)) (q : C(X,W)) (e : ∀ x, g x = p (q x)) :
    Identification D (single (G.pullback p)) ι q where
  e x := (i.e x).trans (move G (e x))
  cont := by
    intro T _ b v hv
    apply (pulled G p (q.comp b) (q.comp b).continuous _).mpr
    have c : Good G (g.comp b) (fun t => i.e (b t) (v t)) := i.cont b v hv
    exact c.congr (fun t => (move_point G (e (b t)) _).symm)
  back := by
    intro T _ b v hv
    have c := (pulled G p (q.comp b) (q.comp b).continuous v).mp hv
    apply i.back b (fun t => (move G (e (b t))).symm (v t))
    change Continuous _
    refine c.congr fun t => ?_
    exact (congrArg (G.point (p (q (b t)))) ((move G (e (b t))).apply_symm_apply (v t)).symm).trans
      (move_point G (e (b t)) _)

lemma pullPoint {G : PlaneBundle ℂ Z} (p : C(W,Z)) {x y : W} (e : x = y)
    {v : G.Fiber (p x)} {w : G.Fiber (p y)}
    (h : G.point (p x) v = G.point (p y) w) :
    (G.pullback p).point x v = (G.pullback p).point y w := by
  subst y
  exact congrArg ((G.pullback p).point x) (point_inj _ _ h)

lemma restrictDesc {h : IsClosed A} {k : IsClosed B}
    {a : Triple A} {b : Triple B} {f : C(X,Y)} {hf : Set.MapsTo f A B}
    (i : IsRestriction a b f hf)
    (p : C(pairSpace A h,pairSpace B k))
    (ep : ∀ x, collapse B k (f x) = p (collapse A h x))
    (ey : (pairSpace B k).point = p (pairSpace A h).point)
    {G : PlaneBundle ℂ (pairSpace B k)} {r : ℕ} (d : Descends k b G r) :
    Descends h a (G.pullback p) r := by
  obtain ⟨P,l,m,s,c⟩ := d
  obtain ⟨u,v,hc⟩ := i
  let L := chain (restrictPlus u P) l
  let M := chain (restrictPlus v P) m
  refine ⟨P.pullback f,rebase L p (collapse A h) ep,toTrivial M,
    s.trans (move G ey),?_⟩
  intro x w
  let z : B := ⟨f x.val,hf x.property⟩
  apply pullPoint p (collapse_on h x)
  refine (move_point G (ep x.val) _).trans
    ((c z (u.e x.val w.1,w.2)).trans (Eq.trans ?_ (move_point G ey _).symm))
  exact congrArg (fun t => G.point (pairSpace B k).point (s (m.e (f x.val) (t,w.2))))
    (hc x w.1).symm

lemma value {h : IsClosed A} {a : Triple A} {G : PlaneBundle ℂ (pairSpace A h)}
    {r : ℕ} {z} (g : Graph h a z) (d : Descends h a G r) :
    z.val = ofBundle G - ofBundle (.trivial ℂ (pairSpace A h) r) := by
  obtain ⟨w,k,e⟩ := reducedWitness d
  rw [unique (vanishes h) (detects h) g k,e]

end Restrict

open scoped unitInterval

lemma isoInvariant {h : IsClosed A} {a b : Triple A} {z w}
    (i : IsRestriction a b ι (fun _ h => h)) (f : Graph h a z) (g : Graph h b w) :
    z = w := by
  obtain ⟨G,r,d,e⟩ := g
  let := compactPair h
  let := hausdorffPair h
  have l := restrictDesc (h := h) i (ContinuousMap.id _) (fun _ => rfl) rfl d
  apply Subtype.ext
  rw [value f l,e,← (@identity (pairSpace A h) _ _ _ G)]
  rfl

lemma pathInvariant {h : IsClosed A} {a b : Triple A} {z w}
    (i : Homotopic a b) (f : Graph h a z) (g : Graph h b w) : z = w := by
  obtain ⟨c,h₀,h₁⟩ := i
  let B := (Prod.fst : X × I → X) ⁻¹' A
  have k : IsClosed B := h.preimage continuous_fst
  obtain ⟨_,G,r,d,_⟩ := total k c
  let q := collapse B k
  let y := (pairSpace B k).point
  have hc (x : A) : q.curry x.val = ContinuousMap.const I y := by
    apply ContinuousMap.ext
    intro t
    exact collapse_on k ⟨(x.val,t),x.property⟩
  obtain ⟨l,hl,hy⟩ := Descent.liftPair h q.curry (ContinuousMap.const I y) hc
  let H := l.uncurry
  let p := fun t : I => H.comp (endpoint (pairSpace A h) t)
  have ep (t : I) (x : X) : q (endpoint X t x) = p t (collapse A h x) :=
    (DFunLike.congr_fun (hl x) t).symm
  have ey (t : I) : y = p t (pairSpace A h).point := (DFunLike.congr_fun hy t).symm
  have e₀ := value f (restrictDesc h₀ (p 0) (ep 0) (ey 0) d)
  have e₁ := value g (restrictDesc h₁ (p 1) (ep 1) (ey 1) d)
  let := compactPair h
  let := hausdorffPair h
  apply Subtype.ext
  rw [e₀,e₁]
  exact congrArg (fun u => u - ofBundle (.trivial ℂ (pairSpace A h) r)) (ends G H)

lemma invariant {h : IsClosed A} {a b : Triple A} (i : R a b) :
    ∀ {z w}, Graph h a z → Graph h b w → z = w := by
  induction i with
  | iso e => exact fun f g => isoInvariant e f g
  | path e => exact fun f g => pathInvariant e f g
  | stabilize a D d =>
    intro z w f g
    have k := graph_add f (neutralGraph (vanishes h) D d)
    rw [add_zero] at k
    exact unique (vanishes h) (detects h) k g
  | refl => exact fun f g => unique (vanishes h) (detects h) f g
  | symm _ ih => exact fun f g => (ih g f).symm
  | @trans a b c _ _ i j =>
    intro z w f g
    obtain ⟨_,e⟩ := total h b
    exact (i f e).trans (j e g)
  | @add a b c d _ _ i j =>
    intro z w f g
    obtain ⟨x,hx⟩ := total h a
    obtain ⟨y,hy⟩ := total h b
    obtain ⟨u,hu⟩ := total h c
    obtain ⟨v,hv⟩ := total h d
    have eq := unique (vanishes h) (detects h) f (graph_add hx hu)
    rw [i hx hy,j hu hv] at eq
    exact eq.trans (unique (vanishes h) (detects h) (graph_add hy hv) g)

end Classification

theorem gluing : gluingType.{u} := by
  apply assemble
  · intro X _ _ _ A h a
    exact total h a
  · intro X _ _ _ A h a b z w f g
    exact ⟨fun i => Classification.invariant i f g,
      fun e => Classification.injective (Classification.detects h) f (e.symm ▸ g)⟩

end IndexGeometry.TOP05.Gluing
