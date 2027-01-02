import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnExcision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnGeometry
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open P202Specs.RelativeSingularChains
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open OrdinarySpec Shrink.Squeeze Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Excision
abbrev R := relativeFunctor sing.{0}
variable {A B X Y : Ch.{0}} {G : Type} [AddCommGroup G]

abbrev Split (f : A ⟶ B) := Ordinary.GradedSplit (ShortComplex.cokernelSequence f)

def splitOfRet (f : A ⟶ B)
    (h : ∀ i, ∃ r : B.X i ⟶ A.X i, f.f i ≫ r = 𝟙 _) : Split f :=
  fun i => ShortComplex.Splitting.ofExactOfRetraction _
    ((ShortComplex.cokernelSequence_exact f).map (HomologicalComplex.eval _ _ i))
    (h i).choose (h i).choose_spec (by
      change Epi ((HomologicalComplex.eval _ _ i).map (cokernel.π f))
      infer_instance)

def splitPair {P Q : Pair.{0}} (f : P ⟶ Q) (hi : Function.Injective f.map)
    (hf : ∀ x, f.map x ∈ Q.subspace ↔ x ∈ P.subspace) : Split (R.map f) :=
  splitOfRet _ (P202.ThomClass.relative_map_ordinary_split ℤ f hi hf)

lemma compare {f : A ⟶ B} {g : X ⟶ Y} (s : Split f) (t : Split g)
    {a : A ⟶ X} {b : B ⟶ Y} (h : f ≫ b = a ≫ g)
    (ha : isoOnGroups a G) (hb : isoOnGroups b G) :
    isoOnGroups (cokernel.map f g a b h) G := by
  let φ : ShortComplex.cokernelSequence f ⟶ ShortComplex.cokernelSequence g :=
    ShortComplex.homMk a b (cokernel.map f g a b h) h.symm
      (by simp [ShortComplex.cokernelSequence])
  exact (Ordinary.compareOfSplit φ s t G ha hb).2.2.2.2

abbrev H (G : Type) [AddCommGroup G] (d : ℤ) :=
  contra G ⋙ homologyFunctor _ _ d

abbrev res (G : Type) [AddCommGroup G] (d : ℤ) (f : A ⟶ B) :=
  (H G d).map f.op

lemma bij {f : A ⟶ B} (h : isoOnGroups f G) (d : ℤ) :
    Function.Bijective (res G d f) := by
  have := h.2
  change Function.Bijective (homologyMap ((contra G).map f.op) d)
  exact ConcreteCategory.bijective_of_isIso _

def up (n k : ℕ) : Shrink.Squeeze.pair n (k+1) ⟶ Shrink.Squeeze.pair n k :=
  ⟨TopCat.ofHom ⟨upAug n k 1,(continuous_inclusion (smaller n k 1)).sumMap continuous_id⟩,
    fun x hx => (value_up x).trans hx⟩

lemma up_inj (n k : ℕ) : Function.Injective (up n k).map := by
  change Function.Injective (Sum.map (Set.inclusion (smaller n k 1)) (@id Unit))
  exact Sum.map_injective.mpr ⟨Set.inclusion_injective _, Function.injective_id⟩

def upSplit (n k : ℕ) : Split (R.map (up n k)) :=
  splitPair _ (up_inj n k) (fun x => by
    change value n k 1 (upAug n k 1 x) = _ ↔ value n (k+1) 1 x = _
    rw [value_up])

lemma square (n k : ℕ) :
    R.map (up n k) ≫ R.map (projection n k) =
      R.map (projection n (k+1)) ≫ inclusion n k := by
  unfold inclusion push
  change _ = R.map _ ≫ R.map _
  rw [← R.map_comp,← R.map_comp]
  apply R.congr_map
  exact PairMap.ext _ _ rfl

def collapseMap (n k : ℕ) := cokernel.map _ _ _ _ (square n k)

lemma collapseIso (n k : ℕ) [NeZero n] (G : Type) [AddCommGroup G] :
    isoOnGroups (collapseMap n k) G :=
  compare (upSplit n k)
    (splitOfRet _ (Ordinary.pushRetract (step n k 1) (step_inj n k 1)))
    (square n k) (projection_iso _ _ G) (projection_iso _ _ G)


lemma res_comp (d : ℤ) (f : A ⟶ B) (g : B ⟶ Y) (x : (H G d).obj (op Y)) :
    res G d (f ≫ g) x = res G d f (res G d g x) := by
  rw [res, op_comp, Functor.map_comp]
  rfl

lemma binary (G : Type) [AddCommGroup G] (d : ℤ) (i : A ⟶ Y) (j : B ⟶ Y)
    (p : Y ⟶ A) (q : Y ⟶ B)
    (ip : i ≫ p = 𝟙 _) (iq : i ≫ q = 0)
    (jp : j ≫ p = 0) (jq : j ≫ q = 𝟙 _) (total : p ≫ i + q ≫ j = 𝟙 _) :
    Function.Bijective (fun x : (H G d).obj (op Y) => (res G d i x, res G d j x)) := by
  let v := fun x : (H G d).obj (op A) × (H G d).obj (op B) =>
    res G d p x.1 + res G d q x.2
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨v, ?_, ?_⟩
  · intro x
    change res G d p (res G d i x) + res G d q (res G d j x) = x
    rw [← res_comp, ← res_comp]
    have h := congrArg (fun f : Y ⟶ Y => res G d f x) total
    simp [res] at h
    simpa [res] using! h
  · rintro ⟨x,y⟩
    apply Prod.ext
    · change res G d i (res G d p x + res G d q y) = x
      rw [map_add, ← res_comp, ← res_comp, ip, iq]
      simp [res]
      rfl
    · change res G d j (res G d p x + res G d q y) = y
      rw [map_add, ← res_comp, ← res_comp, jp, jq]
      simp [res]
      rfl

section
variable {I : Ch.{0}}

/-- A relative cover gives a pushout up to chain equivalence. Quotienting
by A separates the two pieces because the common part maps through A. -/
lemma glue (G : Type) [AddCommGroup G] (d : ℤ)
    (a : A ⟶ X) (b : I ⟶ B) (u : I ⟶ A)
    (l : X ⟶ Y) (r : B ⟶ Y) (v : A ⟶ Y)
    (al : a ≫ l = v) (br : b ≫ r = u ≫ v)
    (s : Split v)
    (m : cokernel (biprod.lift (u ≫ a) (-b)) ⟶ Y)
    (ml : biprod.inl ≫ cokernel.π _ ≫ m = l)
    (mr : biprod.inr ≫ cokernel.π _ ≫ m = r)
    (hm : isoOnGroups m G) :
    Function.Bijective (fun x : (H G d).obj (op (cokernel v)) =>
      (res G d (cokernel.map a v (𝟙 _) l (by simpa using al)) x,
       res G d (cokernel.map b v u r br) x)) := by
  let w := biprod.lift (u ≫ a) (-b)
  let L := biprod.inl ≫ cokernel.π w
  let T := biprod.inr ≫ cokernel.π w
  let z := a ≫ L
  have zm : z ≫ m = 𝟙 _ ≫ v := by simp [z,L,ml,al,w]
  have bz : b ≫ T = u ≫ z := by
    have hw := (congrArg (fun f => f ≫ cokernel.π w) (show w = _ from biprod.lift_eq)).symm.trans (cokernel.condition w)
    rw [Preadditive.add_comp,
      Preadditive.neg_comp, Preadditive.neg_comp, ← sub_eq_add_neg, sub_eq_zero] at hw
    simpa [T,z,L,Category.assoc] using hw.symm
  let t : Split z := splitOfRet z (fun n => ⟨m.f n ≫ (s n).r, by
    rw [← Category.assoc, ← comp_f, zm, Category.id_comp]
    exact (s n).f_r⟩)
  let e := cokernel.map z v (𝟙 _) m zm
  have he : isoOnGroups e G := compare t s zm (by constructor <;> simp <;> infer_instance) hm
  let i := cokernel.map a z (𝟙 _) L (by simp [z])
  let j := cokernel.map b z u T bz
  let p₀ := cokernel.desc w (biprod.fst ≫ cokernel.π a) (by simp [w])
  let q₀ := cokernel.desc w (biprod.snd ≫ cokernel.π b) (by simp [w])
  let p := cokernel.desc z p₀ (by simp [z,L,p₀])
  let q := cokernel.desc z q₀ (by simp [z,L,q₀])
  have ht : p ≫ i + q ≫ j = 𝟙 _ := by
    apply (cancel_epi (cokernel.π z)).mp
    apply (cancel_epi (cokernel.π w)).mp
    apply biprod.hom_ext' <;>
      simp [i,j,p,q,p₀,q₀,L,T,Preadditive.comp_add]
  have hb := binary G d i j p q
    (by apply (cancel_epi (cokernel.π a)).mp; simp [i,p,p₀,L])
    (by apply (cancel_epi (cokernel.π a)).mp; simp [i,q,q₀,L])
    (by apply (cancel_epi (cokernel.π b)).mp; simp [j,p,p₀,T])
    (by apply (cancel_epi (cokernel.π b)).mp; simp [j,q,q₀,T]) ht
  have il : cokernel.map a v (𝟙 _) l (by simpa using al) = i ≫ e := by
    apply (cancel_epi (cokernel.π a)).mp
    simp [i,e,L,w, reassoc_of% ml]
  have jr : cokernel.map b v u r br = j ≫ e := by
    apply (cancel_epi (cokernel.π b)).mp
    simp [j,e,T,w, reassoc_of% mr]
  simp only [il,jr,res_comp]
  exact hb.comp (bij he d)
end
open P202Specs.MayerVietoris
variable {P Q D E : Pair.{0}}

abbrev Cok (f : P ⟶ Q) := cokernel (R.map f)
abbrev Coh (G : Type) [AddCommGroup G] (d : ℤ) (f : P ⟶ Q) :=
  (H G d).obj (op (Cok f))

def induce (f : P ⟶ Q) (g : D ⟶ E) (a : P ⟶ D) (b : Q ⟶ E)
    (h : f ≫ b = a ≫ g) : Cok f ⟶ Cok g :=
  cokernel.map _ _ (R.map a) (R.map b) (by rw [← R.map_comp,h,R.map_comp])

@[reassoc (attr := simp)]
lemma induce_π (f : P ⟶ Q) (g : D ⟶ E) (a : P ⟶ D) (b : Q ⟶ E)
    (h : f ≫ b = a ≫ g) :
    cokernel.π (R.map f) ≫ induce f g a b h = R.map b ≫ cokernel.π (R.map g) :=
  cokernel.π_desc _ _ _

lemma mv (G : Type) [AddCommGroup G] (d : ℤ) (C : CoverPair.{0,0})
    (v : P ⟶ C.pair) (s : Split (R.map v))
    (a : P ⟶ C.leftPair) (u : C.intersectionPair ⟶ P)
    (ha : a ≫ C.leftInclusion = v) (hu : u ≫ a = C.toLeft)
    (hr : C.toRight ≫ C.rightInclusion = u ≫ v) :
    Function.Bijective (fun x : Coh G d v =>
      (res G d (induce a v (𝟙 _) C.leftInclusion (by simpa using ha)) x,
       res G d (induce C.toRight v u C.rightInclusion hr) x)) := by
  let m := P202.MayerVietoris.comparison R C
  have hm : isoOnGroups m G := by
    obtain ⟨e,he⟩ := P202.ThomClass.relative_cover_comparison_homotopy ℤ C
    change isoOnGroups (P202.ThomClass.relativeCoverComparison ℤ C) G
    rw [← he]
    exact Ordinary.isoOfEquiv e G
  have ml : biprod.inl ≫ cokernel.π (chainFirst R C) ≫ m = R.map C.leftInclusion := by
    simp [m,P202.MayerVietoris.comparison,chainSum]
  have mr : biprod.inr ≫ cokernel.π (chainFirst R C) ≫ m = R.map C.rightInclusion := by
    simp [m,P202.MayerVietoris.comparison,chainSum]
  have aux : ∃ m : cokernel (biprod.lift (R.map u ≫ R.map a) (-R.map C.toRight)) ⟶ R.obj C.pair,
      biprod.inl ≫ cokernel.π _ ≫ m = R.map C.leftInclusion ∧
      biprod.inr ≫ cokernel.π _ ≫ m = R.map C.rightInclusion ∧ isoOnGroups m G := by
    rw [← R.map_comp,hu]
    exact ⟨m,ml,mr,hm⟩
  obtain ⟨m',hl',hr',hm'⟩ := aux
  have h := glue G d (R.map a) (R.map C.toRight) (R.map u) (R.map C.leftInclusion)
    (R.map C.rightInclusion) (R.map v) (by rw [← R.map_comp,ha])
    (by rw [← R.map_comp,hr,R.map_comp]) s m' hl' hr' hm'
  unfold induce
  simp only [R.map_id]
  exact h

structure OpenPair (f : P ⟶ Q) : Prop where
  emb : IsOpenEmbedding f.map
  reflects : ∀ x, f.map x ∈ Q.subspace ↔ x ∈ P.subspace

def OpenPair.split {f : P ⟶ Q} (h : OpenPair f) : Split (R.map f) :=
  splitPair _ h.emb.injective h.reflects

lemma OpenPair.iso {f : P ⟶ Q} (h : OpenPair f) (hs : Function.Surjective f.map) :
    IsIso f := by
  let e := (Equiv.ofBijective f.map ⟨h.emb.injective,hs⟩).toHomeomorphOfIsInducing
    h.emb.toIsEmbedding.toIsInducing
  let i := P202.ThomClass.pairIsoOfHomeomorph P Q e (fun x => (h.reflects x).symm)
  have eq : f = i.hom := PairMap.ext _ _ rfl
  rw [eq]
  infer_instance

lemma OpenPair.comp {f : P ⟶ Q} {g : Q ⟶ D} (hf : OpenPair f) (hg : OpenPair g) :
    OpenPair (f ≫ g) :=
  ⟨hg.emb.comp hf.emb, fun _ => (hg.reflects _).trans (hf.reflects _)⟩

def restrictTo (f : P ⟶ Q) (V : Set Q.space) (h : ∀ x, f.map x ∈ V) :
    P ⟶ P202Specs.MayerVietoris.piece Q V :=
  ⟨TopCat.ofHom ⟨fun x => ⟨f.map x,h x⟩,f.map.hom.continuous.subtype_mk _⟩,
    fun _ hx => f.mapsTo hx⟩

lemma OpenPair.restrict {f : P ⟶ Q} (hf : OpenPair f)
    {V : Set Q.space} (ho : IsOpen V) (h : ∀ x, f.map x ∈ V) :
    OpenPair (restrictTo f V h) :=
  ⟨IsOpenEmbedding.of_comp _ ho.isOpenEmbedding_subtypeVal hf.emb,hf.reflects⟩

lemma factor {P' Q' : Pair.{0}}
    {f : P ⟶ Q} {g : D ⟶ E} {v : P' ⟶ Q'}
    {a : P ⟶ D} {b : Q ⟶ E} {c : D ⟶ P'} {l : E ⟶ Q'}
    {t : P ⟶ P'} {r : Q ⟶ Q'}
    {h : f ≫ b = a ≫ g} {k : g ≫ l = c ≫ v} {e : f ≫ r = t ≫ v}
    (eq : b ≫ l = r) :
    induce f g a b h ≫ induce g v c l k = induce f v t r e := by
  apply (cancel_epi (cokernel.π (R.map f))).mp
  rw [induce_π_assoc,induce_π,induce_π,← Category.assoc,← R.map_comp,eq]

lemma induce_iso {f : P ⟶ Q} {g : D ⟶ E} {a : P ⟶ D} {b : Q ⟶ E}
    [IsIso a] [IsIso b] (h : f ≫ b = a ≫ g) (G : Type) [AddCommGroup G] (d : ℤ) :
    Function.Bijective (res G d (induce f g a b h)) := by
  unfold induce res
  exact ConcreteCategory.bijective_of_isIso _

lemma bij_right {A B X Y : Ch.{0}} (G : Type) [AddCommGroup G] (d : ℤ)
    (l : A ⟶ Y) (r : B ⟶ Y) (p : X ⟶ B) (q : X ⟶ Y)
    (e : q = p ≫ r) (hp : Function.Bijective (res G d p))
    (h : Function.Bijective (fun x : (H G d).obj (op Y) => (res G d l x,res G d r x))) :
    Function.Bijective (fun x : (H G d).obj (op Y) => (res G d l x,res G d q x)) := by
  rw [e]
  simp only [res_comp]
  exact (Function.bijective_id.prodMap hp).comp h


lemma mvIso (G : Type) [AddCommGroup G] (d : ℤ) (C : CoverPair.{0,0})
    (v : P ⟶ C.pair) (hv : OpenPair v)
    (a : P ⟶ C.leftPair) (ha : a ≫ C.leftInclusion = v)
    (j : D ⟶ E) (g : E ⟶ C.pair) (t : D ⟶ P) (ht : j ≫ g = t ≫ v)
    (b : E ⟶ C.rightPair) (c : D ⟶ C.intersectionPair) [IsIso b] [IsIso c]
    (hb : j ≫ b = c ≫ C.toRight) (hc : t ≫ a = c ≫ C.toLeft)
    (bg : b ≫ C.rightInclusion = g) :
    Function.Bijective (fun x : Coh G d v =>
      (res G d (induce a v (𝟙 _) C.leftInclusion (by simpa using ha)) x,
       res G d (induce j v t g ht) x)) := by
  let u := inv c ≫ t
  have cu : c ≫ u = t := by simp [u]
  have hu : u ≫ a = C.toLeft := by
    apply (cancel_epi c).mp
    rw [← Category.assoc,cu,hc]
  have hr : C.toRight ≫ C.rightInclusion = u ≫ v := by
    apply (cancel_epi c).mp
    rw [← Category.assoc,← Category.assoc,cu,← ht,← hb,Category.assoc,bg]
  have h := mv G d C v hv.split a u ha hu hr
  have e : induce j v t g ht = induce j C.toRight c b hb ≫
      induce C.toRight v u C.rightInclusion hr := (factor bg).symm
  exact bij_right G d _ _ _ _ e (induce_iso hb G d) h

lemma addPatch (G : Type) [AddCommGroup G] (d : ℤ)
    (v : P ⟶ Q) (hv : OpenPair v)
    (j : D ⟶ E) (hj : OpenPair j) (g : E ⟶ Q) (hg : OpenPair g)
    (t : D ⟶ P) (ht : j ≫ g = t ≫ v)
    (W : Set Q.space) (ho : IsOpen W) (hw : ∀ x, v.map x ∈ W)
    (cover : W ∪ Set.range g.map = Set.univ)
    (inter : ∀ y, g.map y ∈ W → y ∈ Set.range j.map) :
    Function.Bijective (fun x : Coh G d v =>
      (res G d (induce (restrictTo v W hw) v (𝟙 _) (pieceInclusion Q W)
        (PairMap.ext _ _ rfl)) x, res G d (induce j v t g ht) x)) := by
  let C := CoverPair.ofSets.{0,0} Q W (Set.range g.map) ho hg.emb.isOpen_range cover
  let a : P ⟶ C.leftPair := restrictTo v W hw
  let b : E ⟶ C.rightPair := restrictTo g _ (fun y => ⟨y,rfl⟩)
  have hi (x : D.space) : g.map (j.map x) ∈ W := by
    have e : g.map (j.map x) = v.map (t.map x) :=
      congrArg (fun f : D ⟶ Q => f.map x) ht
    rw [e]
    exact hw _
  let c : D ⟶ C.intersectionPair :=
    restrictTo (j ≫ g) _ (fun x => ⟨hi x, j.map x,rfl⟩)
  have ib : IsIso b := by
    apply (hg.restrict hg.emb.isOpen_range _).iso
    rintro ⟨_,y,rfl⟩
    exact ⟨y,rfl⟩
  have ic : IsIso c := by
    apply ((hj.comp hg).restrict (ho.inter hg.emb.isOpen_range) _).iso
    rintro ⟨_,h,y,rfl⟩
    obtain ⟨x,rfl⟩ := inter y h
    exact ⟨x,rfl⟩
  have hb : j ≫ b = c ≫ C.toRight := PairMap.ext _ _ rfl
  have hc : t ≫ a = c ≫ C.toLeft := by
    apply PairMap.ext
    ext x
    apply Subtype.ext
    exact congrArg (fun f : D ⟶ Q => f.map x) ht.symm
  exact mvIso G d C v hv a (PairMap.ext _ _ rfl) j g t ht b c hb hc (PairMap.ext _ _ rfl)

lemma emptyCoh {v : P ⟶ Q} (hv : OpenPair v) (hs : Function.Surjective v.map)
    (G : Type) [AddCommGroup G] (d : ℤ) (x : Coh G d v) : x = 0 := by
  have := hv.iso hs
  have h : 𝟙 (Cok v) = 0 := by
    apply (cancel_epi (cokernel.π (R.map v))).mp
    apply (cancel_epi (R.map v)).mp
    simp
  have hh : 𝟙 (Coh G d v) = 0 := by
    change 𝟙 ((H G d).obj (op (Cok v))) = _
    rw [← (H G d).map_id,← op_id,h,op_zero,Functor.map_zero]
  exact congrArg (fun f : Coh G d v ⟶ Coh G d v => f x) hh

lemma assemble {ι : Type} {D E : ι → Pair.{0}}
    (j : ∀ i, D i ⟶ E i) (hj : ∀ i, OpenPair (j i)) (t : ∀ i, D i ⟶ P)
    (G : Type) [AddCommGroup G] (d : ℤ) (y : ∀ i, Coh G d (j i))
    (s : Finset ι) (v : P ⟶ Q) (hv : OpenPair v)
    (g : ∀ i : ι, i ∈ s → (E i ⟶ Q))
    (hg : ∀ i h, OpenPair (g i h))
    (ht : ∀ i h, j i ≫ g i h = t i ≫ v)
    (pre : ∀ i h x, (g i h).map x ∈ Set.range v.map → x ∈ Set.range (j i).map)
    (meet : ∀ i h l h' x z, (g i h).map x = (g l h').map z → i ≠ l →
      x ∈ Set.range (j i).map)
    (cover : ∀ x, x ∈ Set.range v.map ∨ ∃ i h, x ∈ Set.range (g i h).map) :
    ∃! x : Coh G d v, ∀ i h, res G d (induce (j i) v (t i) (g i h) (ht i h)) x = y i := by
  classical
  induction s using Finset.induction_on generalizing Q with
  | empty =>
    have hs : Function.Surjective v.map := fun x =>
      (cover x).resolve_right (by rintro ⟨i,h,_⟩; simp at h)
    exact ⟨0,fun i h => (Finset.notMem_empty i h).elim,fun x _ => emptyCoh hv hs G d x⟩
  | @insert b s hb ih =>
    let m (i : ι) (h : i ∈ s) := show i ∈ Insert.insert b s from Finset.mem_insert.mpr (Or.inr h)
    let h₀ := Finset.mem_insert_self b s
    let W := Set.range v.map ∪ ⋃ i, ⋃ h : i ∈ s, Set.range (g i (m i h)).map
    have ho : IsOpen W := hv.emb.isOpen_range.union
      (isOpen_iUnion fun i => isOpen_iUnion fun h => (hg i (m i h)).emb.isOpen_range)
    have hw (x : P.space) : v.map x ∈ W := Or.inl ⟨x,rfl⟩
    have gw (i : ι) (h : i ∈ s) (x : (E i).space) : (g i (m i h)).map x ∈ W :=
      Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨h,x,rfl⟩⟩)
    have cov : W ∪ Set.range (g b h₀).map = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      rcases cover x with hx|⟨i,hi,z,rfl⟩
      · exact Or.inl (Or.inl hx)
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact Or.inr ⟨z,rfl⟩
      exact Or.inl (gw i h z)
    have inter (x) (hx : (g b h₀).map x ∈ W) : x ∈ Set.range (j b).map := by
      rcases hx with hx|hx
      · exact pre b h₀ x hx
      obtain ⟨i,h⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hi,z,e⟩ := Set.mem_iUnion.mp h
      exact meet b h₀ i _ x z e.symm (by rintro rfl; contradiction)
    let a := restrictTo v W hw
    let f (i) (h : i ∈ s) := restrictTo (g i (m i h)) W (gw i h)
    have tf (i) (h : i ∈ s) : j i ≫ f i h = t i ≫ a := by
      apply PairMap.ext
      ext x
      apply Subtype.ext
      exact congrArg (fun p : D i ⟶ Q => p.map x) (ht i (m i h))
    obtain ⟨z,hz,uz⟩ := ih a (hv.restrict ho hw) f
      (fun i h => (hg i _).restrict ho _) tf
      (by
        rintro i h x ⟨w,e⟩
        exact pre i (m i h) x ⟨w,congrArg Subtype.val e⟩)
      (fun i h l h' x w e => meet i (m i h) l (m l h') x w (congrArg Subtype.val e))
      (by
        rintro ⟨x,hx|hx⟩
        · obtain ⟨w,rfl⟩ := hx
          exact Or.inl ⟨w,rfl⟩
        obtain ⟨i,h⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hi,w,rfl⟩ := Set.mem_iUnion.mp h
        exact Or.inr ⟨i,hi,w,rfl⟩)
    let L := induce a v (𝟙 _) (pieceInclusion Q W) (PairMap.ext _ _ rfl)
    have fact (x : Coh G d v) (i) (h : i ∈ s) :
        res G d (induce (j i) a (t i) (f i h) (tf i h)) (res G d L x) =
        res G d (induce (j i) v (t i) (g i (m i h)) (ht i _)) x := by
      rw [← res_comp]
      exact congrArg (fun p : Cok (j i) ⟶ Cok v => res G d p x)
        (factor (PairMap.ext _ _ rfl))
    have biject := addPatch G d v hv (j b) (hj b) (g b h₀) (hg b _) (t b) (ht b _)
      W ho hw cov inter
    obtain ⟨x,hx⟩ := biject.2 (z,y b)
    have xl : res G d L x = z := congrArg Prod.fst hx
    refine ⟨x,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact congrArg Prod.snd hx
      rw [← fact x i h,xl]
      exact hz i h
    · intro w hw'
      apply biject.1
      rw [hx]
      apply Prod.ext
      · apply uz
        intro i hi
        rw [fact w i hi]
        exact hw' _ _
      · exact hw' _ _
section

lemma deformation {f : P ⟶ Q} (g : Q ⟶ P) (h : f ≫ g = 𝟙 _)
    (H : P202Specs.PrismHomotopy.PairHomotopy (𝟙 Q) (g ≫ f))
    (G : Type) [AddCommGroup G] : isoOnGroups (R.map f) G := by
  obtain ⟨_,_,k,_⟩ := JointTopology.Singular.relative ℤ ℤ H
  change Homotopy (R.map (g ≫ f)) (R.map (𝟙 Q)) at k
  rw [R.map_comp,R.map_id] at k
  let e : HomotopyEquiv (R.obj P) (R.obj Q) :=
    ⟨R.map f,R.map g,by rw [← R.map_comp,h,R.map_id]; exact Homotopy.refl _,k⟩
  exact Ordinary.isoOfEquiv e G

variable {n k : ℕ} (b : Shape n k)
abbrev Patch := domain b 1
abbrev Away := {u : Patch b // (flatten b u).1 ≠ 0}

def patch : Pair.{0} := ⟨TopCat.of (Patch b),flatten b ⁻¹' F b⟩
def away : Pair.{0} := ⟨TopCat.of (Away b),Subtype.val ⁻¹' (patch b).subspace⟩
def inc : away b ⟶ patch b :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩

lemma inc_open : OpenPair (inc b) :=
  ⟨(isOpen_ne_fun (flatten_cont b 1).fst continuous_const).isOpenEmbedding_subtypeVal,
    fun _ => Iff.rfl⟩

def ins : modelPair b ⟶ patch b :=
  ⟨TopCat.ofHom ⟨insert b,insert_cont b 1⟩,fun _ h => h⟩

def ins' : modelStarPair b ⟶ away b :=
  ⟨TopCat.ofHom ⟨fun v => ⟨insert b v.val,fun e => v.property ((congrArg Prod.fst (retract b v.val)).symm.trans e)⟩,
    ((insert_cont b 1).comp continuous_subtype_val).subtype_mk _⟩,fun _ h => h⟩

def flat : patch b ⟶ modelPair b :=
  ⟨TopCat.ofHom ⟨flatten b,flatten_cont b 1⟩,fun _ h => h⟩

def flat' : away b ⟶ modelStarPair b :=
  ⟨TopCat.ofHom ⟨fun u => ⟨flatten b u.val,u.property⟩,
    ((flatten_cont b 1).comp continuous_subtype_val).subtype_mk _⟩,fun _ h => h⟩

def slideH : P202Specs.PrismHomotopy.PairHomotopy (𝟙 (patch b)) (flat b ≫ ins b) :=
  ⟨⟨⟨fun z => slide b z.1 z.2,slide_cont b 1⟩,slide_zero b,slide_one b⟩,
    fun _ x => x.property⟩

def slideH' : P202Specs.PrismHomotopy.PairHomotopy (𝟙 (away b)) (flat' b ≫ ins' b) :=
  ⟨⟨⟨fun z => ⟨slide b z.1 z.2.val, fun e => z.2.property ((b.normal_deform z.1 z.2.val.val.1.val).symm.trans e)⟩,
    ((slide_cont b 1).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
      fun x => Subtype.ext (slide_zero b x.val),fun x => Subtype.ext (slide_one b x.val)⟩,
    fun _ x => x.property⟩

def localMap := induce (modelInclusion b) (inc b) (ins' b) (ins b) (PairMap.ext _ _ rfl)

lemma local_iso (G : Type) [AddCommGroup G] : isoOnGroups (localMap b) G := by
  have s := splitPair (modelInclusion b) (fun _ _ e => Subtype.ext e) (fun _ => Iff.rfl)
  have h := deformation (flat b) (by
    apply PairMap.ext
    exact TopCat.hom_ext (ContinuousMap.ext (retract b))) (slideH b) G
  have h' := deformation (flat' b) (by
    apply PairMap.ext
    exact TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext (retract b x.val))) (slideH' b) G
  exact compare s (inc_open b).split (by rw [← R.map_comp,← R.map_comp]; exact R.congr_map (PairMap.ext _ _ rfl)) h' h

def chartMap : patch b ⟶ Shrink.Squeeze.pair n k :=
  ⟨TopCat.ofHom ⟨fun u => Sum.inl ⟨chart b 1 u,mem_U.mpr (b.lower u.property)⟩,
    continuous_inl.comp ((chart_open b 1).continuous.subtype_mk _)⟩,
    fun u h => (fat_iff u.val).mpr h⟩

def nextMap : away b ⟶ Shrink.Squeeze.pair n (k+1) :=
  ⟨TopCat.ofHom ⟨fun u => Sum.inl ⟨chart b 1 u.val,
    mem_U.mpr ((b.punctured u.val.property).mp u.property)⟩,
    continuous_inl.comp (((chart_open b 1).continuous.comp continuous_subtype_val).subtype_mk _)⟩,
    fun u h => (fat_iff u.val.val).mpr h⟩

lemma chartMap_open : OpenPair (chartMap b) := by
  let f : Patch b → U n k 1 := fun u => ⟨chart b 1 u,mem_U.mpr (b.lower u.property)⟩
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_comp f (open_U n k 1).isOpenEmbedding_subtypeVal (chart_open b 1)
  exact ⟨IsOpenEmbedding.inl.comp hf,fun u => fat_iff u.val⟩

lemma up_open (n k : ℕ) : OpenPair (up n k) := by
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
    (up n k).map.hom.continuous (up_inj n k) ?_,?_⟩
  · exact (IsOpenEmbedding.inclusion (smaller n k 1)
      ((open_U n (k+1) 1).preimage continuous_subtype_val)).isOpenMap.sumMap IsOpenMap.id
  · intro x
    change value n k 1 (upAug n k 1 x) = _ ↔ value n (k+1) 1 x = _
    rw [value_up]

lemma fits : inc b ≫ chartMap b = nextMap b ≫ up n k := PairMap.ext _ _ rfl

lemma inc_range (x : (patch b).space) (h : chart b 1 x ∈ U n (k+1) 1) :
    x ∈ Set.range (inc b).map :=
  ⟨⟨x,(b.punctured x.property).mpr (mem_U.mp h)⟩,rfl⟩

lemma preimage (x : (patch b).space) (h : (chartMap b).map x ∈ Set.range (up n k).map) :
    x ∈ Set.range (inc b).map := by
  obtain ⟨y,e⟩ := h
  rcases y with y|y
  · apply inc_range
    have eq : y.val = chart b 1 x := congrArg Subtype.val (Sum.inl.inj e)
    rw [← eq]
    exact y.property
  · exact (Sum.inr_ne_inl e).elim

lemma meet (c : Shape n k) (x : (patch b).space) (z : (patch c).space)
    (h : (chartMap b).map x = (chartMap c).map z) (ne : b ≠ c) :
    x ∈ Set.range (inc b).map :=
  inc_range b x (overlap b c x z (congrArg Subtype.val (Sum.inl.inj h)) ne)

lemma covers (x : (Shrink.Squeeze.pair n k).space) :
    x ∈ Set.range (up n k).map ∨ ∃ i : Shape n k, x ∈ Set.range (chartMap i).map := by
  rcases x with ⟨x,hx⟩|x
  · rw [cover_U] at hx
    rcases hx with h|h
    · exact Or.inl ⟨Sum.inl ⟨x,h⟩,rfl⟩
    obtain ⟨c,u,rfl⟩ := Set.mem_iUnion.mp h
    exact Or.inr ⟨c,u,rfl⟩
  · exact Or.inl ⟨Sum.inr x,rfl⟩

def inclusionMap := induce (inc b) (up n k) (nextMap b) (chartMap b) (fits b)

lemma full_slice : localMap b ≫ inclusionMap b ≫ collapseMap n k = slice b := by
  apply (cancel_epi (cokernel.π (R.map (modelInclusion b)))).mp
  unfold localMap inclusionMap collapseMap slice
  rw [induce_π_assoc,induce_π_assoc,cokernel.π_desc]
  simp only [← Category.assoc,← R.map_comp]
  exact (cokernel.π_desc (relativeMap sing (modelInclusion b)) _ _).symm
end

variable {n k : ℕ}

lemma patches (n k : ℕ) (G : Type) [AddCommGroup G] (d : ℤ) :
    Function.Bijective (fun x : Coh G d (up n k) =>
      fun b : Shape n k => res G d (inclusionMap b) x) := by
  classical
  let : Fintype (Shape n k) := Fintype.ofInjective Shape.col (by
    rintro ⟨a,h,g⟩ ⟨b,l,z⟩ e
    cases (show a = b from e)
    rfl)
  apply (Function.bijective_iff_existsUnique _).mpr
  intro y
  have h := assemble (inc (n := n) (k := k)) inc_open nextMap G d y
    Finset.univ (up n k) (up_open n k)
    (fun i _ => chartMap i) (fun i _ => chartMap_open i)
    (fun i _ => fits i) (fun i _ => preimage i)
    (fun i _ l _ => meet i l) (by
      intro x
      rcases covers x with h|⟨i,hi⟩
      · exact Or.inl h
      exact Or.inr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨x,hx,ux⟩ := h
  exact ⟨x,funext (fun i => hx i (Finset.mem_univ i)),fun z hz =>
    ux z (fun i _ => congrFun hz i)⟩

lemma restrict_bij (n k : ℕ) [NeZero n] (G : Type) [AddCommGroup G] (d : ℤ) :
    Function.Bijective (fun x : (H G d).obj (op (cokernel (inclusion n k))) =>
      fun b : Shape n k => res G d (slice b) x) := by
  have h : Function.Bijective (fun y : ∀ b : Shape n k, Coh G d (inc b) =>
      fun b => res G d (localMap b) (y b)) := by
    constructor
    · intro x y e
      exact funext fun b => (bij (local_iso b G) d).1 (congrFun e b)
    · intro y
      choose x hx using fun b => (bij (local_iso b G) d).2 (y b)
      exact ⟨x,funext hx⟩
  simp only [← full_slice,res_comp]
  exact h.comp ((patches n k G d).comp (bij (collapseIso n k G) d))

end Excision

theorem sliceEquiv : sliceEquivSpec := by
  intro n k hn _ _ G _ j
  let : NeZero n := ⟨hn.ne'⟩
  let f : relative n k G j →+ (∀ b : Shape n k, modelH b G (deg n j)) :=
    { toFun := fun x b => homologyMap ((contra G).map (slice b).op) (deg n j) x
      map_zero' := funext fun b => map_zero (homologyMap ((contra G).map (slice b).op) (deg n j)).hom
      map_add' := fun x y => funext fun b =>
        map_add (homologyMap ((contra G).map (slice b).op) (deg n j)).hom x y }
  exact ⟨AddEquiv.ofBijective f (Excision.restrict_bij n k G (deg n j)),fun _ _ => rfl⟩

end IndexGeometry.TOP05.JamesBonds.Charts.Relative
