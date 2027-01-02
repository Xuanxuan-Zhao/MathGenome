import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSmashWeak
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomPushoutGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentBarRightTranslation
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointTopology.Homotopy
open Topology TopologicalSpace KTheoryFoundations.ReducedBarSpec
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomGluing
open ThomFunctor.Exterior.Interchange.Glue
open private kProdMap_weakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentBarRightTranslation
open private intoK smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private compactlyGenerated_prod_compact from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private compactlyGenerated_kification continuous_from_kification_id from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

abbrev Obj := Spaces.Objects.{0}
variable (A B : Obj)

theorem closedPoint : IsClosed ({A.val.point} : Set A.val) := by
  let := A.property.1
  exact UCompactlyGeneratedSpace.isClosed.{0} fun K f => A.property.2 K f (.const _ A.val.point)

/-- The delay is the time needed to reach the point whenever it is less than one. -/
structure Motion (X : BasedSpace.{0}) where
  move : C(X × ℝ, X)
  delay : C(X, ℝ)
  nn : ∀ x, 0 ≤ delay x
  start : ∀ x, move (x,0) = x
  fix : ∀ s, move (X.point,s) = X.point
  zero : delay X.point = 0
  hit : ∀ x s, delay x < 1 → delay x ≤ s → move (x,s) = X.point

/-- Measure the displacement of the time coordinate in the uniform metric.
At delay zero the tube lemma controls every possible choice of normalized time. -/
theorem motionExists (h : pointRetraction A.val) : Nonempty (Motion A.val) := by
  obtain ⟨F,h0,hp,hr⟩ := h
  let X := A.val
  change ∀ t, F (X.point,t) = (X.point,t) at hp
  let q : X → C(I,I) := fun x => ⟨fun t => (F (x,t)).2, by fun_prop⟩
  have cq : Continuous q := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact F.continuous.snd
  let u : C(X,ℝ) := ⟨fun x => dist (q x) (.id I), cq.dist continuous_const⟩
  have uz (x : X) (e : u x = 0) : x = X.point := by
    have eq : q x = .id I := dist_eq_zero.mp e
    let S : Set I := {t | (F (x,t)).1 = X.point}
    have cs : IsClosed S := (closedPoint A).preimage
      (show Continuous (fun t : I => (F (x,t)).1) by fun_prop)
    have sub : Set.Ioi (0 : I) ⊆ S := by
      intro t ht
      exact (hr (x,t)).resolve_right fun E => (ne_of_gt ht)
        ((DFunLike.congr_fun eq t).symm.trans E)
    have c := closure_minimal sub cs
    rw [closure_Ioi' (show (Set.Ioi (0 : I)).Nonempty from ⟨1,show (0 : I) < 1 from (show (0 : ℝ) < 1 from zero_lt_one)⟩)] at c
    have e0 : (F (x,0)).1 = X.point := c (show (0 : I) ≤ 0 from le_rfl)
    rwa [h0] at e0
  let m := fun z : X × ℝ => (F (z.1,Set.projIcc 0 1 zero_le_one (z.2 / u z.1))).1
  have cm : Continuous m := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x,s⟩
    by_cases e : u x = 0
    · have ex := uz x e
      subst x
      rw [continuousAt_def]
      intro V hv
      obtain ⟨W,hW,o,w⟩ := mem_nhds_iff.mp hv
      have w' : X.point ∈ W := by simpa [m,hp] using w
      obtain ⟨U,T,oU,_,pU,pT,sub⟩ := generalized_tube_lemma
        (isCompact_singleton (x := X.point)) (isCompact_univ (X := I))
        (o.preimage F.continuous.fst) (by
          rintro ⟨a,b⟩ ⟨ha,_⟩
          change a = X.point at ha
          subst a
          change (F (X.point,b)).1 ∈ W
          rw [hp]; exact w')
      exact Filter.mem_of_superset ((oU.preimage continuous_fst).mem_nhds
        (show (X.point,s) ∈ Prod.fst ⁻¹' U from pU rfl))
        fun z hz => hW (sub (a := (z.1,Set.projIcc 0 1 zero_le_one (z.2 / u z.1)))
          ⟨hz,pT (Set.mem_univ _)⟩)
    · exact F.continuous.fst.continuousAt.comp (continuousAt_fst.prodMk
        (continuous_projIcc.continuousAt.comp (continuousAt_snd.div
          (u.continuous.comp continuous_fst).continuousAt e)))
  refine ⟨⟨⟨m,cm⟩,u,fun x => show 0 ≤ dist (q x) (.id I) from dist_nonneg,?_,?_,?_,?_⟩⟩
  · intro x
    change m (x,0) = x
    simp [m,h0]
  · intro s
    change m (X.point,s) = _
    simp [m,hp]; rfl
  · change dist (q X.point) (.id I) = 0
    apply dist_eq_zero.mpr
    apply ContinuousMap.ext; intro t
    change (F (X.point,t)).2 = t
    rw [hp]
  · intro x s h1 hs
    change m (x,s) = _
    by_cases e : u x = 0
    · rw [uz x e]; simp [m,hp]; rfl
    have a : 0 < u x := lt_of_le_of_ne (show 0 ≤ dist (q x) (.id I) from dist_nonneg) (Ne.symm e)
    have b := projIcc_eq_one.mpr ((one_le_div a).mpr hs)
    unfold m
    dsimp only
    rw [b]
    apply (hr (x,1)).resolve_right
    intro E
    have d : dist ((F (x,1)).2) (1 : I) ≤ u x := ContinuousMap.dist_apply_le_dist (f := q x) (g := .id I) 1
    rw [E] at d
    change dist (0 : ℝ) 1 ≤ u x at d
    norm_num at d
    exact (not_lt_of_ge d) h1

theorem paste {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T : Set X} (cs : IsClosed S) (ct : IsClosed T) (cover : ∀ x, x ∈ S ∨ x ∈ T)
    (f : X → Y) (a : ContinuousOn f S) (b : ContinuousOn f T) : Continuous f :=
  continuousOn_univ.mp ((a.union_of_isClosed b cs ct).mono fun x _ => cover x)

abbrev pt := TopCat.of Unit
def base : pt ⟶ A.val.space := TopCat.ofHom (.const _ A.val.point)

theorem baseClosed : IsClosedEmbedding (base A) := by
  refine ⟨⟨.of_subsingleton _,fun _ _ _ => Subsingleton.elim _ _⟩,?_⟩
  change IsClosed (Set.range (fun _ : Unit => A.val.point))
  rw [Set.range_const]
  exact closedPoint A

theorem baseHEP (w : pointRetraction A.val) : HEP (base A) := by
  classical
  obtain ⟨R,r0,rp,rr⟩ := w
  intro Z g h e
  let L := fun z : A.val × I => if (R z).2 = 0 then g (R z).1 else h ((),(R z).2)
  have right (z) (a : (R z).1 = A.val.point) : L z = h ((),(R z).2) := by
    unfold L
    split
    · rename_i b
      rw [a,b]; exact (e ()).symm
    · rfl
  have c : Continuous L := by
    apply paste ((closedPoint A).preimage R.continuous.fst)
      (isClosed_singleton.preimage R.continuous.snd) rr
    · exact (h.continuous.comp (continuous_const.prodMk R.continuous.snd)).continuousOn.congr right
    · apply (g.continuous.comp R.continuous.fst).continuousOn.congr
      intro z hz
      exact ite_eq_left (show (R z).2 = 0 from hz)
  refine ⟨⟨L,c⟩,fun x => ?_,fun _ t => ?_⟩
  · change L (x,0) = _
    simp [L,r0]
  · change L (A.val.point,t) = h ((),t)
    rw [right _ (by rw [rp]),rp]

abbrev K := kProd A.val.space B.val.space
def out : K A B → A.val × B.val := id
theorem cout : Continuous (out A B) := continuous_from_kification_id.{0} (A := A.val × B.val)
def axes : Set (K A B) := {p | p.1 = A.val.point ∨ p.2 = B.val.point}
theorem closedAxes : IsClosed (axes A B) :=
  ((closedPoint A).preimage (cout A B).fst).union ((closedPoint B).preimage (cout A B).snd)
abbrev W := TopCat.of (axes A B)
def incl : W A B ⟶ K A B := @TopCat.ofHom (W A B) (K A B) _ (K A B).str ⟨Subtype.val,continuous_subtype_val⟩

/-- Run both motions until the smaller delay, then use the remaining time
on the axes. On either axis the smaller delay is already zero. -/
theorem axesRetraction (F : Motion A.val) (G : Motion B.val) :
    ∃ R : C(K A B × I,K A B × I), (∀ x, R (x,0) = (x,0)) ∧
      (∀ x ∈ axes A B, ∀ t, R (x,t) = (x,t)) ∧ ∀ z, (R z).1 ∈ axes A B ∨ (R z).2 = 0 := by
  let : UCompactlyGeneratedSpace.{0} (K A B) :=
    compactlyGenerated_kification.{0} (A := A.val × B.val)
  let : UCompactlyGeneratedSpace.{0} (K A B × I) := compactlyGenerated_prod_compact I
  let d := fun p : K A B => min (F.delay p.1) (G.delay p.2)
  have dn (p) : 0 ≤ d p := le_min (F.nn _) (G.nn _)
  have cd : Continuous d := (F.delay.continuous.comp (cout A B).fst).min
    (G.delay.continuous.comp (cout A B).snd)
  let s := fun z : K A B × I => min (z.2 : ℝ) (d z.1)
  have cs : Continuous s := (continuous_subtype_val.comp continuous_snd).min (cd.comp continuous_fst)
  let R := fun z : K A B × I =>
    (((F.move (z.1.1,s z),G.move (z.1.2,s z)) : K A B),
      Set.projIcc 0 1 zero_le_one ((z.2 : ℝ) - d z.1))
  have cr : Continuous (Y := K A B × I) R := by
    have c := (cout A B).comp (continuous_fst (Y := I))
    have ck : Continuous (Y := K A B) (fun z : K A B × I => (F.move (z.1.1,s z),G.move (z.1.2,s z))) :=
      intoK.{0} (B := A.val × B.val) ((F.move.continuous.comp (c.fst.prodMk cs)).prodMk
        (G.move.continuous.comp (c.snd.prodMk cs)))
    exact ck.prodMk (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_snd).sub (cd.comp continuous_fst)))
  refine ⟨⟨R,cr⟩,?_,?_,?_⟩
  · intro p
    change R (p,0) = _
    have e : s (p,0) = 0 := min_eq_left (dn p)
    unfold R
    rw [e,F.start,G.start]
    exact Prod.ext rfl (projIcc_eq_zero.mpr (sub_nonpos.mpr (dn p)))
  · intro p h t
    have e : d p = 0 := le_antisymm (by
      rcases h with a|a
      · exact min_le_of_left_le (by rw [a,F.zero])
      · exact min_le_of_right_le (by rw [a,G.zero])) (dn p)
    change R (p,t) = _
    have l : s (p,t) = 0 := by simp [s,e,t.property.1]
    unfold R
    rw [l,F.start,G.start]
    dsimp only
    rw [e,sub_zero,Set.projIcc_val]
    rfl
  · rintro ⟨p,t⟩
    change (R (p,t)).1 ∈ axes A B ∨ (R (p,t)).2 = 0
    by_cases h : (t : ℝ) ≤ d p
    · exact .inr (projIcc_eq_zero.mpr (sub_nonpos.mpr h))
    left
    have h1 := lt_of_lt_of_le (lt_of_not_ge h) t.property.2
    have e : s (p,t) = d p := min_eq_right (le_of_not_ge h)
    rcases min_choice (F.delay p.1) (G.delay p.2) with a|a
    · exact .inl (F.hit _ _ (a ▸ h1 : F.delay p.1 < 1) (e.trans a).ge)
    · exact .inr (G.hit _ _ (a ▸ h1 : G.delay p.2 < 1) (e.trans a).ge)

theorem axesHEP (a : pointRetraction A.val) (b : pointRetraction B.val) : HEP (incl A B) := by
  classical
  obtain ⟨F⟩ := motionExists A a
  obtain ⟨G⟩ := motionExists B b
  obtain ⟨R,r0,rp,rr⟩ := axesRetraction A B F G
  intro Z g h e
  let L := fun z : K A B × I => if u : (R z).1 ∈ axes A B then
    h (⟨(R z).1,u⟩,(R z).2) else g (R z).1
  have bot (z) (v : (R z).2 = 0) : L z = g (R z).1 := by
    unfold L
    split
    · rename_i u
      rw [v]
      exact e ⟨_,u⟩
    · rfl
  have c : Continuous L := by
    apply paste ((closedAxes A B).preimage R.continuous.fst)
      (isClosed_singleton.preimage R.continuous.snd) rr
    · rw [continuousOn_iff_continuous_domRestrict]
      let S := (fun z => (R z).1) ⁻¹' axes A B
      let u : S → W A B := fun z => ⟨(R z.val).1,z.property⟩
      have cu : Continuous u :=
        (R.continuous.fst.comp continuous_subtype_val).subtype_mk _
      apply (h.continuous.comp (cu.prodMk (R.continuous.snd.comp continuous_subtype_val))).congr
      intro z
      change h (u z,(R z.val).2) = L z.val
      unfold L
      rw [dite_eq_left (show (R z.val).1 ∈ axes A B from z.property)]
    · exact (g.continuous.comp R.continuous.fst).continuousOn.congr bot
  refine ⟨⟨L,c⟩,fun x => ?_,fun x t => ?_⟩
  · change L (x,0) = _
    rw [bot _ (by rw [r0]),r0]
  · change L (x.val,t) = _
    simp [L,rp _ x.property,x.property]

def left : A.val.space ⟶ W A B := by
  let := A.property.1
  have c : Continuous (Y := K A B) (fun x : A.val => (x,B.val.point)) :=
    intoK.{0} (B := A.val × B.val) (continuous_id.prodMk continuous_const)
  exact TopCat.ofHom ⟨fun x => ⟨(x,B.val.point),.inr rfl⟩,c.subtype_mk _⟩

def right : B.val.space ⟶ W A B := by
  let := B.property.1
  have c : Continuous (Y := K A B) (fun y : B.val => (A.val.point,y)) :=
    intoK.{0} (B := A.val × B.val) (continuous_const.prodMk continuous_id)
  exact TopCat.ofHom ⟨fun y => ⟨(A.val.point,y),.inl rfl⟩,c.subtype_mk _⟩

theorem pointWeak : HPi.Spec.weakEquivalence (𝟙 pt : pt ⟶ pt).hom :=
  P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl Unit)

theorem pushOfDesc {U X Y P : TopCat.{0}} {i : U ⟶ X} {j : U ⟶ Y}
    {l : X ⟶ P} {r : Y ⟶ P} (e : i ≫ l = j ≫ r)
    (d : ∀ (Z : TopCat.{0}) (a : X ⟶ Z) (b : Y ⟶ Z), i ≫ a = j ≫ b →
      ∃ m : P ⟶ Z, l ≫ m = a ∧ r ≫ m = b)
    (c : ∀ p : P, p ∈ Set.range l ∨ p ∈ Set.range r) : IsPushout i j l r := by
  have h (s : PushoutCocone i j) := d s.pt s.inl s.inr s.condition
  choose m hl hr using h
  refine ⟨⟨e⟩,⟨PushoutCocone.IsColimit.mk e m hl hr ?_⟩⟩
  intro s n a b
  ext p
  rcases c p with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact ConcreteCategory.congr_hom (a.trans (hl s).symm) x
  · exact ConcreteCategory.congr_hom (b.trans (hr s).symm) y

theorem wedgePush : IsPushout (base A) (base B) (left A B) (right A B) := by
  classical
  refine pushOfDesc (by ext; rfl) ?_ ?_
  · intro Z a b e
    have eq : a A.val.point = b B.val.point := ConcreteCategory.congr_hom e ()
    let m := fun p : W A B => if p.val.2 = B.val.point then a p.val.1 else b p.val.2
    have mr (p : W A B) (hp : p.val.1 = A.val.point) : m p = b p.val.2 := by
      unfold m
      split
      · rename_i h; rw [h,hp,eq]
      · rfl
    have cm : Continuous m := by
      have c := (cout A B).comp (continuous_subtype_val (p := fun x => x ∈ axes A B))
      apply paste ((closedPoint A).preimage c.fst) ((closedPoint B).preimage c.snd) (fun p => p.property)
      · exact (b.hom.continuous.comp c.snd).continuousOn.congr mr
      · apply (a.hom.continuous.comp c.fst).continuousOn.congr
        intro p hp
        exact ite_eq_left (show p.val.2 = B.val.point from hp)
    refine ⟨TopCat.ofHom ⟨m,cm⟩,?_,?_⟩
    · ext x
      change (if B.val.point = B.val.point then a x else b B.val.point) = _
      simp
    · ext y
      exact mr (right A B y) rfl
  · rintro ⟨⟨x,y⟩,h⟩
    change x = A.val.point ∨ y = B.val.point at h
    rcases h with rfl|rfl
    · exact .inr ⟨y,rfl⟩
    · exact .inl ⟨x,rfl⟩

abbrev S := (smash A.val B.val).space
def collapse : K A B ⟶ S A B :=
  @TopCat.ofHom (K A B) (S A B) _ _ ⟨Quot.mk _,continuous_quot_mk⟩
def trivialMap : W A B ⟶ pt := TopCat.ofHom (.const _ ())
def pole : pt ⟶ S A B := @TopCat.ofHom pt (S A B) _ _ ⟨fun _ => (smash A.val B.val).point,continuous_const⟩

theorem smashPush : IsPushout (incl A B) (trivialMap A B) (collapse A B) (pole A B) := by
  refine pushOfDesc ?_ ?_ ?_
  · ext p
    exact smashBase (X := A.val) (A := B.val) (x := p.val.1) (a := p.val.2) p.property
  · intro Z a b e
    have eq (p : K A B) (h : p ∈ axes A B) : a p = b () := ConcreteCategory.congr_hom e ⟨p,h⟩
    let m : S A B → Z := Quot.lift (fun p : K A B => a p)
      (fun p q h => (eq p h.1).trans (eq q h.2).symm)
    have c : Continuous m := by
      have q : IsQuotientMap (collapse A B) := @isQuotientMap_quot_mk (K A B) (K A B).str _
      exact q.continuous_iff.mpr a.hom.continuous
    refine ⟨@TopCat.ofHom (S A B) Z _ _ ⟨m,c⟩,by ext; rfl,?_⟩
    ext x
    exact eq (A.val.point,B.val.point) (.inl rfl)
  · intro p
    exact .inl (Quot.exists_rep p)

/-- Glue along the point to compare wedges, then along the axes to compare smashes. -/
theorem smashWeak : smashStatement := by
  intro A B C D f g h eq a b c d hf hg
  let x : A.val.space ⟶ B.val.space := TopCat.ofHom f.hom
  let y : C.val.space ⟶ D.val.space := TopCat.ofHom g.hom
  let p : K A C ⟶ K B D := kProdMap x y
  have wp : HPi.Spec.weakEquivalence p.hom :=
    (hp p).mpr (kProdMap_weakEquivalence x y ((hp x).mp hf) ((hp y).mp hg))
  have sends (z : W A C) : p z.val ∈ axes B D := by
    change f.hom z.val.1 = B.val.point ∨ g.hom z.val.2 = D.val.point
    rcases z.property with e|e
    · left; rw [e,f.point_eq]
    · right; rw [e,g.point_eq]
  let w : W A C ⟶ W B D := TopCat.ofHom
    ⟨fun z => ⟨p z.val,sends z⟩,(p.hom.continuous.comp (incl A C).hom.continuous).subtype_mk _⟩
  have ww : HPi.Spec.weakEquivalence w.hom := by
    refine pushoutWeak (wedgePush A C) (wedgePush B D)
      (baseClosed A) (baseHEP A a) (baseClosed B) (baseHEP B b)
      (𝟙 pt) x y w ?_ ?_ ?_ ?_ pointWeak hf hg
    · ext; exact f.point_eq
    · ext; exact g.point_eq
    · apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro u
      exact Subtype.ext (Prod.ext rfl g.point_eq)
    · apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro v
      exact Subtype.ext (Prod.ext f.point_eq rfl)
  let q : S A C ⟶ S B D := @TopCat.ofHom (S A C) (S B D) _ _ h.hom
  refine pushoutWeak (smashPush A C) (smashPush B D)
    (closedAxes A C).isClosedEmbedding_subtypeVal (axesHEP A C a c)
    (closedAxes B D).isClosedEmbedding_subtypeVal (axesHEP B D b d)
    w p (𝟙 pt) q ?_ ?_ ?_ ?_ ww wp pointWeak
  · ext; rfl
  · ext
  · ext z; exact eq z.1 z.2
  · ext; exact h.point_eq

end IndexGeometry.TOP05.ThomGluing
