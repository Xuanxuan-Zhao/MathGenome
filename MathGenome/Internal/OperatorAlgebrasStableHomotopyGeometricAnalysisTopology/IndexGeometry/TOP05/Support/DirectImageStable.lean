import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImageStable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DirectImageProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Support
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_9

noncomputable section
open scoped OnePoint unitInterval
open IndexGeometry.GEO12 Topology
namespace IndexGeometry.TOP05.DirectImageStable
open IndexNormalSpec DirectImageSpec ThomIsoSpec ProductSpec GluingSpec
open Products ProductOperator DirectImageProducts Gluing
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma compare_unique (P : Pair.{0}) (n : ℕ) (a b : D P n ≃ K (cube P n))
    (ha : Comparison P n a) (hb : Comparison P n b) : a = b := by
  obtain ⟨_,d,p,hd,hx,hp,ha⟩ := ha
  obtain ⟨_,e,q,he,hy,hq,hb⟩ := hb
  have de : d = e := by
    apply Homeomorph.ext
    intro x
    rcases (spaceModel (cube P n)).onto x with rfl|⟨⟨v,y⟩,rfl⟩
    · exact hd.trans he.symm
    exact (hx v y).trans (hy v y).symm
  subst e
  let := compactPair (cube P n).closed
  let := hausdorffPair (cube P n).closed
  let := d.compactSpace
  let := d.t2Space
  have pq := (BundleGroup.pull (⟨d,d.continuous⟩ : C(space (cube P n), BundleKSpec.suspended n (space P)))).unique hp hq
  subst q
  apply Equiv.ext
  intro x
  obtain ⟨t,ht⟩ : ∃ t, a x = RelativeKSpec.mk t := by
    generalize a x = z
    obtain ⟨t⟩ := z
    exact ⟨t,rfl⟩
  exact ht.trans ((hb x t).mpr ((ha x t).mp ht)).symm

lemma ops (B : Theory) : B.e = compareK ∧ B.r = pullback ∧ B.m = multiply := by
  refine ⟨funext fun P => funext fun n =>
    compare_unique P n _ _ (B.graded.comparison P n) (comparison P n),?_,?_⟩
  · funext P Q f h x
    obtain ⟨a⟩ := x
    exact (B.laws.pull P Q f h a _).mpr ((pullback_iff P Q f h a _).mp rfl)
  · funext P Q x y
    obtain ⟨a⟩ := x
    obtain ⟨b⟩ := y
    obtain ⟨_,_,s,i⟩ := B.laws.extension P a
    obtain ⟨_,_,t,j⟩ := B.laws.extension Q b
    obtain ⟨⟨w⟩,m⟩ := B.laws.computes P Q a b s t i j
    exact (m w).trans (multiply_computes P Q a b s t i j w).symm

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

def interiorEquiv (P : Pair.{0}) (j : Y → P.space) (hj : IsOpenEmbedding j)
    (hr : Set.range j = P.subᶜ) : Y ≃ₜ Inside P :=
  hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)

open DirectImageTubes (splitC)
set_option synthInstance.maxHeartbeats 120000 in
def complexCoords (r : ℕ) : Ambient r ≃ₜ (trivial r).Total where
  toFun y := (trivial r).point () ((splitC r).symm y)
  invFun p := splitC r ((trivial r).vector p)
  left_inv y := (splitC r).apply_symm_apply y
  right_inv p := by
    change (trivial r).point () ((splitC r).symm (splitC r ((trivial r).vector p))) = p
    rw [LinearEquiv.symm_apply_apply]
    exact Transport.point_vector _ _
  continuous_toFun := (BundleGroup.trivialGood r (fun _ => ()) continuous_const _).mpr
    (splitC r).symm.toContinuousLinearEquiv.continuous
  continuous_invFun := (splitC r).toContinuousLinearEquiv.continuous.comp
    ((BundleGroup.trivialGood r _ (Transport.proj_cont (trivial r)) _).mp (Transport.taut _))

lemma disk_coords {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    (A : Data P E g) :
    ∃ d : E.Total ≃ₜ Inside (spherePair A), ∀ v,
      (d v).val.val = KoszulSpec.scale E (1 + Real.sqrt (Thom.normSq E g v))⁻¹ v := by
  have eq (v : E.Total) : SupportSpec.radius E g v = Real.sqrt (Thom.normSq E g v) := by
    obtain ⟨n,⟨⟨x,h⟩,w⟩⟩ := v
    subst n
    rfl
  let e : SupportSpec.Disk E g ≃ₜ Thom.Disk E g :=
    Homeomorph.setCongr (by ext x; exact (eq x ▸ Real.sqrt_le_one : SupportSpec.radius E g x ≤ 1 ↔ _))
  obtain ⟨j,hj,hr,hv⟩ := Support.radial g
  have he : Set.range (e ∘ j) = (spherePair A).subᶜ := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [Set.range_comp,hr,e.injective.mem_set_image]
    change (¬SupportSpec.radius E g y.val = 1) ↔ ¬Thom.normSq E g y.val = 1
    rw [eq,Real.sqrt_eq_one]
  refine ⟨interiorEquiv (spherePair A) _ (e.isOpenEmbedding.comp hj) he,fun v => ?_⟩
  rw [← eq]
  exact hv v

def insideProd (P Q : Pair.{0}) : Inside P × Inside Q ≃ₜ Inside (prod P Q) where
  toFun p := ⟨(p.1.val,p.2.val),fun h => h.elim p.1.property p.2.property⟩
  invFun p := (⟨p.val.1,fun h => p.property (.inl h)⟩,⟨p.val.2,fun h => p.property (.inr h)⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def ambientEquiv (n : ℕ) : Ambient n ≃ₜ Inside (infinityPair n) :=
  interiorEquiv _ OnePoint.some OnePoint.isOpenEmbedding_coe OnePoint.compl_infty.symm

variable [LocallyCompactSpace Y] [T2Space Y]
open BundleKSpec (ofBundle)
lemma readAmbient (n : ℕ) : ∃ b, Reads (infinityPair n)
    (fun x : Ambient n => (↑x : OnePoint (Ambient n))) b := by
  let P := infinityPair n
  let := compactPair P.closed
  let := hausdorffPair P.closed
  obtain ⟨d,b,_,hd,hj,hb,_⟩ := Support.pair P.sub P.closed
    (OnePoint.some : Ambient n → _) OnePoint.isOpenEmbedding_coe OnePoint.compl_infty.symm
  let f : C(space P,OnePoint (Ambient n)) := ⟨d,d.continuous⟩
  refine ⟨b,d,pb f,hd,hj,pb_of f,fun x => ?_⟩
  obtain ⟨E,r,h⟩ := @BundleGroup.normal P.space P.top P.haus P.compact x.val
  refine (hb x E (.trivial ℂ _ r) h).trans ?_
  rw [h,map_sub,pb_of,pb_of]
  rfl

lemma extendHomeo (P : Pair.{0}) (k : Inside P ≃ₜ Y) :
    ∃ a, ExtendsByZero P k a := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  let j : Y → P.space := Subtype.val ∘ k.symm
  have hj : IsOpenEmbedding j :=
    P.closed.isOpen_compl.isOpenEmbedding_subtypeVal.comp k.symm.isOpenEmbedding
  have hr : Set.range j = P.subᶜ := by
    rw [show j = Subtype.val ∘ k.symm from rfl,Set.range_comp,k.symm.surjective.range_eq,
      Set.image_univ,Subtype.range_val]
    rfl
  obtain ⟨d,hd,h⟩ := Support.pairHomeo P.closed _ hj hr
  let f : C(OnePoint Y,space P) := ⟨d.symm,d.symm.continuous⟩
  have hf : f ∞ = (space P).point := d.symm_apply_eq.mpr hd.symm
  refine ⟨Support.restrict f (pb f) (pb_of f) ∞ _ hf,f,pb f,?_,?_,pb_of f,fun _ => rfl⟩
  · intro u
    apply d.symm_apply_eq.mpr
    simpa only [j,Function.comp_apply,k.symm_apply_apply] using (h (k u)).symm
  · intro x hx
    rcases x with _|y
    · exact hf
    exact False.elim (hx ⟨k.symm y,congrArg OnePoint.some (k.apply_symm_apply y)⟩)

lemma baseSub (P : Pair.{0}) : Set.MapsTo (Products.base P) P.sub (cube P 0).sub :=
  fun _ h => Or.inr h

lemma coord_zero (P : Pair.{0}) (x : R P) :
    res P (cube P 0) (Products.base P) (baseSub P) (coordK P 0 x) = x := by
  let Q := cube P 0
  obtain ⟨_,h,p,hp,eq,ph,graph⟩ := comparison P 0
  let f : C(space Q,space P) := ⟨h,h.continuous⟩
  have t : (coordK P 0 x).val = pb f x.val := by
    rw [show pb f = p from (BundleGroup.pull f).unique (pb_of f) ph]
    obtain ⟨a,ha⟩ : ∃ a, compareK P 0 x = RelativeKSpec.mk a := by
      obtain ⟨a⟩ := compareK P 0 x
      exact ⟨a,rfl⟩
    obtain ⟨G,r,d,v⟩ := (graph x a).mp ha
    change (idx Q (compareK P 0 x)).val = _
    rw [ha,Classification.value (idx_graph Q a) d]
    exact v.symm
  let g : C(space P,space Q) := ⟨h.symm,h.symm.continuous⟩
  apply Subtype.ext
  rw [res_val P Q _ _ g (fun y => h.eq_symm_apply.mpr (eq 0 y))
    (h.eq_symm_apply.mpr hp),t,pb_comp,
    show f.comp g = ContinuousMap.id _ from ContinuousMap.ext h.apply_symm_apply,pb_id]

lemma act_zero (B : Theory) (P Q W : Pair.{0}) f l z (x : R P) :
    act B.e B.r B.m P Q W f l z 0 x =
    res W (prod P Q) f l (boxK P Q x (idx Q z)) := by
  rw [(ops B).1,(ops B).2.1,(ops B).2.2]
  have e : coordK W 0 (act compareK pullback multiply P Q W f l z 0 x) =
      res (cube W 0) (prod (cube P 0) Q)
        ⟨fun p => ((p.1,(f p.2).1),(f p.2).2),
          (continuous_fst.prodMk (f.continuous.comp continuous_snd).fst).prodMk
            (f.continuous.comp continuous_snd).snd⟩
        (by
          rintro p (i|i)
          · exact Or.inl (Or.inl i)
          · exact or_assoc.mpr (Or.inr (l i)))
        (boxK _ _ (coordK P 0 x) (idx Q z)) := by
    simp only [act,coordK,AddEquiv.coe_mk,Equiv.trans_apply,boxK_idx,res_idx]
    exact congrArg (idx (cube W 0)) ((compareK W 0).apply_symm_apply _)
  refine (coord_zero W _).symm.trans ?_
  rw [e,res_comp]
  conv_rhs =>
    rw [← coord_zero P x,← res_id Q (idx Q z),boxK_nat,res_comp]
  exact res_eq _ _ (fun _ => rfl) _

/-- Extension along an open subset commutes with the external product.
The same class on the quotient pair restricts to both products. -/
lemma box_extend {P Q : Pair.{0}} {n : ℕ}
    {k : Inside P → Ambient n} {a : KU P 0 →+ Kc (Ambient n)}
    (ha : ExtendsByZero P k a)
    {b : Kc (Ambient n) ≃+ KU (infinityPair n) 0}
    (hb : Reads (infinityPair n) (fun x : Ambient n => (↑x : OnePoint (Ambient n))) b)
    (j : Inside (prod (infinityPair n) Q) ≃ₜ Y)
    {c : KU (prod (infinityPair n) Q) 0 →+ Kc Y}
    (hc : ExtendsByZero _ j c)
    {l : Inside (prod P Q) → Y} {d : KU (prod P Q) 0 →+ Kc Y}
    (hd : ExtendsByZero _ l d)
    (hl : ∀ u v, l (insideProd P Q (u,v)) =
      j (insideProd (infinityPair n) Q (ambientEquiv n (k u),v)))
    (x : R P) (y : R Q) :
    c (boxK (infinityPair n) Q (b (a x)) y) = d (boxK P Q x y) := by
  let U := infinityPair n
  let V := PeriodicTheory.pt (space P)
  obtain ⟨f,p,hf,off,hp,ha⟩ := ha
  obtain ⟨e,q,he,he',hq,hb⟩ := hb
  have fi : f ∞ = (space P).point := off _ (by simp)
  have fs : Set.MapsTo f U.sub V.sub := by
    intro t ht
    change t = ∞ at ht
    exact ht.symm ▸ fi
  let z := PeriodicTheory.single (space P) x
  have br : b (a x) = res U V f fs z := by
    let m : C(space U,OnePoint (Ambient n)) := ⟨e,e.continuous⟩
    let t := (collapse V.sub V.closed).comp (f.comp m)
    have em (u : U.space) : m (collapse U.sub U.closed u) = u := by
      change OnePoint (Ambient n) at u
      rcases u with _|w
      · exact (congrArg m ((spaceModel U).base _ (show (∞ : OnePoint (Ambient n)) ∈ U.sub from rfl))).trans he
      exact he' w
    have ht : (space V).point = t (space U).point := by
      apply Eq.symm
      apply (spaceModel V).base
      exact fs he
    have ht' (u : U.space) : collapse V.sub V.closed (f u) = t (collapse U.sub U.closed u) :=
      congrArg (fun w => collapse V.sub V.closed (f w)) (em u).symm
    apply Subtype.ext
    rw [hb,ha,res_val U V f fs t ht']
    · have hq' : q = pb m := (BundleGroup.pull m).unique hq (pb_of _)
      have hp' : p = pb f := (BundleGroup.pull f).unique hp (pb_of _)
      rw [hq',hp',pb_comp,← PeriodicTheory.single_val (space P) x]
      exact pb_comp _ _ _
    exact ht
  obtain ⟨g,s,hg,sg,hs,hc⟩ := hc
  obtain ⟨h,t,hh,sh,ht,hd⟩ := hd
  let F := f.prodMap (ContinuousMap.id Q.space)
  let G := (ThomIso.Line.collapsePair P).prodMap (ContinuousMap.id Q.space)
  have hF : Set.MapsTo F (prod U Q).sub (prod V Q).sub :=
    fun _ i => Or.imp (fun a => fs a) id i
  have hG : Set.MapsTo G (prod P Q).sub (prod V Q).sub :=
    fun _ i => Or.imp (fun a => ThomIso.Line.collapseSub P a) id i
  obtain ⟨u,hu,_⟩ := PeriodicTheory.pairMaps (prod U Q) (prod V Q) F hF
  obtain ⟨v,hv,_⟩ := PeriodicTheory.pairMaps (prod P Q) (prod V Q) G hG
  have eq : u.hom.comp g = v.hom.comp h := by
    apply ContinuousMap.ext
    intro w
    by_cases hw : w ∈ Set.range (fun a => (↑(l a) : OnePoint Y))
    · obtain ⟨a,rfl⟩ := hw
      obtain ⟨⟨a,b⟩,rfl⟩ := (insideProd P Q).surjective a
      let i := insideProd P Q (a,b)
      let o := insideProd U Q (ambientEquiv n (k a),b)
      have eg := (congrArg g (congrArg OnePoint.some (hl a b))).trans (hg o)
      refine ((congrArg u.hom eg).trans (hu o.val)).trans (Eq.trans ?_ ((congrArg v.hom (hh i)).trans (hv i.val)).symm)
      exact congrArg (fun t => collapse (prod V Q).sub (prod V Q).closed (t,b.val)) (hf a)
    rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,sh w hw,v.point_eq]
    rcases w with _|w
    · exact (congrArg u.hom (sg ∞ (by simp))).trans u.point_eq
    obtain ⟨a,rfl⟩ := j.surjective w
    obtain ⟨⟨a,b⟩,rfl⟩ := (insideProd U Q).surjective a
    obtain ⟨w,rfl⟩ := (ambientEquiv n).surjective a
    let a := insideProd U Q (ambientEquiv n w,b)
    refine (congrArg u.hom (hg a)).trans ((hu a.val).trans ?_)
    apply (spaceModel (prod V Q)).base
    left
    apply off
    rintro ⟨a,ha⟩
    have e' : k a = w := OnePoint.coe_injective ha
    exact hw ⟨insideProd P Q (a,b),congrArg OnePoint.some ((hl a b).trans (by rw [e']))⟩
  have leftEq := boxK_nat U Q V Q f fs (ContinuousMap.id _) (fun _ h => h) z y
  have rightEq := boxK_nat P Q V Q (ThomIso.Line.collapsePair P)
    (ThomIso.Line.collapseSub P) (ContinuousMap.id _) (fun _ h => h) z y
  rw [res_id] at leftEq rightEq
  rw [show res P V (ThomIso.Line.collapsePair P) (ThomIso.Line.collapseSub P) z = x from ThomIso.Line.single_res P x] at rightEq
  apply Subtype.ext
  rw [br,leftEq,rightEq,hc,hd,res_val (prod U Q) (prod V Q) F hF u.hom (fun a => (hu a).symm) u.point_eq.symm,
    res_val (prod P Q) (prod V Q) G hG v.hom (fun a => (hv a).symm) v.point_eq.symm,
    show s = pb g from (BundleGroup.pull g).unique hs (pb_of _),
    show t = pb h from (BundleGroup.pull h).unique ht (pb_of _),pb_comp,pb_comp,eq]

lemma pull_zero (B : Theory) (P Q : Pair.{0}) f h (x : R Q) :
    Products.pull B.e B.r P Q 0 f h x = res P Q f h x := by
  rw [(ops B).1,(ops B).2.1]
  refine (coord_zero P _).symm.trans ?_
  rw [pr_eq,res_comp]
  conv_rhs =>
    rw [← coord_zero Q x,res_comp]
  exact res_eq _ _ (fun _ => rfl) _

lemma extend_res {P Q : Pair.{0}} (f : C(P.space,Q.space)) (fs : Set.MapsTo f P.sub Q.sub)
    {k : Inside P → Y} {a : KU P 0 →+ Kc Y} (ha : ExtendsByZero P k a)
    {l : Inside Q → Y} {b : KU Q 0 →+ Kc Y} (hb : ExtendsByZero Q l b)
    (hk : ∀ x : Inside P, ∃ y : Inside Q, f x.val = y.val ∧ k x = l y)
    (hr : Set.range l ⊆ Set.range k) (x : R Q) :
    a (res P Q f fs x) = b x := by
  obtain ⟨g,s,hg,sg,hs,ha⟩ := ha
  obtain ⟨h,t,hh,sh,ht,hb⟩ := hb
  obtain ⟨u,hu,_⟩ := PeriodicTheory.pairMaps P Q f fs
  have eq : u.hom.comp g = h := by
    apply ContinuousMap.ext
    intro w
    rw [ContinuousMap.comp_apply]
    by_cases hw : w ∈ Set.range (fun a => (↑(k a) : OnePoint Y))
    · obtain ⟨z,rfl⟩ := hw
      obtain ⟨y,hy,hz⟩ := hk z
      rw [hg,hu,hy]
      exact (hh y).symm.trans (congrArg h (congrArg OnePoint.some hz.symm))
    rw [sg w hw,u.point_eq]
    symm
    apply sh
    rintro ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := hr ⟨y,rfl⟩
    exact hw ⟨z,congrArg OnePoint.some hz⟩
  apply Subtype.ext
  rw [ha,hb,res_val P Q f fs u.hom (fun a => (hu a).symm) u.point_eq.symm,
    show s = pb g from (BundleGroup.pull g).unique hs (pb_of _),
    show t = pb h from (BundleGroup.pull h).unique ht (pb_of _),pb_comp,eq]
/-- One Bott operator works for every choice of the theory. It also
computes the product after extension from any compact pair. -/
theorem bott (n r : ℕ) :
    ∃ (g : (trivial r).Metric) (A : Data pt (trivial r) g)
      (w : Ambient r ≃ₜ Inside (spherePair A)) (a : Kc (Ambient n) →+ Kc (Ambient (n+r))),
      (∀ y, (w y).val.val = KoszulSpec.scale (trivial r)
        (1 + Real.sqrt (Thom.normSq (trivial r) g (complexCoords r y)))⁻¹ (complexCoords r y)) ∧
      (∀ B, BottProduct B n r a) ∧
      ∀ (P : Pair.{0}) (k : Inside P → Ambient n) p, ExtendsByZero P k p →
        ∀ (l : Inside (prod P (spherePair A)) → Ambient (n+r)) q,
        ExtendsByZero _ l q →
        (∀ u y, l (insideProd P (spherePair A) (u,w y)) = blocks (k u) y) →
        ∀ x, a (p x) = q (boxK P (spherePair A) x
          (idx (spherePair A) (RelativeKSpec.mk A.model.rep))) := by
  obtain ⟨g⟩ := ThomIso.metrics pt (trivial r)
  let A := ThomIso.data pt (trivial r) g
  obtain ⟨d,hd⟩ := disk_coords A
  let P := infinityPair n
  let Q := spherePair A
  let e := (ambientEquiv n).prodCongr ((complexCoords r).trans d)
  let k := ((insideProd P Q).symm.trans e.symm).trans (unpackBlocks n r).symm.toHomeomorph
  obtain ⟨b,hb⟩ := readAmbient n
  obtain ⟨c,hc⟩ := extendHomeo (prod P Q) k
  let z := RelativeKSpec.mk A.model.rep
  let a : KU P 0 →+ KU (prod P Q) 0 := AddMonoidHom.mk'
    (act compareK pullback multiply P Q (prod P Q) (ContinuousMap.id _) (fun _ h => h) z 0)
    (ThomIso.additive concreteLaws ThomIso.functorial comparison _ _ _ _ _ _ _)
  refine ⟨g,A,(complexCoords r).trans d,c.comp (a.comp b.toAddMonoidHom),
    fun y => hd _,(fun B =>
    ⟨g,A,b,k,c,hb,k.isOpenEmbedding,?_,hc,?_⟩),?_⟩
  · intro x y
    refine ⟨insideProd P Q (e (x,y)),rfl,hd (complexCoords r y),?_⟩
    change (unpackBlocks n r).symm (e.symm ((insideProd P Q).symm (insideProd P Q (e (x,y))))) = _
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,blocks_eq]
  · intro x
    rw [(ops B).1,(ops B).2.1,(ops B).2.2]
    rfl


  · intro U j p hp l q hq hl x
    have hk (u v) : l (insideProd U Q (u,v)) = k (insideProd P Q (ambientEquiv n (j u),v)) := by
      obtain ⟨y,rfl⟩ := ((complexCoords r).trans d).surjective v
      rw [hl]
      change _ = (unpackBlocks n r).symm (e.symm ((insideProd P Q).symm (insideProd P Q (e (j u,y)))))
      rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,blocks_eq]
    obtain ⟨t,E,R,m,ht,hm,hg,hi,hn,hd',ha⟩ := ThomIso.complexThom.2
    let B : Theory := ⟨t,E,R,m,ht,hm,hg,hi,hn,hd',ha⟩
    have h := act_zero B P Q (prod P Q) (ContinuousMap.id _) (fun _ i => i) z (b (p x))
    rw [(ops B).1,(ops B).2.1,(ops B).2.2,res_id] at h
    exact (congrArg c h).trans (box_extend hp hb k hc hq hk x (idx Q z))

section
open KoszulSpec
variable {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
  {r : ℕ} {m : (trivial r).Metric}
abbrev toPt (P : Pair.{0}) : C(P.space,DirectImageSpec.pt.space) :=
  ContinuousMap.const _ ()
abbrev extra (P : Pair.{0}) (r : ℕ) := (trivial r).pullback (toPt P)
abbrev extraMetric (P : Pair.{0}) {r : ℕ} (m : (trivial r).Metric) :=
  Thom.pullbackMetric (trivial r) m (toPt P)

variable (A : Data P E g) (D : Data DirectImageSpec.pt (trivial r) m)
  (H : Data P (extra P r) (extraMetric P m))
  {k : (E.sum (extra P r)).Metric} (J : Data P (E.sum (extra P r)) k)

lemma iteration_product (B : Theory) (hk : orthogonal E g (extra P r) (extraMetric P m) k) :
    ∃ (c : CompactSpace (ProductDisk E g (extra P r) (extraMetric P m)))
      (d : ProductDisk E g (extra P r) (extraMetric P m) ≃ₜ Thom.Disk (E.sum (extra P r)) k)
      (p : C((spherePair H).space,(spherePair D).space)),
      (∀ u, (p u).val = (trivial r).point () ((extra P r).vector u.val)) ∧
      (∀ u, (d u).val = Koszul.toEuclid g (extraMetric P m) k
        (combined E g (extra P r) (extraMetric P m) u)) ∧
      (∀ u, u ∈ (both A H c).sub ↔ d u ∈ (relative J).sub) ∧
      ∃ (a : Set.MapsTo d (both A H c).sub (relative J).sub)
        (b : Set.MapsTo (fun u : (both A H c).space => (u.val.1,p u.val.2))
          (both A H c).sub (prod (relative A) (spherePair D)).sub),
        ∀ x, res (both A H c) (relative J) ⟨d,d.continuous⟩ a (thom J B.e B.r B.m 0 x) =
          res (both A H c) (prod (relative A) (spherePair D))
            ⟨fun u => (u.val.1,p u.val.2),continuous_subtype_val.fst.prodMk
              (p.continuous.comp continuous_subtype_val.snd)⟩ b
            (boxK (relative A) (spherePair D) (thom A B.e B.r B.m 0 x) (idx (spherePair D) (RelativeKSpec.mk D.model.rep))) := by
  obtain ⟨p,hp,s,hs⟩ := ThomIso.pullClass H D (toPt P) (ThomIso.projection (P := P) (Q := DirectImageSpec.pt) (toPt P) (trivial r))
    (fun _ => Function.bijective_id) (fun _ _ _ => rfl)
  obtain ⟨c,d,hd,hb,a,ha⟩ := B.iteration hk A H J
  refine ⟨c,d,p,hp,?_,hb,a,fun _ h => Or.imp id (fun t => s t) h,?_⟩
  · intro u
    rw [hd,Koszul.toEuclid,Koszul.maximum,Koszul.split_combined]
  · intro x
    have e := ha 0 x
    rw [act_zero] at e
    refine (pull_zero B (both A H c) (relative J) ⟨d,d.continuous⟩ a (thom J B.e B.r B.m 0 x)).symm.trans (e.symm.trans ?_)
    rw [hs,← res_idx]
    have t := boxK_nat (relative A) (spherePair H) (relative A) (spherePair D)
      (ContinuousMap.id _) (fun _ i => i) p s (thom A B.e B.r B.m 0 x)
      (idx (spherePair D) (RelativeKSpec.mk D.model.rep))
    rw [res_id] at t
    rw [t,res_comp]
    rfl
end

lemma reads_unique (P : Pair.{0}) (j : Y → P.space) (hj : Set.range j = P.subᶜ)
    {a b : Kc Y ≃+ KU P 0} (ha : Reads P j a) (hb : Reads P j b) : a = b := by
  obtain ⟨d,p,dp,dj,hp,ha⟩ := ha
  obtain ⟨e,q,ep,ej,hq,hb⟩ := hb
  have de : d = e := by
    apply Homeomorph.ext
    intro z
    rcases PeriodicTheory.cover P z with rfl|⟨x,hx,rfl⟩
    · exact dp.trans ep.symm
    rw [← hj] at hx
    obtain ⟨y,rfl⟩ := hx
    exact (dj y).trans (ej y).symm
  subst e
  have pq := (BundleGroup.pull (⟨d,d.continuous⟩ : C(space P,OnePoint Y))).unique hp hq
  subst q
  exact AddEquiv.ext fun x => Subtype.ext ((ha x).trans (hb x).symm)

lemma extend_open (P : Pair.{0}) (k : Inside P → Y) (hk : IsOpenEmbedding k) :
    ∃ a, ExtendsByZero P k a := by
  have hj : IsOpenEmbedding (Subtype.val : Inside P → P.space) :=
    P.closed.isOpen_compl.isOpenEmbedding_subtypeVal
  let : LocallyCompactSpace (Inside P) := hj.locallyCompactSpace
  obtain ⟨a,c,p,hc,sc,hp,ha⟩ := extendHomeo P (Homeomorph.refl (Inside P))
  obtain ⟨d,q,b,hd,sd,hq,hb⟩ := Support.extension k hk
  refine ⟨b.comp a,c.comp d,q.comp p,?_,?_,BundleGroup.composition d c q p hq hp,?_⟩
  · intro u
    rw [ContinuousMap.comp_apply,hd]
    exact hc u
  · intro y hy
    rw [ContinuousMap.comp_apply,sd y hy]
    exact sc ∞ (by simp)
  · intro x
    rw [AddMonoidHom.comp_apply,hb,ha,AddMonoidHom.comp_apply]

def productMap {n r : ℕ} {P Q : Pair.{0}} (k : Inside P → Ambient n)
    (w : Ambient r ≃ₜ Inside Q) : Inside (prod P Q) → Ambient (n+r) :=
  (unpackBlocks n r).symm ∘ Prod.map k w.symm ∘ (insideProd P Q).symm

lemma product_open {n r : ℕ} {P Q : Pair.{0}} {k : Inside P → Ambient n}
    (hk : IsOpenEmbedding k) (w : Ambient r ≃ₜ Inside Q) :
    IsOpenEmbedding (productMap k w) :=
  (unpackBlocks n r).symm.toHomeomorph.isOpenEmbedding.comp
    ((hk.prodMap w.symm.isOpenEmbedding).comp (insideProd P Q).symm.isOpenEmbedding)

lemma product_apply {n r : ℕ} {P Q : Pair.{0}} (k : Inside P → Ambient n)
    (w : Ambient r ≃ₜ Inside Q) (u : Inside P) (y : Ambient r) :
    productMap k w (insideProd P Q (u,w y)) = blocks (k u) y := by
  change (unpackBlocks n r).symm (k u,w.symm (w y)) = _
  rw [Homeomorph.symm_apply_apply,blocks_eq]

section
variable {M : Manifold} {n r : ℕ} {i : M → V n} {C : TM M → EndV n}
    (T : Tube i C) {m : (trivial r).Metric}
    {k : (T.E.sum (extra T.P r)).Metric}
    (J : Data T.P (T.E.sum (extra T.P r)) k)

structure SumChart where
  chart : Inside (relative J) → Ambient (n+r)
  opened : IsOpenEmbedding chart
  L : ∀ z, (T.E.sum (extra T.P r)).Fiber (T.j z) →ₗ[ℝ] Ambient (n+r)
  normal : ∀ z, Function.Bijective (fun v => shear (stabilize r i) (extend r C) z (L z v))
  complex : ∀ z v, shear (stabilize r i) (extend r C) z (L z (Complex.I • v)) =
    rot (shear (stabilize r i) (extend r C) z (L z v))
  expansion : ∃ H : C(I × Inside (relative J),Ambient (n+r)),
    ∀ z (v : (T.E.sum (extra T.P r)).Fiber (T.j z)) (u : Inside (relative J)),
      u.val.val = (T.E.sum (extra T.P r)).point (T.j z) v →
      H (0,u) = L z v ∧ ∀ (t : I) (w : Inside (relative J)),
        w.val.val = (T.E.sum (extra T.P r)).point (T.j z) ((t.val : ℂ) • v) →
        chart w = di (stabilize r i) z + t.val • H (t,u)

def SumChart.tube (S : SumChart T J) : Tube (stabilize r i) (extend r C) :=
  ⟨T.P,T.j,T.opened,T.image,_,k,J,S.chart,S.opened,S.L,S.normal,S.complex,S.expansion⟩

open KoszulSpec
def Compatible (D : Data DirectImageSpec.pt (trivial r) m)
    (w : Ambient r ≃ₜ Inside (spherePair D))
    (H : Data T.P (extra T.P r) (extraMetric T.P m))
    (c : CompactSpace (ProductDisk T.E T.g (extra T.P r) (extraMetric T.P m)))
    (d : (both T.A H c).space ≃ₜ (relative J).space)
    (p : C((spherePair H).space,(spherePair D).space)) : Prop :=
  let W := both T.A H c
  let U := prod (relative T.A) (spherePair D)
  let f : W.space → U.space := fun u => (u.val.1,p u.val.2)
  let l := productMap T.k w
  ∃ (S : SumChart T J) (s : C(W.space,(relative J).space))
      (b : Inside W → Ambient (n+r)),
    IsOpenEmbedding b ∧ Set.range S.chart ⊆ Set.range b ∧ Set.range l ⊆ Set.range b ∧
    (∀ x : Inside W, ∃ y : Inside U, f x.val = y.val ∧ b x = l y) ∧
    (∀ x : Inside W, ∃ y : Inside (relative J), s x.val = y.val ∧ b x = S.chart y) ∧
    ∃ h : C(W.space × I,(relative J).space),
      (∀ x, h (x,0) = d x) ∧ (∀ x, h (x,1) = s x) ∧
      ∀ x ∈ W.sub, ∀ t, h (x,t) ∈ (relative J).sub
end

open KoszulSpec

def ProductGeometry : Prop :=
  ∀ {M : Manifold} {n r : ℕ} {i : M → V n} {C : TM M → EndV n}
    (_ : Embedded i) (T : Tube i C) {m : (trivial r).Metric}
    {k : (T.E.sum (extra T.P r)).Metric}
    (J : Data T.P (T.E.sum (extra T.P r)) k)
    (D : Data DirectImageSpec.pt (trivial r) m)
    (w : Ambient r ≃ₜ Inside (spherePair D))
    (H : Data T.P (extra T.P r) (extraMetric T.P m))
    (c : CompactSpace (ProductDisk T.E T.g (extra T.P r) (extraMetric T.P m)))
    (d : (both T.A H c).space ≃ₜ (relative J).space)
    (p : C((spherePair H).space,(spherePair D).space)),
    orthogonal T.E T.g (extra T.P r) (extraMetric T.P m) k →
    (∀ y, (w y).val.val = KoszulSpec.scale (trivial r)
        (1 + Real.sqrt (Thom.normSq (trivial r) m (complexCoords r y)))⁻¹ (complexCoords r y)) →
    (∀ u, (p u).val = (trivial r).point () ((extra T.P r).vector u.val)) →
    (∀ u, (d u).val = Koszul.toEuclid T.g (extraMetric T.P m) k
        (combined T.E T.g (extra T.P r) (extraMetric T.P m) u)) →
    (∀ u, u ∈ (both T.A H c).sub ↔ d u ∈ (relative J).sub) →
    Compatible T J D w H c d p

theorem of_geometry (geom : ProductGeometry) : DirectImageStableSpec.result := by
  intro M hc g _ _ F hF n i hi r
  have hs := stabilized i hi r
  obtain ⟨m,D,w,a,hw,ha,mul⟩ := bott n r
  refine ⟨hs,a,ha,?_⟩
  obtain ⟨t,E,R,L,ht,hm,hg,hi',hn,hd',ha'⟩ := ThomIso.complexThom.2
  let B : Theory := ⟨t,E,R,L,ht,hm,hg,hi',hn,hd',ha'⟩
  obtain ⟨C,C',T,_,_,hC,_⟩ := products i hc hi r ∅ isCompact_empty Set.univ isOpen_univ
    (Set.subset_univ _)
  let H := ThomIso.data T.P (extra T.P r) (extraMetric T.P m)
  obtain ⟨k,hk⟩ := (ThomIso.complexThom.1 T.P T.E).2.2 T.g (extra T.P r) (extraMetric T.P m)
  let J := ThomIso.data T.P _ k
  obtain ⟨c,d,p,hp,hd,hface,ad,ap,iter⟩ := iteration_product T.A D H J B hk
  obtain ⟨S,s,b,bo,rs,rl,bl,bs,h,h0,h1,hh⟩ := geom hi T J D w H c d p hk hw hp hd hface
  let W := both T.A H c
  have sm : Set.MapsTo s W.sub (relative J).sub := by
    intro x hx
    rw [← h1]
    exact hh x hx 1
  obtain ⟨u,hu⟩ := extend_open W b bo
  obtain ⟨v,hv⟩ := extend_open (prod (relative T.A) (spherePair D)) (productMap T.k w)
    (product_open T.tube w)
  obtain ⟨e,j,l,he,hj,hl,formula⟩ := hF i hi C hC T g B
  obtain ⟨e',j',l',he',hj',hl',formula'⟩ :=
    hF _ hs _ (split_stab hi hC) (S.tube T J) g B
  have ee : e' = e := Homeomorph.ext fun x => (he' x).trans (he x).symm
  subst e'
  have jj : j' = j := reads_unique T.P (T.j ∘ e.symm)
    (by rw [Set.range_comp,e.symm.surjective.range_eq,Set.image_univ,T.image]) hj' hj
  subst j'
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.comp_apply,formula',formula,mul _ _ _ hl _ _ hv (product_apply T.k w)]
  let z := thom J B.e B.r B.m 0 (j x)
  refine (extend_res s sm hu (show ExtendsByZero (relative J) S.chart l' from hl') bs rs z).symm.trans ?_
  have hom := res_hom W (relative J) (f := ⟨d,d.continuous⟩) (g := s) (h := ad) (l := sm) h h0 h1 hh z
  refine (congrArg u (hom.symm.trans (iter (j x)))).trans ?_
  exact extend_res _ ap hu hv bl rl _


section
open DirectImageTubes (tan splitC CV)
variable {M : Manifold} {n r : ℕ} {i : M → V n} {C : TM M → EndV n}

lemma append_sub (a b : V n) (u v : V r) :
    append a u - append b v = append (a-b) (u-v) := by
  simp only [append_map,← map_sub]
  rfl

lemma append_neg (a : V n) (u : V r) : -append a u = append (-a) (-u) := by
  simp only [append_map,← map_neg]
  rfl

lemma quotient_blocks (hi : Embedded i) (x : M) (a b : V n) (u v : V r) :
    (tan (stabilize r i) x).mkQ (append a u) = (tan (stabilize r i) x).mkQ (append b v) ↔
    (tan i x).mkQ a = (tan i x).mkQ b ∧ u = v := by
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,append_sub,tan_stab hi,
    Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  constructor
  · rintro ⟨w,hw,e⟩
    rw [incl_eq] at e
    have h := congrArg (cut n r) e
    rw [cut_append,cut_append,Prod.mk.injEq] at h
    exact ⟨h.1 ▸ hw,sub_eq_zero.mp h.2.symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,h,by rw [sub_self,incl_eq]⟩

def shifted (C : TM M → EndV n) (z : TM M) (x : Ambient n) :=
  (x.1,x.2 - C z x.1)

lemma shear_block (z : TM M) (x : Ambient n) (y : Ambient r) :
    shear (stabilize r i) (extend r C) z (blocks x y) =
      ((tan (stabilize r i) z.1).mkQ (append (shifted C z x).1 y.1),
       (tan (stabilize r i) z.1).mkQ (append (shifted C z x).2 y.2)) := by
  refine Prod.ext rfl ?_
  change (tan (stabilize r i) z.1).mkQ
    (append x.2 y.2 - incl n r (C z (cut n r (append x.1 y.1)).1)) = _
  rw [cut_append,incl_eq,append_sub,sub_zero]
  rfl

lemma shear_eq (hi : Embedded i) (z : TM M) (x x' : Ambient n) (y y' : Ambient r) :
    shear (stabilize r i) (extend r C) z (blocks x y) =
    shear (stabilize r i) (extend r C) z (blocks x' y') ↔
    shear i C z x = shear i C z x' ∧ y = y' := by
  rw [shear_block,shear_block,Prod.mk.injEq,quotient_blocks hi,quotient_blocks hi,
    and_and_and_comm]
  exact and_congr (Prod.ext_iff (x := shear i C z x) (y := shear i C z x')).symm Prod.ext_iff.symm

variable (T : Tube i C)
def sumL (r : ℕ) (z : TM M) :
    (T.E.sum (extra T.P r)).Fiber (T.j z) →ₗ[ℝ] Ambient (n+r) :=
  (unpackBlocks n r).symm.toLinearMap.comp (((T.L z).prodMap (splitC r).toLinearMap).comp
    (((join T.E (extra T.P r) (T.j z)).symm.toLinearMap).restrictScalars ℝ))

lemma sumL_join (z : TM M) (v : T.E.Fiber (T.j z)) (w : CV r) :
    sumL T r z (join T.E (extra T.P r) _ (v,w)) = blocks (T.L z v) (splitC r w) := by
  change (unpackBlocks n r).symm (T.L z ((join T.E (extra T.P r) _).symm
    (join T.E (extra T.P r) _ (v,w))).1,splitC r ((join T.E (extra T.P r) _).symm
    (join T.E (extra T.P r) _ (v,w))).2) = _
  rw [LinearEquiv.symm_apply_apply,blocks_eq]

lemma sumL_normal (hi : Embedded i) (z : TM M) :
    Function.Bijective (fun v => shear (stabilize r i) (extend r C) z (sumL T r z v)) := by
  constructor
  · intro a b
    obtain ⟨⟨v,w⟩,rfl⟩ := (join T.E (extra T.P r) _).surjective a
    obtain ⟨⟨v',w'⟩,rfl⟩ := (join T.E (extra T.P r) _).surjective b
    simp only [sumL_join,shear_eq hi]
    exact fun h => congrArg (join T.E (extra T.P r) _)
      (Prod.ext ((T.normal z).1 h.1) ((splitC r).injective h.2))
  · rintro ⟨a,b⟩
    let W := tan (stabilize r i) z.1
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective W a
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective W b
    rw [← glue (n := n) (r := r) a,← glue (n := n) (r := r) b]
    let q := (tan i z.1).mkQ
    obtain ⟨v,hv⟩ := (T.normal z).2 (q (cut n r a).1,q (cut n r b).1)
    obtain ⟨w,hw⟩ := (splitC r).surjective ((cut n r a).2,(cut n r b).2)
    refine ⟨join T.E (extra T.P r) _ (v,w),?_⟩
    dsimp only
    rw [sumL_join,shear_block]
    exact Prod.ext ((quotient_blocks hi _ _ _ _ _).mpr ⟨congrArg Prod.fst hv,congrArg Prod.fst hw⟩)
      ((quotient_blocks hi _ _ _ _ _).mpr ⟨congrArg Prod.snd hv,congrArg Prod.snd hw⟩)

lemma sumL_complex (hi : Embedded i) (z : TM M) (a : (T.E.sum (extra T.P r)).Fiber (T.j z)) :
    shear (stabilize r i) (extend r C) z (sumL T r z (Complex.I • a)) =
      rot (shear (stabilize r i) (extend r C) z (sumL T r z a)) := by
  obtain ⟨⟨v,w⟩,rfl⟩ := (join T.E (extra T.P r) _).surjective a
  have hw : splitC r (Complex.I • w) = rot (splitC r w) := by
    simpa [rot] using (DirectImageTubes.splitC_mul Complex.I (show CV r from w))
  rw [← map_smul,Prod.smul_mk,sumL_join,sumL_join,hw,shear_block,shear_block]
  have hv := T.complex z v
  refine Prod.ext ?_ ((quotient_blocks hi _ _ _ _ _).mpr ⟨congrArg Prod.snd hv,rfl⟩)
  change _ = -(tan (stabilize r i) z.1).mkQ _
  rw [← map_neg,append_neg]
  apply (quotient_blocks hi _ _ _ _ _).mpr
  refine ⟨?_,rfl⟩
  rw [map_neg]
  exact congrArg Prod.fst hv
end

section
open Thom (normSq Disk)
open KoszulSpec (scale)
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {E F : PlaneBundle ℂ X}
structure Radius (E : PlaneBundle ℂ X) where
  val : E.Total → ℝ
  cont : Continuous val
  nn : ∀ v, 0 ≤ val v
  pos : ∀ v, E.vector v ≠ 0 → 0 < val v
  zero : ∀ v, E.vector v = 0 → val v = 0
  hom : ∀ v t, 0 ≤ t → val (scale E t v) = t * val v

def eucl (g : E.Metric) : Radius E where
  val v := Real.sqrt (normSq E g v)
  cont := (Koszul.norm_cont E g).sqrt
  nn _ := Real.sqrt_nonneg _
  pos v h := Real.sqrt_pos.mpr (Koszul.norm_pos g v h)
  zero v h := by rw [(Koszul.norm_zero g v).mpr h,Real.sqrt_zero]
  hom v t ht := by rw [Koszul.norm_scale,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]

def supRad (g : E.Metric) (m : F.Metric) : Radius (E.sum F) where
  val v := Real.sqrt (Koszul.maximum g m v)
  cont := (((Koszul.norm_cont E g).comp (Koszul.split_cont E F).fst).max
    ((Koszul.norm_cont F m).comp (Koszul.split_cont E F).snd)).sqrt
  nn _ := Real.sqrt_nonneg _
  pos v h := Real.sqrt_pos.mpr (Koszul.maximum_pos g m v h)
  zero v h := by rw [Koszul.max_zero g m v h,Real.sqrt_zero]
  hom v t ht := by rw [Koszul.max_scale,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]

namespace Radius
variable (R S : Radius E)
def change (v : E.Total) := scale E (1 - R.val v + S.val v)⁻¹ v

lemma denom (v : E.Total) (h : R.val v ≤ 1) : 0 < 1 - R.val v + S.val v := by
  by_cases e : E.vector v = 0
  · rw [R.zero v e,S.zero v e]
    norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h) (S.pos v e)

lemma sub_change (v : E.Total) (h : R.val v ≤ 1) :
    1 - S.val (R.change S v) = (1 - R.val v + S.val v)⁻¹ * (1 - R.val v) := by
  have hp := denom R S v h
  rw [change,S.hom _ _ (inv_pos.mpr hp).le]
  field_simp
  ring

lemma bound (v : E.Total) (h : R.val v ≤ 1) : S.val (R.change S v) ≤ 1 := by
  rw [← sub_nonneg,sub_change _ _ _ h]
  exact mul_nonneg (inv_pos.mpr (denom R S v h)).le (sub_nonneg.mpr h)

lemma edge (v : E.Total) (h : R.val v ≤ 1) : S.val (R.change S v) = 1 ↔ R.val v = 1 := by
  rw [eq_comm,← sub_eq_zero,sub_change _ _ _ h,mul_eq_zero,
    or_iff_right (inv_pos.mpr (denom R S v h)).ne',sub_eq_zero,eq_comm]

lemma undo (v : E.Total) (h : R.val v ≤ 1) : S.change R (R.change S v) = v := by
  have hp := denom R S v h
  have e : 1 - S.val (R.change S v) + R.val (R.change S v) = (1 - R.val v + S.val v)⁻¹ := by
    rw [sub_change R S v h,change,R.hom _ _ (inv_pos.mpr hp).le]
    ring
  rw [change,e,inv_inv,change,Koszul.scale_scale,mul_inv_cancel₀ hp.ne',Koszul.scale_one]
end Radius

variable (g : E.Metric) (m : F.Metric) (k : (E.sum F).Metric)

lemma maxBound (z : ProductDisk E g F m) :
    (supRad g m).val (combined E g F m z) ≤ 1 := by
  change Real.sqrt (Koszul.maximum g m _) ≤ 1
  rw [Real.sqrt_le_one,Koszul.maximum,Koszul.split_combined]
  exact max_le z.val.1.property z.val.2.property

def rounded (z : ProductDisk E g F m) : Disk (E.sum F) k :=
  ⟨(supRad g m).change (eucl k) (combined E g F m z),
    Real.sqrt_le_one.mp (Radius.bound _ (eucl k) _ (maxBound g m z))⟩

lemma rounded_cont : Continuous (rounded g m k) := by
  have cp : Continuous (combined E g F m) := Koszul.combined_cont
  exact (Koszul.scale_cont
    (((continuous_const.sub ((supRad g m).cont.comp cp)).add ((eucl k).cont.comp cp)).inv₀
      (fun z => (Radius.denom (supRad g m) (eucl k) _ (maxBound g m z)).ne')) cp).subtype_mk _

lemma rounded_inv (z : ProductDisk E g F m) :
    (eucl k).change (supRad g m) (rounded g m k z).val = combined E g F m z :=
  Radius.undo (supRad g m) (eucl k) _ (maxBound g m z)

lemma rounded_bij : Function.Bijective (rounded g m k) := by
  constructor
  · intro x y e
    apply Koszul.combined_inj
    rw [← rounded_inv g m k x,← rounded_inv g m k y,e]
  · intro u
    have h : (eucl k).val u.val ≤ 1 := Real.sqrt_le_one.mpr u.property
    obtain ⟨v,hv⟩ := Koszul.max_range g m ((eucl k).change (supRad g m) u.val)
      (Real.sqrt_le_one.mp (Radius.bound _ (supRad g m) _ h))
    refine ⟨v,Subtype.ext ?_⟩
    change (supRad g m).change (eucl k) (combined E g F m v) = u.val
    rw [hv,Radius.undo _ _ _ h]
end

section
open Thom (normSq Disk)
open KoszulSpec (scale)
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E F : PlaneBundle ℂ X}

lemma cont_mix {Z : Type} [TopologicalSpace Z] {p : Z → E.Total}
    {a b : Z → ℝ} (cp : Continuous p)
    (ca : Continuous (fun z => scale E (a z) (p z)))
    (cb : Continuous (fun z => scale E (b z) (p z))) :
    Continuous (fun z => scale E (a z + b z) (p z)) := by
  simp only [KoszulSpec.scale,Complex.ofReal_add,add_smul]
  exact ProductOperator.good_add (E := E) ((Transport.proj_cont E).comp cp)
    (v := fun z => (a z : ℂ) • E.vector (p z)) (w := fun z => (b z : ℂ) • E.vector (p z)) ca cb

variable (g : E.Metric) (m : F.Metric) (k : (E.sum F).Metric)

def blend (v : (E.sum F).Total) (t : I) :=
  (1 - t.val) * Real.sqrt (Koszul.maximum g m v / normSq (E.sum F) k v) +
    t.val * (1 - (supRad g m).val v + (eucl k).val v)⁻¹

lemma blend_rad (u : ProductDisk E g F m) (t : I) :
    let v := combined E g F m u
    (eucl k).val (scale (E.sum F) (blend g m k v t) v) =
    (1 - t.val) * (supRad g m).val v + t.val * (eucl k).val (rounded g m k u).val := by
  intro v
  have hp := Radius.denom (supRad g m) (eucl k) v (maxBound g m u)
  have ht := t.property.1
  have hl := sub_nonneg.mpr t.property.2
  let a := Real.sqrt (Koszul.maximum g m v / normSq (E.sum F) k v)
  have he : a * (eucl k).val v = (supRad g m).val v := by
    rw [← (eucl k).hom v a (Real.sqrt_nonneg _)]
    exact congrArg Real.sqrt (Koszul.norm_euclid g m k v)
  rw [(eucl k).hom v _ (by unfold blend; positivity)]
  change ((1 - t.val) * a + t.val * _) * _ = _ + t.val *
    (eucl k).val (scale _ (1 - (supRad g m).val v + (eucl k).val v)⁻¹ v)
  rw [(eucl k).hom _ _ (inv_pos.mpr hp).le,add_mul,mul_assoc,he,mul_assoc]

def blendDisk (z : ProductDisk E g F m × I) : Disk (E.sum F) k :=
  ⟨scale _ (blend g m k (combined E g F m z.1) z.2) (combined E g F m z.1), by
    apply Real.sqrt_le_one.mp
    change (eucl k).val (scale _ (blend g m k (combined E g F m z.1) z.2) (combined E g F m z.1)) ≤ 1
    rw [blend_rad]
    have h : (eucl k).val (rounded g m k z.1).val ≤ 1 :=
      Real.sqrt_le_one.mpr (rounded g m k z.1).property
    exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr z.2.property.2) (maxBound g m z.1))
      (mul_le_of_le_one_right z.2.property.1 h)).trans_eq (sub_add_cancel _ _)⟩

lemma blend_cont : Continuous (blendDisk g m k) := by
  let p := fun z : ProductDisk E g F m × I => combined E g F m z.1
  have cp : Continuous p := Koszul.combined_cont.comp continuous_fst
  have ct : Continuous (fun z : ProductDisk E g F m × I => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have a : Continuous (fun z => Koszul.toEuclid g m k (p z)) :=
    continuous_subtype_val.comp ((Koszul.sum_cont g m k).comp continuous_fst)
  have b : Continuous (fun z => (supRad g m).change (eucl k) (p z)) :=
    continuous_subtype_val.comp ((rounded_cont g m k).comp continuous_fst)
  have u := Koszul.scale_cont ((continuous_const (y := (1 : ℝ))).sub ct) a
  have v := Koszul.scale_cont ct b
  simp only [Koszul.toEuclid,Radius.change,Koszul.scale_scale] at u v
  exact (cont_mix cp u v).subtype_mk _
end

def insideMap {P Q : Pair.{0}} (f : C(P.space,Q.space)) (hf : Function.Bijective f)
    (hs : ∀ x, x ∈ P.sub ↔ f x ∈ Q.sub) : Inside P ≃ₜ Inside Q :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    f.continuous).subtype (fun x => not_congr (hs x))

section
open Thom (normSq Disk)
open KoszulSpec (scale)
variable {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric} {r : ℕ}
    {m : (trivial r).Metric} {k : (E.sum (extra P r)).Metric}
    (A : Data P E g) (D : Data DirectImageSpec.pt (trivial r) m)
    (H : Data P (extra P r) (extraMetric P m)) (J : Data P (E.sum (extra P r)) k)
    (c : CompactSpace (ProductDisk E g (extra P r) (extraMetric P m)))
    (p : C((spherePair H).space,(spherePair D).space))
    (hp : ∀ u, (p u).val = (trivial r).point () ((extra P r).vector u.val))

include hp in
lemma pairFactor :
    ∃ e : Inside (both A H c) ≃ₜ Inside (prod (relative A) (spherePair D)),
      ∀ u, (e u).val = (u.val.val.1,p u.val.val.2) := by
  let f : C((both A H c).space,(prod (relative A) (spherePair D)).space) :=
    ⟨fun u => (u.val.1,p u.val.2),
      continuous_subtype_val.fst.prodMk (p.continuous.comp continuous_subtype_val.snd)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x,⟨⟨n,⟨⟨y,hy⟩,z⟩⟩,hz⟩⟩,a⟩ ⟨⟨x',⟨⟨n',⟨⟨y',hy'⟩,z'⟩⟩,hz'⟩⟩,a'⟩ e
      subst n n'
      change KoszulSpec.base E g x = y at a
      change KoszulSpec.base E g x' = y' at a'
      subst y y'
      have xx : x = x' := congrArg Prod.fst e
      subst x'
      have zz := congrArg (fun u => u.2.val) e
      dsimp only [f,ContinuousMap.coe_mk] at zz
      rw [hp,hp] at zz
      have h : z = z' := ThomIso.point_injective (P := DirectImageSpec.pt) (trivial r) () zz
      subst z'
      rfl
    · rintro ⟨x,⟨⟨n,⟨⟨y,hy⟩,z⟩⟩,hz⟩⟩
      subst n
      cases y
      let t : (spherePair H).space := ⟨(extra P r).point (KoszulSpec.base E g x) z,hz⟩
      exact ⟨⟨(x,t),rfl⟩,Prod.ext rfl (Subtype.ext (hp t))⟩
  have hs (u : (both A H c).space) : u ∈ (both A H c).sub ↔
      f u ∈ (prod (relative A) (spherePair D)).sub := by
    change _ ∨ normSq (extra P r) (extraMetric P m) u.val.2.val = 1 ↔
      u.val.1 ∈ (relative A).sub ∨ normSq (trivial r) m (p u.val.2).val = 1
    rw [hp]
    obtain ⟨⟨x,⟨⟨n,⟨⟨y,hy⟩,z⟩⟩,hz⟩⟩,a⟩ := u
    subst n
    rfl
  exact ⟨insideMap f hf hs,fun _ => rfl⟩

lemma both_sub (u : (both A H c).space) :
    u ∈ (both A H c).sub ↔
      (supRad g (extraMetric P m)).val (combined E g (extra P r) (extraMetric P m) u) = 1 ∨
      KoszulSpec.base E g u.val.1 ∈ P.sub := by
  change (_ ∨ _) ∨ _ ↔ Real.sqrt (Koszul.maximum g (extraMetric P m)
    (combined E g (extra P r) (extraMetric P m) u)) = 1 ∨ _
  rw [Real.sqrt_eq_one,Koszul.maximum,Koszul.split_combined,← Koszul.face_max]
  exact or_assoc.trans ((or_congr Iff.rfl or_comm).trans or_assoc.symm)

lemma round_sub (u : (both A H c).space) :
    u ∈ (both A H c).sub ↔ rounded g (extraMetric P m) k u ∈ (relative J).sub := by
  rw [both_sub]
  apply or_congr _ Iff.rfl
  refine (Radius.edge _ (eucl k) _ (maxBound g (extraMetric P m) u)).symm.trans ?_
  exact Real.sqrt_eq_one

lemma mix_sub (u : (both A H c).space) (hu : u ∈ (both A H c).sub) (t : I) :
    blendDisk g (extraMetric P m) k (u,t) ∈ (relative J).sub := by
  rcases (both_sub A H c u).mp hu with h|h
  · left
    apply Real.sqrt_eq_one.mp
    change (eucl k).val (KoszulSpec.scale _ (blend g (extraMetric P m) k _ t)
      (combined E g (extra P r) (extraMetric P m) u)) = 1
    have e := (Radius.edge _ (eucl k) _ (maxBound g (extraMetric P m) u)).mpr h
    rw [blend_rad,h,show (eucl k).val (rounded g (extraMetric P m) k u).val = 1 from e]
    ring
  exact Or.inr h
end

section
variable {r : ℕ} {m : (trivial r).Metric} (D : Data DirectImageSpec.pt (trivial r) m)

def extraVec (r : ℕ) (u : (trivial r).Total) := splitC r ((trivial r).vector u)
lemma extraCont (r : ℕ) : Continuous (extraVec r) := (complexCoords r).symm.continuous
lemma vec_scale (t : ℝ) (u : (trivial r).Total) :
    extraVec r (KoszulSpec.scale _ t u) = t • extraVec r u := by
  change splitC r ((t : ℂ) • (show DirectImageTubes.CV r from (trivial r).vector u)) = _
  rw [Complex.coe_smul,map_smul]
  rfl

def extraH (t : I) (x : Inside (spherePair D)) : Ambient r :=
  (1 - t.val * (eucl m).val x.val.val)⁻¹ • extraVec r x.val.val

lemma extraH_cont : Continuous (Function.uncurry (extraH D)) := by
  have cp : Continuous (fun z : I × Inside (spherePair D) => z.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  refine (((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
    ((eucl m).cont.comp cp))).inv₀ ?_).smul ((extraCont r).comp cp))
  intro z
  have h : (eucl m).val z.2.val.val < 1 :=
    lt_of_le_of_ne (Real.sqrt_le_one.mpr z.2.val.property)
      (fun e => z.2.property (Real.sqrt_eq_one.mp e))
  exact (sub_pos.mpr ((mul_le_of_le_one_left ((eucl m).nn _) z.1.property.2).trans_lt h)).ne'

lemma extraH_one (w : Ambient r ≃ₜ Inside (spherePair D))
    (hw : ∀ y, (w y).val.val = KoszulSpec.scale (trivial r)
      (1 + Real.sqrt (Thom.normSq (trivial r) m (complexCoords r y)))⁻¹ (complexCoords r y))
    (u : Inside (spherePair D)) : w.symm u = extraH D 1 u := by
  obtain ⟨y,rfl⟩ := w.surjective u
  let a := (eucl m).val (complexCoords r y)
  have ha : 0 < 1 + a := add_pos_of_pos_of_nonneg one_pos ((eucl m).nn _)
  rw [Homeomorph.symm_apply_apply,extraH,hw,vec_scale]
  change y = (1 - (1 : ℝ) * (eucl m).val (KoszulSpec.scale _ (1+a)⁻¹ (complexCoords r y)))⁻¹ •
    (1+a)⁻¹ • (complexCoords r).symm (complexCoords r y)
  rw [Homeomorph.symm_apply_apply,(eucl m).hom _ _ (inv_pos.mpr ha).le,one_mul,
    show 1 - (1+a)⁻¹ * (eucl m).val (complexCoords r y) = (1+a)⁻¹ by
      change 1 - (1+a)⁻¹ * a = _
      field_simp
      ring,inv_inv,smul_inv_smul₀ ha.ne']

lemma extraH_scaled (t : I) (u v : Inside (spherePair D))
    (e : v.val.val = KoszulSpec.scale _ t.val u.val.val) :
    extraH D 1 v = t.val • extraH D t u := by
  rw [extraH,extraH,e,vec_scale,(eucl m).hom _ _ t.property.1]
  rw [show (1 : I).val = (1 : ℝ) from rfl,one_mul]
  rw [smul_comm]
end

namespace Radius
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {E : PlaneBundle ℂ X} (R S : Radius E)
def factor (t : I) (v : E.Total) := (1 - t.val * R.val v + t.val * S.val v)⁻¹

lemma pos_time (t : I) (v : E.Total) (h : R.val v < 1) :
    0 < 1 - t.val * R.val v + t.val * S.val v :=
  add_pos_of_pos_of_nonneg
    (sub_pos.mpr ((mul_le_of_le_one_left (R.nn _) t.property.2).trans_lt h))
    (mul_nonneg t.property.1 (S.nn _))

lemma factor_cont {Y : Type} [TopologicalSpace Y] {v : Y → E.Total}
    (hv : Continuous v) (h : ∀ y, R.val (v y) < 1) :
    Continuous (fun z : I × Y => R.factor S z.1 (v z.2)) := by
  have ht : Continuous (fun z : I × Y => z.1.val) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub (ht.mul (R.cont.comp (hv.comp continuous_snd)))).add
    (ht.mul (S.cont.comp (hv.comp continuous_snd)))).inv₀
      (fun z => (R.pos_time S z.1 _ (h z.2)).ne')

def clock (t : I) (v : E.Total) (h : R.val v < 1) : I :=
  ⟨t.val * R.factor S t v * (1 - R.val v + S.val v), by
    have ha := R.pos_time S t v h
    have hb := R.denom S v h.le
    refine ⟨mul_nonneg (mul_nonneg t.property.1 (inv_pos.mpr ha).le) hb.le,?_⟩
    rw [factor, mul_right_comm,mul_inv_le_iff₀ ha,one_mul]
    linarith [t.property.2]⟩

lemma clock_cont {Y : Type} [TopologicalSpace Y] {v : Y → E.Total}
    (hv : Continuous v) (h : ∀ y, R.val (v y) < 1) :
    Continuous (fun z : I × Y => R.clock S z.1 (v z.2) (h z.2)) :=
  (((continuous_subtype_val.comp continuous_fst).mul (R.factor_cont S hv h)).mul
    ((continuous_const.sub (R.cont.comp (hv.comp continuous_snd))).add
      (S.cont.comp (hv.comp continuous_snd)))).subtype_mk _

lemma change_scaled (t : I) (v : E.Total) (h : R.val v < 1) :
    R.change S (KoszulSpec.scale _ t.val v) =
    KoszulSpec.scale _ (R.clock S t v h).val (R.change S v) := by
  rw [change,change,R.hom _ _ t.property.1,S.hom _ _ t.property.1,
    Koszul.scale_scale,Koszul.scale_scale]
  congr 1
  dsimp only [clock,factor]
  rw [mul_assoc (t.val * _),mul_inv_cancel₀ (R.denom S v h.le).ne',mul_one,mul_comm]
end Radius

section
variable {M : Manifold} {n r : ℕ} {i : M → V n} {C : TM M → EndV n}
    (T : Tube i C) {m : (trivial r).Metric}
    {k : (T.E.sum (extra T.P r)).Metric}
    (J : Data T.P (T.E.sum (extra T.P r)) k)
    (D : Data DirectImageSpec.pt (trivial r) m)

lemma blocks_expand (hi : Embedded i) (z : TM M) (a : Ambient n) (b : Ambient r) (s t f : ℝ)
    (h : s = t*f) :
    blocks (di i z + s • a) (s • b) =
      di (stabilize r i) z + t • (f • blocks a b) := by
  have e : di (stabilize r i) z = blocks (di i z) (0 : Ambient r) := by
    rw [di_stab hi]
    exact Prod.ext (incl_eq _) (incl_eq _)
  rw [smul_smul,← h,e,blocks_eq,blocks_eq,blocks_eq,← map_smul,← map_add]
  simp [Prod.smul_mk]

abbrev maxR (m : (trivial r).Metric) := supRad T.g (extraMetric T.P m)

def dec (u : Inside (relative J)) :=
  Koszul.splitPair T.E (extra T.P r) ((eucl k).change (maxR T m) u.val.val)

def forgetBase (P : Pair.{0}) (r : ℕ) (x : (extra P r).Total) :=
  (trivial r).point () ((extra P r).vector x)

lemma disk_lt (u : Inside (relative J)) : (eucl k).val u.val.val < 1 :=
  lt_of_le_of_ne (Real.sqrt_le_one.mpr u.val.property)
    (fun h => u.property (Or.inl (Real.sqrt_eq_one.mp h)))

def timeAt (t : I) (u : Inside (relative J)) :=
  (eucl k).clock (maxR T m) t u.val.val (disk_lt T J u)
def rate (t : I) (u : Inside (relative J)) :=
  (eucl k).factor (maxR T m) t u.val.val

lemma dec_scaled (t : I) (u v : Inside (relative J))
    (h : v.val.val = KoszulSpec.scale _ t.val u.val.val) :
    dec T J (m := m) v =
      (KoszulSpec.scale T.E (timeAt T J (m := m) t u).val (dec T J (m := m) u).1,
       KoszulSpec.scale (extra T.P r) (timeAt T J (m := m) t u).val (dec T J (m := m) u).2) := by
  unfold dec
  rw [h,Radius.change_scaled _ _ _ _ (disk_lt T J u),Koszul.split_scale]
  rfl

lemma time_rate (u : Inside (relative J)) (t : I) :
    (timeAt T J (m := m) t u).val = t.val * (rate T J (m := m) t u *
      (1 - (eucl k).val u.val.val + (maxR T m).val u.val.val)) :=
  mul_assoc _ _ _

def speed (t : I) (u : Inside (relative J)) := rate T J (m := m) t u *
    (1 - (eucl k).val u.val.val + (maxR T m).val u.val.val)

lemma speed_cont : Continuous (Function.uncurry (speed T J (m := m))) := by
  have cp : Continuous (fun u : Inside (relative J) => u.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((eucl k).factor_cont (maxR T m) cp (disk_lt T J)).mul
    ((continuous_const.sub ((eucl k).cont.comp (cp.comp continuous_snd))).add
      ((maxR T m).cont.comp (cp.comp continuous_snd)))

lemma time_zero (u : Inside (relative J)) : timeAt T J (m := m) 0 u = 0 :=
  Subtype.ext (by rw [time_rate]; simp)

lemma speed_zero (u : Inside (relative J)) :
    speed T J (m := m) 0 u =
       1 - (eucl k).val u.val.val + (maxR T m).val u.val.val := by
  simp [speed,rate,Radius.factor]

lemma expansion_sum (hi : Embedded i)
    (w : Ambient r ≃ₜ Inside (spherePair D))
    (hw : ∀ y, (w y).val.val = KoszulSpec.scale (trivial r)
      (1 + Real.sqrt (Thom.normSq (trivial r) m (complexCoords r y)))⁻¹ (complexCoords r y))
    (e : Inside (relative J) ≃ₜ Inside (prod (relative T.A) (spherePair D)))
    (he : ∀ u, (e u).val.1.val = (dec T J (m := m) u).1 ∧
      (e u).val.2.val = forgetBase T.P r (dec T J (m := m) u).2) :
    ∃ S : SumChart T J, ∀ u, S.chart u = productMap T.k w (e u) := by
  refine ⟨⟨productMap T.k w ∘ e,(product_open T.tube w).comp e.isOpenEmbedding,
    sumL T r,sumL_normal T hi,sumL_complex T hi,?_⟩,fun _ => rfl⟩
  obtain ⟨H,hH⟩ := T.expansion
  let f := e.trans (insideProd (relative T.A) (spherePair D)).symm
  let τ := timeAt T J (m := m)
  let s := speed T J (m := m)
  let A := fun z : I × Inside (relative J) =>
    H (τ z.1 z.2,(f z.2).1)
  let B := fun z : I × Inside (relative J) =>
    extraH D (τ z.1 z.2) (f z.2).2
  have ct : Continuous (Function.uncurry τ) :=
    (eucl k).clock_cont (maxR T m) (continuous_subtype_val.comp continuous_subtype_val)
      (disk_lt T J)
  have ca : Continuous A :=
    H.continuous.comp (ct.prodMk (f.continuous.comp continuous_snd).fst)
  have cb : Continuous B :=
    (extraH_cont D).comp (ct.prodMk (f.continuous.comp continuous_snd).snd)
  let L := fun z : I × Inside (relative J) => s z.1 z.2 • blocks (A z) (B z)
  have cl : Continuous L := (speed_cont T J (m := m)).smul
    (((unpackBlocks n r).symm.continuous.comp (ca.prodMk cb)).congr
      (fun z => (blocks_eq _ _).symm))
  refine ⟨⟨L,cl⟩,?_⟩
  intro z x u hu
  obtain ⟨⟨v,b⟩,rfl⟩ := (join T.E (extra T.P r) (T.j z)).surjective x
  let a := 1 - (eucl k).val u.val.val + (maxR T m).val u.val.val
  have pa : 0 < a := (eucl k).denom (maxR T m) _ (disk_lt T J u).le
  have split : Koszul.splitPair T.E (extra T.P r) u.val.val =
      (T.E.point (T.j z) v,(extra T.P r).point (T.j z) b) := by
    rw [hu]
    change (T.E.point _ ((join T.E (extra T.P r) _).symm
      (join T.E (extra T.P r) _ (v,b))).1,(extra T.P r).point _ ((join T.E (extra T.P r) _).symm
      (join T.E (extra T.P r) _ (v,b))).2) = _
    rw [LinearEquiv.symm_apply_apply]
  have de : dec T J (m := m) u =
      (T.E.point (T.j z) ((a⁻¹ : ℝ) • v),(extra T.P r).point (T.j z) ((a⁻¹ : ℝ) • b)) := by
    rw [dec,Radius.change,Koszul.split_scale,split]
    simp only [KoszulSpec.scale,Complex.coe_smul]
    rfl
  have h₁ : (f u).1.val.val = T.E.point (T.j z) ((a⁻¹ : ℝ) • v) :=
    (he u).1.trans (congrArg Prod.fst de)
  have h₂ : (f u).2.val.val = (trivial r).point () ((a⁻¹ : ℝ) • b) :=
    (he u).2.trans (congrArg (fun p => forgetBase T.P r p.2) de)
  have hold := hH z _ (f u).1 h₁
  constructor
  · have ea : A (0,u) = a⁻¹ • T.L z v := by
      change H (timeAt T J (m := m) 0 u,(f u).1) = _
      rw [time_zero,hold.1,map_smul]
    have eb : B (0,u) = a⁻¹ • splitC r b := by
      change extraH D (timeAt T J (m := m) 0 u) (f u).2 = _
      rw [time_zero,extraH,h₂]
      simp only [show (0 : I).val = (0 : ℝ) by rfl,zero_mul,sub_zero,inv_one,one_smul]
      exact (splitC r).map_smul a⁻¹ b
    change speed T J (m := m) 0 u • blocks (A (0,u)) (B (0,u)) = _
    rw [speed_zero,ea,eb,sumL_join,blocks_eq,blocks_eq]
    change a • (unpackBlocks n r).symm (a⁻¹ • (T.L z v,splitC r b)) = _
    rw [map_smul,smul_inv_smul₀ pa.ne']
  · intro t y hy
    have hs : y.val.val = KoszulSpec.scale _ t.val u.val.val := by rw [hu,hy]; rfl
    have ds := dec_scaled T J (m := m) t u y hs
    have e₁ : (f y).1.val.val = KoszulSpec.scale _ (τ t u).val (f u).1.val.val :=
      ((he y).1.trans (congrArg Prod.fst ds)).trans
        (congrArg (KoszulSpec.scale _ (τ t u).val) (he u).1.symm)
    have e₂ : (f y).2.val.val = KoszulSpec.scale _ (τ t u).val (f u).2.val.val :=
      ((he y).2.trans (congrArg (fun p => forgetBase T.P r p.2) ds)).trans
        (congrArg (KoszulSpec.scale _ (τ t u).val) (he u).2.symm)
    rw [h₁] at e₁
    have eA : T.k (f y).1 = di i z + (τ t u).val • A (t,u) := hold.2 (τ t u) _ e₁
    have eB : w.symm (f y).2 = (τ t u).val • B (t,u) :=
      (extraH_one D w hw _).trans (extraH_scaled D _ _ _ e₂)
    change (unpackBlocks n r).symm (T.k (f y).1,w.symm (f y).2) = _
    rw [← blocks_eq,eA,eB]
    exact blocks_expand hi z _ _ _ _ _ (time_rate T J (m := m) u t)
end

/-- Use a radial change which has identity linearization at zero.
The usual homogeneous map and this one agree on the sphere faces. -/
theorem geometry : ProductGeometry := by
  intro M n r i C hi T m k J D w H c d p _hk hw hp hd _hface
  let W := both T.A H c
  let U := prod (relative T.A) (spherePair D)
  let s : C(W.space,(relative J).space) :=
    ⟨rounded T.g (extraMetric T.P m) k,rounded_cont _ _ _⟩
  let a : Inside W ≃ₜ Inside (relative J) :=
    insideMap s (rounded_bij _ _ _) (round_sub T.A H J c)
  obtain ⟨b,hb⟩ := pairFactor T.A D H c p hp
  let e := a.symm.trans b
  have he (u : Inside (relative J)) :
      (e u).val.1.val = (dec T J (m := m) u).1 ∧
      (e u).val.2.val = forgetBase T.P r (dec T J (m := m) u).2 := by
    obtain ⟨x,rfl⟩ := a.surjective u
    have hx : dec T J (m := m) (a x) = (x.val.val.1.val,x.val.val.2.val) := by
      change Koszul.splitPair T.E (extra T.P r)
        ((eucl k).change (supRad T.g (extraMetric T.P m))
          (rounded T.g (extraMetric T.P m) k x.val).val) = _
      rw [rounded_inv,Koszul.split_combined]
    rw [hx,show e (a x) = b x from congrArg b (a.symm_apply_apply x),hb]
    exact ⟨rfl,hp _⟩
  obtain ⟨S,hS⟩ := expansion_sum T J D hi w hw e he
  let l := productMap T.k w
  have ha (x : Inside W) : l (b x) = S.chart (a x) := by
    rw [hS,show e (a x) = b x from congrArg b (a.symm_apply_apply x)]
  refine ⟨S,s,l ∘ b,(product_open T.tube w).comp b.isOpenEmbedding,?_,?_,?_,?_,
    ⟨blendDisk T.g (extraMetric T.P m) k,blend_cont _ _ _⟩,?_,?_,mix_sub T.A H J c⟩
  · rintro _ ⟨u,rfl⟩
    obtain ⟨x,rfl⟩ := a.surjective u
    exact ⟨x,ha x⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨b.symm u,congrArg l (b.apply_symm_apply u)⟩
  · exact fun x => ⟨b x,(hb x).symm,rfl⟩
  · exact fun x => ⟨a x,rfl,ha x⟩
  · intro x
    apply Subtype.ext
    change (blendDisk T.g (extraMetric T.P m) k (x,0)).val = (d x).val
    rw [hd]
    simp only [blendDisk,blend,show (0 : I).val = (0 : ℝ) from rfl,sub_zero,one_mul,
      zero_mul,add_zero,Koszul.toEuclid]
  · intro x
    apply Subtype.ext
    change (blendDisk T.g (extraMetric T.P m) k (x,1)).val = (rounded T.g (extraMetric T.P m) k x).val
    simp only [blendDisk,blend,show (1 : I).val = (1 : ℝ) from rfl,sub_self,one_mul,
      zero_mul,zero_add,rounded,Radius.change]

theorem result : DirectImageStableSpec.result := of_geometry geometry

end IndexGeometry.TOP05.DirectImageStable
