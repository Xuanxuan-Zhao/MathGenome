import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberSystem
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_6

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreH
noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open JointTopology.HPages JointTopology.LocalSystems JointTopology.Compare
open JointTopology.LocalHomology
universe u v
namespace JointTopology.Homotopy.C4_6
open HCG HCG.Spec HReplacements.Spec HFiberSystem.Spec HFilteredNatural HSerreH
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open JointTopology.HPages.FilteredChain
open private compareQuotients from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPageHomology

private theorem transfer {X Y U V : Type u} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup U] [AddCommGroup V] (i : X ≃+ U) (j : Y ≃+ V)
    (f : X →+ Y) (k : U → V) (hk : Function.Bijective k)
    (comm : ∀ x, j (f x) = k (i x)) : Function.Bijective f := by
  have eq : ⇑f = j.symm ∘ k ∘ i := by
    funext x
    simp only [Function.comp_apply, ← comm, j.symm_apply_apply]
  rw [eq]
  exact j.symm.bijective.comp (hk.comp i.bijective)

section
variable {A D : FilteredChain.{u}} (g : A.FilteredMap D)
  (f : ∀ r p n, A.E r p n →+ D.E r p n)
  (rep : ∀ r p n (x : A.Z r p n), f r p n (QuotientAddGroup.mk x) =
    QuotientAddGroup.mk (g.onZ r p n x))
  (comm : ∀ r p n s m hs hm y, f r s m (A.differential r p n s m hs hm y) =
    D.differential r p n s m hs hm (f r p n y))

include g rep comm in
private theorem later (step : pageStep.{u})
    (start : ∀ p n, Function.Bijective (f 2 p n)) (r : ℤ) (hr : 2 ≤ r) :
    ∀ p n, Function.Bijective (f r p n) := by
  induction r, hr using Int.leInduction with
  | base => exact start
  | succ r hr ih =>
    intro p n
    let out (C : FilteredChain.{u}) := C.differential r p n (p-r) (n-1) rfl rfl
    let inc (C : FilteredChain.{u}) := C.differential r (p+r) (n+1) p n (by omega) (by omega)
    let t : (out A).ker →+ (out D).ker :=
      ((f r p n).comp (out A).ker.subtype).codRestrict _ fun x => by
        change out D (f r p n x.val) = 0
        rw [show out D (f r p n x.val) = f r _ _ (out A x.val) from
          (comm r p n _ _ rfl rfl _).symm, show out A x.val = 0 from x.property, map_zero]
    have sur : Function.Surjective t := by
      intro y
      obtain ⟨x,hx⟩ := (ih p n).2 y.val
      refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
      apply (ih (p-r) (n-1)).1
      change f r _ _ (A.differential r p n _ _ rfl rfl x) = f r _ _ 0
      rw [comm,hx,map_zero]
      exact y.property
    obtain ⟨k,hk⟩ := compareQuotients ((inc A).range.comap (out A).ker.subtype)
        ((inc D).range.comap (out D).ker.subtype) t sur (by
      intro x
      change f r p n x.val ∈ (inc D).range ↔ x.val ∈ (inc A).range
      constructor
      · rintro ⟨y,hy⟩
        obtain ⟨z,rfl⟩ := (ih (p+r) (n+1)).2 y
        refine ⟨z,(ih p n).1 ?_⟩
        unfold inc
        rw [comm]
        exact hy
      · rintro ⟨z,hz⟩
        exact ⟨f r _ _ z,(comm r _ _ p n (by omega : p = p+r-r) (by omega : n = n+1-1) z).symm.trans
          (congrArg (f r p n) hz)⟩)
    obtain ⟨i,hi⟩ := step A r p n (by omega)
    obtain ⟨j,hj⟩ := step D r p n (by omega)
    apply transfer i j _ k k.bijective
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨c,hc,ec⟩ := hi z
    obtain ⟨d,hd,ed⟩ := hj (g.onZ _ _ _ z)
    have h : d = t c := by
      apply Subtype.ext
      change d.val = f r p n c.val
      rw [hd,hc,rep]
      rfl
    rw [rep, ← ec, ← ed, h]
    exact hk c

open private liftCycle from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_1

include g rep comm in
private theorem total (laws : boundedFiltrations.{u})
    (start : ∀ p n, Function.Bijective (f 2 p n))
    (n : ℤ) (m : A.homology n →+ D.homology n)
    (hm : ∀ z : A.cycles n, ∃ y : D.cycles n, y.val = g.f n z.val ∧
      m (QuotientAddGroup.mk z) = QuotientAddGroup.mk y) :
    Function.Bijective m := by
  let a := min A.lo D.lo - 1
  let b := max (max A.hi D.hi) a
  let r := max (max (A.hi - A.lo) (D.hi - D.lo)) 0 + 2
  have iso := later g f rep comm laws.2.2.2.1 start r (by unfold r; omega)
  have gradedMap (p : ℤ) : ∃ e : A.graded p n ≃+ D.graded p n,
      ∀ x : A.imageFiltration p n, ∃ y : D.imageFiltration p n,
        y.val = m x.val ∧ e (QuotientAddGroup.mk x) = QuotientAddGroup.mk y := by
    have stab := laws.2.2.2.2.1
    obtain ⟨i,hi⟩ := stab A r p n (by unfold r; omega) (by unfold r; omega)
    obtain ⟨j,hj⟩ := stab D r p n (by unfold r; omega) (by unfold r; omega)
    refine ⟨i.symm.trans ((AddEquiv.ofBijective _ (iso p n)).trans j),?_⟩
    intro x
    obtain ⟨z,hz,ez⟩ := x.property
    obtain ⟨w,hw,ew⟩ := hm z
    let c : A.Z r p n := ⟨z.val,liftCycle A r p n z hz⟩
    let y : D.imageFiltration p n :=
      ⟨QuotientAddGroup.mk w, w, show w.val ∈ D.F p n by
        rw [hw]; exact g.filtered p n hz, rfl⟩
    refine ⟨y,by rw [← ez]; exact ew.symm,?_⟩
    change j (f r p n (i.symm (QuotientAddGroup.mk x))) = _
    rw [← hi c z x rfl ez.symm, i.symm_apply_apply, rep]
    exact hj _ w y hw.symm rfl
  have low (C : FilteredChain.{u}) (h : a < C.lo) (x : C.homology n)
      (hx : x ∈ C.imageFiltration a n) : x = 0 := by
    obtain ⟨z,hz,rfl⟩ := hx
    change z.val ∈ C.F a n at hz
    rw [C.below _ h] at hz
    rw [show z = 0 from Subtype.ext hz,map_zero]
  have high (C : FilteredChain.{u}) (h : C.hi ≤ b) (x : C.homology n) :
      x ∈ C.imageFiltration b n := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨z,show z.val ∈ C.F b n by rw [C.above _ h]; exact AddSubgroup.mem_top _,rfl⟩
  have ind (p : ℤ) (hp : a ≤ p) :
      (∀ x ∈ A.imageFiltration p n, m x = 0 → x = 0) ∧
      (∀ y ∈ D.imageFiltration p n, ∃ x, m x = y) := by
    induction p, hp using Int.leInduction with
    | base =>
      exact ⟨fun x hx _ => low A (by unfold a; omega) x hx,
        fun y hy => ⟨0,(map_zero m).trans (low D (by unfold a; omega) y hy).symm⟩⟩
    | succ p _ ih =>
      obtain ⟨e,he⟩ := gradedMap (p+1)
      constructor
      · intro x hx h
        let z : A.imageFiltration (p+1) n := ⟨x,hx⟩
        obtain ⟨w,hw,eq⟩ := he z
        have h0 : w = 0 := Subtype.ext (hw.trans h)
        have hz : QuotientAddGroup.mk z = (0 : A.graded (p+1) n) := by
          apply e.injective
          rw [eq,h0,map_zero]
          rfl
        have hx0 := (QuotientAddGroup.eq_zero_iff z).mp hz
        have hx' : x ∈ A.imageFiltration (p+1-1) n := hx0
        exact ih.1 x (by simpa using hx') h
      · intro y hy
        let w : D.imageFiltration (p+1) n := ⟨y,hy⟩
        obtain ⟨c,hc⟩ := e.surjective (QuotientAddGroup.mk w)
        obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective c
        obtain ⟨t,ht,eq⟩ := he z
        have H0 := QuotientAddGroup.eq.mp (eq.symm.trans hc)
        have H : -t.val + y ∈ D.imageFiltration (p+1-1) n :=
          H0
        rw [ht,add_sub_cancel_right] at H
        obtain ⟨x,hx⟩ := ih.2 _ H
        exact ⟨z.val+x,by rw [map_add,hx,add_neg_cancel_left]⟩
  obtain ⟨inj,sur⟩ := ind b (by unfold b; omega)
  exact ⟨fun x y h => sub_eq_zero.mp (inj _ (high A (by unfold b; omega) _)
    (by rw [map_sub,h,sub_self])),fun y => sur y (high D (by unfold b; omega) _)⟩
end

open P202Specs.RelativeSingularChains (Pair)
section
variable (r : Rules.{u,v}) {P : Pair.{u}} {L N : System.{0,max u v} ℤ P.space}

private theorem cancelCov (a : L ⟶ pullback (𝟙 P.space) N)
    (b : N ⟶ pullback (𝟙 P.space) L)
    (h : ∀ x, a.app x ≫ b.app x = 𝟙 (L.obj x)) :
    cov r (𝟙 P) (K := N) a ≫ cov r (𝟙 P) (K := L) b = 𝟙 _ := by
  have eq : a ≫ Functor.whiskerLeft (FundamentalGroupoid.map (ContinuousMap.id P.space)) b ≫
      (compIso (𝟙 P.space) (𝟙 P.space) L).hom = (unitIso L).hom := by
    apply NatTrans.ext
    funext x
    change a.app x ≫ b.app x ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id,h]
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  refine ((((r P L n).2 (B := N) (𝟙 P)).1 a).2 (E := L) (𝟙 P) b c).trans ?_
  change relativePush (𝟙 P) (K := L) (a ≫ Functor.whiskerLeft
    (FundamentalGroupoid.map (ContinuousMap.id P.space)) b ≫
    (compIso (𝟙 P.space) (𝟙 P.space) L).hom) n c = c
  rw [eq]
  exact (r P L n).1.2.2.2.2.1 c

private theorem isoCov (a : L ⟶ pullback (𝟙 P.space) N)
    (h : ∀ x, IsIso (a.app x)) (n : ℕ) :
    IsIso (homologyMap (cov r (𝟙 P) (K := N) a) n) := by
  have := NatIso.isIso_of_isIso_app a
  let b := (unitIso N).hom ≫ inv a ≫ (unitIso L).hom
  have eb (x) : b.app x = inv (a.app x) := by
    change 𝟙 _ ≫ (inv a).app x ≫ 𝟙 _ = _
    simp
  have : IsIso (cov r (𝟙 P) (K := N) a) :=
    ⟨⟨cov r (𝟙 P) (K := L) b,
      cancelCov r a b (fun x => by rw [eb]; simp),
      cancelCov r b a (fun x => by rw [eb]; simp)⟩⟩
  exact Functor.map_isIso (homologyFunctor _ _ n) _
end

private theorem fiberIso {E T B : TopCat.{u}} [HCG.Spec.Generated E] [HCG.Spec.Generated T] [HCG.Spec.Generated B]
    (s : C(E,B)) (t : C(T,B)) (hs : C1_5.Spec.IsSerreFibration s)
    (ht : C1_5.Spec.IsSerreFibration t) (e : C(E,T)) (w : ∀ x, t (e x) = s x)
    (M : Type v) [AddCommGroup M] (G : ∀ b, C(HFiberWeak.Spec.Fiber s b,HFiberWeak.Spec.Fiber t b))
    (hg : ∀ b x, (forgetK (G b x)).val = e (forgetK x).val)
    (his : ∀ b (q : ℕ), IsIso ((H M q).map (TopCat.ofHom (G b))))
    (b : B) (q : ℕ) (F : C(hofib s b,hofib t b))
    (hf : ∀ y, F y = image s t e (ContinuousMap.id B) w y) :
    IsIso ((H M q).map (TopCat.ofHom F)) := by
  obtain ⟨j,hj,ij⟩ := HFiberSystem.comparison.{u,v} s hs b
  obtain ⟨i,hi,ii⟩ := HFiberSystem.comparison.{u,v} t ht b
  obtain ⟨U,V,hU,hV,sq,_⟩ := HFiberSystem.natural.{u,v} s t e (ContinuousMap.id B) w
  have ef : F = U b := ContinuousMap.ext fun x => (hf x).trans (hU b x).symm
  have eg : G b = V b := ContinuousMap.ext fun x =>
    forgetK.injective (Subtype.ext ((hg b x).trans (hV b x).symm))
  have he : TopCat.ofHom j ≫ TopCat.ofHom F = TopCat.ofHom (G b) ≫ TopCat.ofHom i := by
    rw [ef,eg]
    exact congrArg (fun a : C(HFiberWeak.Spec.Fiber s b,hofib t b) => TopCat.ofHom a)
      (sq b j i hj hi)
  have := (ij M q).1
  have := (ii M q).1
  have := his b q
  have hc : IsIso ((H M q).map (TopCat.ofHom j) ≫ (H M q).map (TopCat.ofHom F)) := by
    rw [← Functor.map_comp, he, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left ((H M q).map (TopCat.ofHom j)) _

theorem comparison_conditional.{a,b} (serre : HSerreH.result.{a,b}) : result.{a,b} := by
  intro E T B _ _ _ _ _ d full s t hs ht e w M _ G hg his n
  let X : Base := { E := E, B := B, s := s, serre := hs, dim := d, full := full }
  let Y : Base := { E := T, B := B, s := t, serre := ht, dim := d, full := full }
  obtain ⟨laws,r,h⟩ := serre
  obtain ⟨bounds,abut,U,act,j,valid,nat⟩ := h M
  obtain ⟨_,g,f,_,rep,comm,ha,hj⟩ := nat X Y e (ContinuousMap.id B) w
  have second (p q : ℕ) : Function.Bijective (f 2 p ((p : ℤ)+q)) := by
    obtain ⟨F,α,hF,hα,eq⟩ := hj q
    have ia : ∀ x, IsIso (α.app x) := by
      rintro ⟨x⟩
      rw [hα]
      exact fiberIso s t hs ht e w M G hg his x q (F x) (hF x)
    have ic := isoCov r (P := emptyPair B) (L := system (act X q))
      (N := system (act Y q)) α ia p
    exact transfer (j X p q) (j Y p q) _ _
      ((ConcreteCategory.isIso_iff_bijective _).mp ic) (eq p)
  have start (p k : ℤ) : Function.Bijective (f 2 p k) := by
    by_cases h : p < 0 ∨ k < p
    · have := (valid X).1.2 2 p k (by decide) h
      have := (valid Y).1.2 2 p k (by decide) h
      exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
    · have good := second p.toNat (k-p).toNat
      rw [show (p.toNat : ℤ) = p by omega, show p + ((k-p).toNat : ℤ) = k by omega] at good
      exact good
  let m : Htot M X n →+ Htot M Y n :=
    (homologyMap ((HSerreH.K M).map (TopCat.ofHom e)) n).hom.toAddMonoidHom
  let l := (abut Y n).symm.toAddMonoidHom.comp (m.comp (abut X n).toAddMonoidHom)
  have hl : Function.Bijective l := by
    apply total g f rep comm laws start n
    intro z
    obtain ⟨y,hy,eq⟩ := ha n z
    exact ⟨y,hy,(abut Y n).symm_apply_eq.mpr eq.symm⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective m
  apply transfer (abut X n).symm (abut Y n).symm m l hl
  intro x
  change _ = (abut Y n).symm (m (abut X n ((abut X n).symm x)))
  rw [AddEquiv.apply_symm_apply]

end JointTopology.Homotopy.C4_6

universe v8_closure_688f50fbc419b0a7_u0 v8_closure_688f50fbc419b0a7_u1
theorem _root_.«JointTopology».«Homotopy».«C4_6».«comparison» : _root_.«JointTopology».«Homotopy».«C4_6».«result».{v8_closure_688f50fbc419b0a7_u0, v8_closure_688f50fbc419b0a7_u1} :=
  @_root_.«JointTopology».«Homotopy».«C4_6».«comparison_conditional».{v8_closure_688f50fbc419b0a7_u0, v8_closure_688f50fbc419b0a7_u1} (@_root_.«JointTopology».«Homotopy».«HSerreH».«serreHomology».{v8_closure_688f50fbc419b0a7_u0, v8_closure_688f50fbc419b0a7_u1})
