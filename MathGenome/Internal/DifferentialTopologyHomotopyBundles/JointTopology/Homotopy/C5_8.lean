import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HArithmetic
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLocalData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPullbackLES
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_8
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_7

noncomputable section
universe u
open P202.Cellular P202Specs.Topology P202.Topology Function
open scoped unitInterval TensorProduct
namespace JointTopology.Homotopy.C5_8
open HLocalData.Spec HPi.Spec HPullbackLES.Spec HCG.Spec
open HCG (forgetK)
open private clearRat cancelRat from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HArithmetic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

section
variable {A B C D : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]

private lemma changeRing (A : Type u) [AddCommGroup A] :
    ∃ e : scalarExtension (localRing Set.univ) A ≃+ scalarExtension ℚ A,
      ∀ a, e (tensorMap (localRing Set.univ) A a) = tensorMap ℚ A a := by
  let S := denominators Set.univ
  let : IsLocalization S ℚ := HLocalData.rational
  let e := Localization.algEquiv S ℚ
  refine ⟨(TensorProduct.congr (LinearEquiv.refl ℤ A) e.toRingEquiv.toAddEquiv.toIntLinearEquiv).toAddEquiv,fun a => ?_⟩
  change a ⊗ₜ[ℤ] e 1 = a ⊗ₜ[ℤ] (1 : ℚ)
  rw [map_one]

/-- Transport arithmetic exactness to the actual maps. The pullback boundary
uses the negative of the difference in HArithmetic. -/
private lemma algebra (p : Nat.Primes) [Module (atPrime p) A] [Module.Finite (atPrime p) A]
    (i : A →+ B) (j : A →+ C) (f : B →+ D) (g : C →+ D)
    (u : B ≃+ completion p A) (v : C ≃+ scalarExtension ℚ A)
    (w : D ≃+ scalarExtension ℚ B)
    (hi : ∀ a, u (i a) = completionMap p A a)
    (hj : ∀ a, v (j a) = tensorMap ℚ A a)
    (hf : ∀ b, w (f b) = tensorMap ℚ B b)
    (comm : ∀ a, g (j a) = f (i a)) :
    Surjective (fun t : B × C => -f t.1 + g t.2) ∧
    Injective (fun a => (i a,j a)) ∧
    ∀ b c, -f b + g c = 0 → ∃ a, (i a,j a) = (b,c) := by
  let e := w.trans (TensorProduct.congr u.toIntLinearEquiv (LinearEquiv.refl ℤ ℚ)).toAddEquiv
  let k := completionMap p A
  have ef (b : B) : e (f b) = tensorMap ℚ _ (u b) := by
    rw [AddEquiv.trans_apply,hf]
    rfl
  -- On rational classes the square determines the lower arrow by clearing denominators.
  have eg (c : C) : e (g c) = k.rTensor ℚ (v c) := by
    obtain ⟨a,s,h⟩ := clearRat (v c)
    have hc : s.val • c = j a := v.injective (by rw [map_zsmul,h,hj])
    apply cancelRat s
    change s.val • e (g c) = s.val • k.rTensor ℚ (v c)
    rw [← map_zsmul,← map_zsmul,hc,comm,ef,hi,← map_smul,h]
    rfl
  obtain ⟨inj,ker,sur⟩ := HArithmetic.arithmetic p A
  refine ⟨?_,?_,?_⟩
  · intro d
    obtain ⟨⟨b,c⟩,h⟩ := sur (-e d)
    obtain ⟨b,rfl⟩ := u.surjective b
    obtain ⟨c,rfl⟩ := v.surjective c
    refine ⟨(b,c),e.injective ?_⟩
    change e (-f b + g c) = e d
    rw [map_add,map_neg,ef,eg,add_comm,← sub_eq_add_neg,← neg_sub]
    exact (congrArg Neg.neg h).trans (neg_neg _)
  · intro a a' h
    apply inj
    exact Prod.ext ((hi a).symm.trans ((congrArg u (congrArg Prod.fst h)).trans (hi a')))
      ((hj a).symm.trans ((congrArg v (congrArg Prod.snd h)).trans (hj a')))
  · intro b c h
    have eq : f b = g c := neg_add_eq_zero.mp h
    obtain ⟨a,ha⟩ := (ker (u b,v c)).mp (sub_eq_zero.mpr
      ((ef b).symm.trans ((congrArg e eq).trans (eg c))))
    exact ⟨a,Prod.ext (u.injective ((hi a).trans (congrArg Prod.fst ha)))
      (v.injective ((hj a).trans (congrArg Prod.snd ha)))⟩
end

variable {X U V D : Type u} [TopologicalSpace X] [TopologicalSpace U]
  [TopologicalSpace V] [TopologicalSpace D] {x : X} {a : U} {b : V} {d : D}

private lemma simpleSpace [SimplyConnectedSpace X] (x : X) : simple x :=
  ⟨inferInstance,(higherPiOneEquiv x).injective.subsingleton⟩

variable (i : PointedMap X U x a) (j : PointedMap X V x b)
  (f : PointedMap U D a d) (g : PointedMap V D b d)

/-- Insert the based homotopy as the path coordinate. -/
private lemma compare [Generated X] (H : (f.comp i).BasedHomotopy (g.comp j))
    (he : Continuous (ends (D := D))) (ha : Continuous (along f g)) :
    ∃ c : PointedMap X (triples f g he ha) x (origin f g he ha),
      (∀ z, projection f g he ha (c.map z) = pair (i.map z) (j.map z)) ∧
      (∀ z t, forgetK (forgetK (c.map z)).val.1 t = H (t,z)) ∧
      ∀ n w, onGroups f g he ha n (induced n c w) = (induced n i w, induced n j w) := by
  let l : X → pathSpace D := fun z => forgetK.symm
    ⟨fun t => H (t,z),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hl : Continuous l := (HCGMaps.paths l).2 (H.continuous.comp continuous_swap)
  let m : X → kProd U V := fun z => pair (i.map z) (j.map z)
  have hm : Continuous m := HCGMaps.liftContinuous (i.map.continuous.prodMk j.map.continuous)
  have eq (z : X) : ends (l z) = along f g (m z) :=
    congrArg₂ pair (H.map_zero_left z) (H.map_one_left z)
  let c : PointedMap X (triples f g he ha) x (origin f g he ha) := {
    map := ⟨_, HCGMaps.liftContinuous ((hl.prodMk hm).subtype_mk eq)⟩
    point := by
      apply forgetK.injective
      apply Subtype.ext
      apply Prod.ext
      · exact forgetK.injective (ContinuousMap.ext fun t =>
          (H.prop t x (Set.mem_singleton x)).trans (f.comp i).point)
      · exact congrArg₂ pair i.point j.point }
  refine ⟨c,fun _ => rfl,fun _ _ => rfl,?_⟩
  intro n w
  let q := C1_8.Spec.proj (projection f g he ha) (origin f g he ha)
  have first : ((fst a b).comp q).comp c = i := by cases i; rfl
  have second : ((snd a b).comp q).comp c = j := by cases j; rfl
  rw [← first,← second]
  simp only [induced,higherInduced_comp]
  rfl

private lemma cw [CWStructure X] (hx : x ∈ skeleton X 0)
    (c : PointedMap X U x a) (hc : weakEquivalence c.map)
    {W : Type u} [TopologicalSpace W] [CWStructure W] (w : ↥(skeleton W 0))
    (q : PointedMap W U w.val a) (hq : cwApproximation q) :
    ∃ k : PointedMap X W x w.val, Nonempty ((q.comp k).BasedHomotopy c) ∧
      ∃ l : PointedMap W X w.val x,
        Nonempty ((l.comp k).BasedHomotopy (PointedMap.id x)) ∧
        Nonempty ((k.comp l).BasedHomotopy (PointedMap.id w.val)) := by
  obtain ⟨F,hF,hrep⟩ := HWeakLift.pointed (⟨q.map,q.point⟩ : basedMap w.val a)
    hq X x (C2_3.vertexPair x hx)
  obtain ⟨z,hz⟩ := hF.2 (Quotient.mk (basedSetoid x a) ⟨c.map,c.point⟩)
  obtain ⟨k,rfl⟩ := Quotient.exists_rep z
  have H : (q.map.comp k.val).HomotopicRel c.map {x} :=
    Quotient.exact ((hrep k).symm.trans hz)
  have hk := (HWeakLaws.twoOfThree k.val q.map).2.1 hq
    ((HWeakLaws.homotopyInvariant H.homotopic).mpr hc)
  obtain ⟨l,hl,L,R⟩ := C2_3.whiteheadBased k.val hk x w.val hx w.property k.property
  exact ⟨⟨k.val,k.property⟩,H,⟨l,hl⟩,L,R⟩

open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

private lemma weak [SimplyConnectedSpace X] (c : PointedMap X U x a) (ha : simple a)
    (bij : ∀ n, Bijective (induced (n+1) c)) : weakEquivalence c.map := by
  rcases c with ⟨c,rfl⟩
  refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨ZerothHomotopy.mk x,ha.1.elim _ _⟩⟩,?_⟩
  intro n z
  apply moveBij c n (PathConnectedSpace.somePath x z)
  cases n with
  | zero => exact ⟨fun _ _ _ => (simpleSpace x).2.elim _ _, fun _ => ⟨1,ha.2.elim _ _⟩⟩
  | succ n => exact bij n

private lemma exactAt (p : Nat.Primes) (n : ℕ)
    (fin : ∃ _ : Module (atPrime p) (additivePi (n+1) X x),
      Module.Finite (atPrime p) (additivePi (n+1) X x))
    (H : (f.comp i).BasedHomotopy (g.comp j))
    (hi : ∃ e : positivePi (n+1) U a ≃*
          Multiplicative (completion p (additivePi (n+1) X x)),
        ∀ z, (e (induced (n+1) i z)).toAdd =
          completionMap p _ (Additive.ofMul z))
    (hj : ∃ e : additivePi (n+1) V b ≃+
        scalarExtension (localRing Set.univ) (additivePi (n+1) X x),
      ∀ z, e (Additive.ofMul (induced (n+1) j z)) =
        tensorMap (localRing Set.univ) _ (Additive.ofMul z))
    (hf : ∃ e : additivePi (n+1) D d ≃+
        scalarExtension (localRing Set.univ) (additivePi (n+1) U a),
      ∀ z, e (Additive.ofMul (induced (n+1) f z)) =
        tensorMap (localRing Set.univ) _ (Additive.ofMul z)) :
    Surjective (diff f g n) ∧
    Injective (fun z => (induced (n+1) i z,induced (n+1) j z)) ∧
    ∀ t, diff f g n t = 1 → ∃ z, (induced (n+1) i z,induced (n+1) j z) = t := by
  obtain ⟨m,hm⟩ := fin
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  obtain ⟨w,hw⟩ := hf
  obtain ⟨r,hr⟩ := changeRing (additivePi (n+1) X x)
  obtain ⟨s,hs⟩ := changeRing (additivePi (n+1) U a)
  have h := higherBasedHomotopy (n+1) X D x d (f.comp i) (g.comp j) ⟨H⟩
  rw [higherInduced_comp,higherInduced_comp] at h
  obtain ⟨sur,inj,ker⟩ := algebra p
    (MonoidHom.toAdditive (induced (n+1) i)) (MonoidHom.toAdditive (induced (n+1) j))
    (MonoidHom.toAdditive (induced (n+1) f)) (MonoidHom.toAdditive (induced (n+1) g))
    (MulEquiv.toAdditiveLeft u) (v.trans r) (w.trans s)
    (fun z => hu z.toMul)
    (fun z => (congrArg r (hv z.toMul)).trans (hr z))
    (fun z => (congrArg s (hw z.toMul)).trans (hs z))
    (fun z => congrArg Additive.ofMul (DFunLike.congr_fun h.symm z.toMul))
  exact ⟨sur,inj,fun t => ker (Additive.ofMul t.1) (Additive.ofMul t.2)⟩

theorem fracture : Spec.fracture.{u} := by
  intro p X _ _ x hx fin
  let := hx.1
  obtain ⟨U,tU,cU,a,i,scU,hp,hi⟩ :=
    C5_7.completionExists p x (fun n => Or.inr (fin n))
  obtain ⟨V,tV,cV,b,j,hb,hj,v,univ⟩ := C5_6.localization Set.univ x
  obtain ⟨D,tD,cD,d,f,hd,hf,w,univ'⟩ := C5_6.localization Set.univ a
  have onto := (univ d hd).2
  obtain ⟨z,hz⟩ := onto (Quotient.mk (basedSetoid x.val d.val)
    ⟨(f.comp i).map,(f.comp i).point⟩)
  obtain ⟨k,rfl⟩ := Quotient.exists_rep z
  let g : PointedMap V D b.val d.val := ⟨k.val,k.property⟩
  have ht : (g.comp j).map.HomotopicRel (f.comp i).map {x.val} := Quotient.exact hz
  obtain ⟨H⟩ := ht.symm
  refine ⟨U,V,D,tU,tV,tD,cU,cV,cD,a,b,d,i,j,f,g,scU,hp,
    ⟨hb,hj,univ⟩,⟨hd,hf,univ'⟩,?_⟩
  let := hb.1
  let := hd.1
  let := C1_6.cwGenerated X
  let := C1_6.cwGenerated U
  let := C1_6.cwGenerated V
  let := C1_6.cwGenerated D
  have ar (n : ℕ) := exactAt i j f g p n (fin n) H (hi n) (v n) (w n)
  obtain ⟨he,ha,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,les⟩ :=
    HPullbackLES.result f g (simpleSpace a.val) (simpleSpace b.val) (simpleSpace d.val)
  obtain ⟨sim,groups⟩ := les (fun n => (ar n).1)
  obtain ⟨c,pr,tr,diag⟩ := compare i j f g H he ha
  have hc : weakEquivalence c.map := by
    apply weak c sim
    intro n
    obtain ⟨inj,im⟩ := groups n
    constructor
    · intro s t h
      apply (ar n).2.1
      exact (diag (n+1) s).symm.trans ((congrArg (onGroups f g he ha (n+1)) h).trans (diag (n+1) t))
    · intro t
      obtain ⟨s,hs⟩ := (ar n).2.2 _ ((im _).mp ⟨t,rfl⟩)
      exact ⟨s,inj ((diag (n+1) s).trans hs)⟩
  exact ⟨H,he,ha,c,pr,tr,diag,hc,fun w q => cw x.property c hc w q⟩

end JointTopology.Homotopy.C5_8
