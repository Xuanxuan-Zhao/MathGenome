import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgSelf
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Koszul
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.RegularSequence.AssociatedGraded

noncomputable section
open AlgebraicGeometry CategoryTheory AdvCommAlg.Koszul
open scoped TensorProduct
universe u
namespace GeoVolumeTwo.DgSelf
variable {A : Type u} [CommRing A] {I : Ideal A}

theorem graded_of_boundary (F : Frame I) (e : Reduced F ≃ₗ[A ⧸ I] I.Cotangent)
    (h : Boundary F e) : Graded F e := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · have inv {M N : Type u} [AddCommGroup M] [AddCommGroup N]
        [Module (A ⧸ I) M] [Module (A ⧸ I) N] (f : M ≃ₗ[A ⧸ I] N) :
        Function.LeftInverse (exteriorPower.map n f.symm.toLinearMap)
          (exteriorPower.map n f.toLinearMap) := by
      intro x
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, show f.symm.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id from LinearMap.ext f.symm_apply_apply,
        exteriorPower.map_id]
      rfl
    exact ⟨(inv e).injective, (inv e.symm).surjective⟩
  · intro p q x y
    apply Subtype.ext
    rw [exteriorPower.coe_map]
    change ExteriorAlgebra.map e.toLinearMap (x.val * y.val) =
      (exteriorPower.map p e.toLinearMap x).val * (exteriorPower.map q e.toLinearMap y).val
    rw [map_mul, exteriorPower.coe_map, exteriorPower.coe_map]
  · intro n r
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext j
    change e ((1 : A ⧸ I) ⊗ₜ[A] (canLift F (r j)).choose) = _
    rw [h]
    exact congrArg I.toCotangent (Subtype.ext (canLift F (r j)).choose_spec)

theorem localizationThm : localization.{u} := by
  intro Z X i _ h
  have hex (z : Z) : Nonempty (Frame (J i z)) := by
    obtain ⟨U,hz,hU,a,ha,hs⟩ := h z
    refine ⟨⟨_,?_,hs⟩⟩
    apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal ?_).mpr
    · let := (X.presheaf.germ U (i z) hz).hom.toAlgebra
      have := hU.isLocalization_stalk ⟨i z, hz⟩
      exact ha.toIsWeaklyRegular.of_isLocalization (X.presheaf.stalk (i z))
        (hU.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl
    · intro r hr
      exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (i.stalkMap z).hom)
        (hs.le (Ideal.subset_span hr))
  exact ⟨fun z => Classical.choice (hex z)⟩

theorem boundary_unique (F : Frame I) : ∃! e, Boundary F e := by
  obtain ⟨a,ha,rfl⟩ := F
  let F : Frame (listIdeal a) := ⟨a,ha,rfl⟩
  let b := Pi.basisFun A (Fin a.length)
  let B := A ⧸ listIdeal a
  obtain ⟨c,hc⟩ := AdvCommAlg.RegularSequence.AssociatedGraded.conormalBasis a ha
  let e : Reduced F ≃ₗ[B] (listIdeal a).Cotangent :=
    (b.baseChange B).equiv c (Equiv.refl _)
  have he : Boundary F e := by
    let l := (listForm a).codRestrict (listIdeal a) (listForm_mem a)
    suffices h : (e.toLinearMap.restrictScalars A).comp (TensorProduct.mk A B (Vec a) 1) =
        (listIdeal a).toCotangent.comp l from fun x => LinearMap.congr_fun h x
    apply b.ext
    intro j
    change e ((1 : B) ⊗ₜ[A] b j) = (listIdeal a).toCotangent (l (b j))
    rw [← Module.Basis.baseChange_apply]
    dsimp only [e]
    let d : Module.Basis (Fin a.length) (A ⧸ listIdeal a) (listIdeal a).Cotangent := c
    refine (Module.Basis.equiv_apply (b.baseChange (A ⧸ listIdeal a)) j d (Equiv.refl _)).trans ((hc j).trans ?_)
    apply congrArg (listIdeal a).toCotangent
    exact Subtype.ext (listForm_basis a j).symm
  refine ⟨e,he,fun f hf => ?_⟩
  apply LinearEquiv.toLinearMap_injective
  apply (b.baseChange B).ext
  intro j
  rw [Module.Basis.baseChange_apply]
  exact (hf (b j)).trans (he (b j)).symm

theorem zero_diff (F : Frame I) (n : ℕ) :
    coefficientDifferential (A ⧸ I) F.a n = 0 := by
  let B := A ⧸ I
  have hz : scalarExtensionForm B (listForm F.a) = 0 := by
    apply LinearMap.restrictScalars_injective A
    apply TensorProduct.ext
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro x
    change scalarExtensionForm B _ (b ⊗ₜ[A] x) = 0
    rw [scalarExtensionForm_tmul, show algebraMap A B (listForm F.a x) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (eqn F x).property, mul_zero]
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro b
  apply (TensorProduct.comm A _ B).injective
  apply (exteriorPowerScalarEquiv B n).injective
  change exteriorPowerScalarEquiv B n (b ⊗ₜ[A] differential (listForm F.a) n x) =
    exteriorPowerScalarEquiv B n ((TensorProduct.comm A _ B) 0)
  rw [map_zero, map_zero]
  have hd := LinearMap.congr_fun (scalarExtension_differential B (listForm F.a) n)
    (b ⊗ₜ[A] x)
  rw [hz] at hd
  refine hd.symm.trans ?_
  apply Subtype.ext
  exact contraction_zero _

theorem calculationThm : calculation.{u} := by
  intro A _ I F
  refine ⟨Koszul.regular F.a F.reg, zero_diff F, ?_, ?_, boundary_unique F,
    graded_of_boundary F⟩
  · intro n
    obtain ⟨a,ha,rfl⟩ := F
    let B := A ⧸ listIdeal a
    let K := coefficientComplex B a
    have hd (i j : ℕ) : K.d i j = 0 := by
      by_cases h : (ComplexShape.down ℕ).Rel i j
      · change j + 1 = i at h
        subst i
        unfold K coefficientComplex
        simp only [ChainComplex.of_d]

        exact ModuleCat.hom_ext (zero_diff (I := listIdeal a) ⟨a,ha,rfl⟩ j)
      exact K.shape i j h
    have hf : (K.sc n).f = 0 := hd _ _
    have hg : (K.sc n).g = 0 := hd _ _
    let h := (ShortComplex.LeftHomologyData.ofZeros (K.sc n) hf hg).homologyIso
    obtain ⟨t⟩ := homology_tor_pointwise B a ha n
    let u := (exteriorPowerScalarEquiv (R := A) (E := Vec a) B n).symm.restrictScalars A
    exact ⟨(u.trans (TensorProduct.comm A B _)).trans (h.symm ≪≫ t).toLinearEquiv⟩
  · intro p q x y b c
    apply Subtype.ext
    rw [exteriorPowerScalarEquiv_coe]
    change ExteriorAlgebra.baseChangeEquiv A (Vec F.a) (A ⧸ I)
        ((b*c) ⊗ₜ[A] (x.val * y.val)) =
      ExteriorAlgebra.baseChangeEquiv A (Vec F.a) (A ⧸ I) (b ⊗ₜ[A] x.val) *
      ExteriorAlgebra.baseChangeEquiv A (Vec F.a) (A ⧸ I) (c ⊗ₜ[A] y.val)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

open TopCat TopologicalSpace
theorem glue {Y : TopCat.{u}} {M N : Y → Type u}
    (P : PrelocalPredicate M) (Q : PrelocalPredicate N)
    (e : ∀ y, M y ≃ N y)
    (h : ∀ (U : Opens Y) (s : ∀ z : U, M z.val),
      P.pred s ↔ Q.pred fun z : U => e z.val (s z)) :
    ∃ φ : (subsheafToTypes P.sheafify).obj ≅ (subsheafToTypes Q.sheafify).obj,
      ∀ (U : Opens Y) (s : (subsheafToTypes P.sheafify).obj.obj (.op U)) (z : U),
        (φ.hom.app (.op U) s).val z = e z.val (s.val z) := by
  let f (U : Opens Y) : (∀ z : U, M z.val) ≃ (∀ z : U, N z.val) :=
    Equiv.piCongrRight fun z => e z.val
  have hp (U : Opens Y) (s : ∀ z : U, M z.val) :
      P.sheafify.pred s ↔ Q.sheafify.pred (f U s) := by
    constructor
    · intro hs z
      obtain ⟨V,hz,i,hv⟩ := hs z
      exact ⟨V,hz,i,(h V _).mp hv⟩
    · intro hs z
      obtain ⟨V,hz,i,hv⟩ := hs z
      exact ⟨V,hz,i,(h V _).mpr hv⟩
  let g (U : Opens Y) : (subsheafToTypes P.sheafify).obj.obj (.op U) ≃
      (subsheafToTypes Q.sheafify).obj.obj (.op U) :=
    (f U).subtypeEquiv (hp U)
  refine ⟨NatIso.ofComponents (fun U => (g U.unop).toIso) ?_, fun _ _ _ => rfl⟩
  intro U V i
  rfl

theorem expansion_iff (F : Frame I) (e : Reduced F ≃ₗ[A ⧸ I] I.Cotangent)
    (hg : Graded F e) (n m : ℕ) (b : Fin m → A ⧸ I) (r : Fin m → Fin n → I)
    (s : T F n) :
    s = ∑ j, b j • exteriorPower.ιMulti (A ⧸ I) n (cycle F ∘ r j) ↔
    exteriorPower.map n e.toLinearMap s =
      ∑ j, b j • exteriorPower.ιMulti (A ⧸ I) n (I.toCotangent ∘ r j) := by
  rw [← ((hg.1 n).1.eq_iff (a := s)), map_sum]
  simp only [map_smul, hg.2.2]

theorem identificationThm : identification.{u} := by
  intro Z X i _ F
  choose e he using fun z => (boundary_unique (F z)).exists
  have hg (z : Z) := graded_of_boundary (F z) (e z) (he z)
  refine ⟨e,fun z => ⟨he z,hg z⟩,fun n => ?_⟩
  let f (z : Z) := exteriorPower.map n (e z).toLinearMap
  apply glue (torCharts i F n) (conormalCharts i n)
    (fun z => Equiv.ofBijective (f z) ((hg z).1 n))
  intro U s
  constructor
  · rintro ⟨V,h,m,b,r,hr,hs⟩
    refine ⟨V,h,m,b,r,hr,fun z => ?_⟩
    exact (expansion_iff _ _ (hg z.val) n m
      (fun j => Ideal.Quotient.mk _ (X.presheaf.germ V (i z.val) (h z) (b j)))
      (fun j k => ⟨X.presheaf.germ V (i z.val) (h z) (r j k), hr z j k⟩) (s z)).mp (hs z)
  · rintro ⟨V,h,m,b,r,hr,hs⟩
    refine ⟨V,h,m,b,r,hr,fun z => ?_⟩
    exact (expansion_iff _ _ (hg z.val) n m
      (fun j => Ideal.Quotient.mk _ (X.presheaf.germ V (i z.val) (h z) (b j)))
      (fun j k => ⟨X.presheaf.germ V (i z.val) (h z) (r j k), hr z j k⟩) (s z)).mpr (hs z)


/-- Any lift through the ideal sequence gives the same Tor class. -/
theorem cycle_eq (F : Frame I) (r : I) (v : Vec F.a) (hv : listForm F.a v = r.val) :
    cycle F r = (1 : A ⧸ I) ⊗ₜ[A] v := by
  obtain ⟨e,h,_⟩ := boundary_unique F
  apply e.injective
  unfold cycle
  rw [h,h]
  exact congrArg I.toCotangent (Subtype.ext ((canLift F r).choose_spec.trans hv.symm))

/-- On restriction along a ring map, express the restricted generators
in any regular coordinates of the receiving ideal. -/
theorem comparison_exists {D : Type u} [CommRing D] [Algebra A D] {L : Ideal D}
    (F : Frame I) (G : Frame L) (h : I ≤ L.comap (algebraMap A D)) :
    ∃ f : Vec (F.a.map (algebraMap A D)) →ₗ[D] Vec G.a,
      (listForm G.a).comp f = listForm (F.a.map (algebraMap A D)) := by
  apply redundant_lift
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact G.span.ge (h (F.span.le (Ideal.subset_span hs)))

/-- The Koszul chain comparison after scalar extension sends an arbitrary
lift to the intrinsic class of the restricted equation. This works also
for a change of generators over the identity and for maps into stalks. -/
theorem comparison_cycle {D : Type u} [CommRing D] [Algebra A D] {L : Ideal D}
    (F : Frame I) (G : Frame L) (h : I ≤ L.comap (algebraMap A D))
    (f : Vec (F.a.map (algebraMap A D)) →ₗ[D] Vec G.a)
    (hf : (listForm G.a).comp f = listForm (F.a.map (algebraMap A D)))
    (v : Vec F.a) :
    (1 : D ⧸ L) ⊗ₜ[D] f (listScalarCoordinates D F.a ((1 : D) ⊗ₜ[A] v)) =
      cycle G ⟨algebraMap A D (listForm F.a v), h (eqn F v).property⟩ := by
  symm
  apply cycle_eq
  rw [← LinearMap.comp_apply,hf]
  refine (LinearMap.congr_fun (listScalarCoordinates_form D F.a) ((1 : D) ⊗ₜ[A] v)).trans ?_
  rw [scalarExtensionForm_tmul,one_mul]

private theorem wedge_pure {M : Type u} [AddCommGroup M] [Module A M]
    {p q : ℕ} (a b : A) (v : Fin p → M) (w : Fin q → M) :
    exteriorPower.wedge A M p q (a • exteriorPower.ιMulti A p v)
      (b • exteriorPower.ιMulti A q w) =
    (a*b) • exteriorPower.ιMulti A (p+q) (Fin.append v w) := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm b a]
  congr 1
  apply Subtype.ext
  exact ExteriorAlgebra.ιMulti_mul_ιMulti (R := A) v w

private theorem wedge_expansion {M : Type u} [AddCommGroup M] [Module A M]
    {p q m n : ℕ} {x : ↥(⋀[A]^p M)} {y : ↥(⋀[A]^q M)}
    {c : Fin m → A} {d : Fin n → A} {r : Fin m → Fin p → M}
    {l : Fin n → Fin q → M} (a : Fin (m*n) → A) (b : Fin (m*n) → Fin (p+q) → M)
    (hx : x = ∑ j, c j • exteriorPower.ιMulti A p (r j))
    (hy : y = ∑ j, d j • exteriorPower.ιMulti A q (l j))
    (ha : ∀ j, a j = c (finProdFinEquiv.symm j).1 * d (finProdFinEquiv.symm j).2)
    (hb : ∀ j, b j = Fin.append (r (finProdFinEquiv.symm j).1) (l (finProdFinEquiv.symm j).2)) :
    exteriorPower.wedge A M p q x y = ∑ j, a j • exteriorPower.ιMulti A (p+q) (b j) := by
  rw [hx,hy,← Equiv.sum_comp (finProdFinEquiv (m := m) (n := n)),Fintype.sum_prod_type,
    map_sum (exteriorPower.wedge A M p q), LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j' _
  rw [wedge_pure,ha,hb,Equiv.symm_apply_apply]

set_option maxHeartbeats 600000 in
/-- Products of sections in the local expression model are sections,
both for the Tor model and for the exterior powers of the conormal. -/
theorem wedge_sections {Z X : Scheme.{u}} (i : Z ⟶ X)
    (M : ∀ _ : Z, Type u) [∀ z, AddCommGroup (M z)]
    [∀ z, Module (_ ⧸ J i z) (M z)] (g : ∀ z, J i z → M z)
    (p q : ℕ) (U : Z.Opens)
    (s : ∀ z : U, ↥(⋀[_ ⧸ J i z.val]^p (M z.val)))
    (t : ∀ z : U, ↥(⋀[_ ⧸ J i z.val]^q (M z.val)))
    (hs : (expressions i M g p).sheafify.pred s)
    (ht : (expressions i M g q).sheafify.pred t) :
    (expressions i M g (p+q)).sheafify.pred
      (fun z : U => exteriorPower.wedge _ _ p q (s z) (t z)) := by
  refine PrelocalPredicate.sheafify_inductionOn₂' (expressions i M g p)
    (expressions i M g q) (expressions i M g (p+q))
    (fun {z} x y => exteriorPower.wedge (_ ⧸ J i z) (M z) p q x y) ?_ hs ht
  rintro V W a b ⟨P,hP,m,c,r,hr,ha⟩ ⟨Q,hQ,n,d,l,hl,hb⟩
  let H := P ⊓ Q
  let u := X.presheaf.map (homOfLE (show H ≤ P from inf_le_left)).op
  let v := X.presheaf.map (homOfLE (show H ≤ Q from inf_le_right)).op
  let k (z : (V ⊓ W : Z.Opens)) : i z.val ∈ H :=
    ⟨hP ⟨z.val,z.property.1⟩,hQ ⟨z.val,z.property.2⟩⟩
  let e := (finProdFinEquiv (m := m) (n := n)).symm
  let R (j : Fin (m*n)) := Fin.append (fun x => u (r (e j).1 x)) (fun x => v (l (e j).2 x))
  have hR (z : (V ⊓ W : Z.Opens)) (j : Fin (m*n)) (x : Fin (p+q)) :
      X.presheaf.germ H (i z.val) (k z) (R j x) ∈ J i z.val := by
    induction x using Fin.addCases with
    | left x =>
      simp only [R,Fin.append_left,u,Presheaf.germ_res_apply]
      exact hr ⟨z.val,z.property.1⟩ _ _
    | right x =>
      simp only [R,Fin.append_right,v,Presheaf.germ_res_apply]
      exact hl ⟨z.val,z.property.2⟩ _ _
  refine ⟨H,k,m*n,fun j => u (c (e j).1) * v (d (e j).2),R,hR,fun z => ?_⟩
  refine wedge_expansion _ _ (ha ⟨z.val,z.property.1⟩) (hb ⟨z.val,z.property.2⟩) ?_ ?_
  · intro j
    simp only [map_mul,u,v,Presheaf.germ_res_apply,e]
  · intro j
    funext x
    induction x using Fin.addCases with
    | left x => simp only [Fin.append_left,R,u,Presheaf.germ_res_apply,e]
    | right x => simp only [Fin.append_right,R,v,Presheaf.germ_res_apply,e]


private theorem tensor_scalar {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (a : R) (x : M) :
    (1 : S) ⊗ₜ[R] (a • x) = algebraMap R S a • ((1 : S) ⊗ₜ[R] x) := by
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul' (algebraMap R S a), smul_eq_mul, mul_one, TensorProduct.smul_tmul' a, Algebra.smul_def, mul_one]

private theorem mapped {D : Type u} [CommRing D] [Algebra A D] {L : Ideal D}
    (F : Frame I) (G : Frame L) (hg : G.a = F.a.map (algebraMap A D))
    (h : I ≤ L.comap (algebraMap A D)) :
    letI := (Ideal.quotientMap L (algebraMap A D) h).toAlgebra
    ∃ e : ((D ⧸ L) ⊗[A ⧸ I] Reduced F) ≃ₗ[D ⧸ L] Reduced G,
      ∀ r : I, e ((1 : D ⧸ L) ⊗ₜ[A ⧸ I] cycle F r) =
        cycle G ⟨algebraMap A D r.val,h r.property⟩ := by
  letI := (Ideal.quotientMap L (algebraMap A D) h).toAlgebra
  let b := Pi.basisFun A (Fin F.a.length)
  let c := Pi.basisFun D (Fin G.a.length)
  let σ := finCongr (show F.a.length = G.a.length by simp [hg])
  let e := ((b.baseChange (A ⧸ I)).baseChange (D ⧸ L)).equiv (c.baseChange (D ⧸ L)) σ
  refine ⟨e,fun r => ?_⟩
  let v := (canLift F r).choose
  let a (j) := b.repr v j
  let w := ∑ j, algebraMap A D (a j) • c (σ j)
  have hw : listForm G.a w = algebraMap A D r.val := by
    conv_rhs => rw [← show listForm F.a v = r.val from (canLift F r).choose_spec, ← b.sum_repr v]
    simp only [w,map_sum,map_smul,smul_eq_mul,map_mul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [b,c,listForm_basis]
    simp [σ,hg]
  rw [cycle_eq G _ w hw,cycle_eq F r v (canLift F r).choose_spec]
  conv_lhs => rw [← b.sum_repr v]
  simp only [w,TensorProduct.tmul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [tensor_scalar,tensor_scalar,map_smul,tensor_scalar]
  change Ideal.Quotient.mk L (algebraMap A D (a j)) •
    e ((1 : D ⧸ L) ⊗ₜ[A ⧸ I] ((1 : A ⧸ I) ⊗ₜ[A] b j)) = _
  rw [← Module.Basis.baseChange_apply,← Module.Basis.baseChange_apply]
  unfold e
  rw [Module.Basis.equiv_apply,Module.Basis.baseChange_apply]
  rfl

private def powerEquiv {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (e : M ≃ₗ[A] N) (n : ℕ) :
    (⋀[A]^n M) ≃ₗ[A] (⋀[A]^n N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap) (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp,show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id from
          LinearMap.ext e.apply_symm_apply,exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp,show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id from
          LinearMap.ext e.symm_apply_apply,exteriorPower.map_id])

theorem boundary_cycle (F : Frame I) {e} (h : Boundary F e) (r : I) :
    e (cycle F r) = I.toCotangent r := by
  unfold cycle
  rw [h]
  exact congrArg I.toCotangent (Subtype.ext (canLift F r).choose_spec)

theorem changeFrame (F G : Frame I) :
    ∃ e : Reduced F ≃ₗ[A ⧸ I] Reduced G, ∀ r, e (cycle F r) = cycle G r := by
  obtain ⟨e,he,_⟩ := boundary_unique F
  obtain ⟨f,hf,_⟩ := boundary_unique G
  refine ⟨e.trans f.symm,fun r => f.injective ?_⟩
  rw [LinearEquiv.trans_apply,f.apply_symm_apply,boundary_cycle F he,boundary_cycle G hf]

private theorem wedge_scalar {R M N : Type u} [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module R N]
    (l : (R ⊗[A] M) ≃ₗ[R] N) (p q : ℕ) (x : ⋀[A]^p M) (y : ⋀[A]^q M) :
    (powerEquiv l (p+q)) (exteriorPowerScalarEquiv R (p+q)
      ((1 : R) ⊗ₜ[A] exteriorPower.wedge A M p q x y)) =
    exteriorPower.wedge R N p q
      (powerEquiv l p (exteriorPowerScalarEquiv R p ((1 : R) ⊗ₜ[A] x)))
      (powerEquiv l q (exteriorPowerScalarEquiv R q ((1 : R) ⊗ₜ[A] y))) := by
    apply Subtype.ext
    change (exteriorPower.map _ l.toLinearMap (exteriorPowerScalarEquiv R (p+q)
      ((1 : R) ⊗ₜ[A] exteriorPower.wedge A _ p q x y))).val =
      (exteriorPower.map _ l.toLinearMap (exteriorPowerScalarEquiv R p ((1 : R) ⊗ₜ[A] x))).val *
      (exteriorPower.map _ l.toLinearMap (exteriorPowerScalarEquiv R q ((1 : R) ⊗ₜ[A] y))).val
    simp only [exteriorPower.coe_map,exteriorPowerScalarEquiv_coe]
    rw [← map_mul,← map_mul]
    change _ = ExteriorAlgebra.map l.toLinearMap (ExteriorAlgebra.baseChangeEquiv A M R
      (((1 : R) ⊗ₜ[A] x.val) * ((1 : R) ⊗ₜ[A] y.val)))
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    rfl

variable {Z X : Scheme.{u}} {i : Z ⟶ X} {V : X.Opens}
namespace Chart
variable (D : Chart i V) (F : Frames i)

set_option maxHeartbeats 800000 in
theorem transport (z : Z) (h : i z ∈ V) :
    ∃ f, D.Compatible F z h f := by
  let g := (X.presheaf.germ V (i z) h).hom
  letI := g.toAlgebra
  let S := X.presheaf.stalk (i z)
  have hs : listIdeal (D.frame.a.map g) = J i z := by
    rw [← D.ideal z h]
    conv_rhs => arg 2; rw [← D.frame.span]
    unfold listIdeal
    rw [Ideal.map_span]
    congr 1
    ext
    exact List.mem_map
  let G : Frame (J i z) := ⟨D.frame.a.map g, by
    apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal ?_).mpr
    · have := D.affine.isLocalization_stalk ⟨i z,h⟩
      exact D.frame.reg.toIsWeaklyRegular.of_isLocalization S
        (D.affine.primeIdealOf ⟨i z,h⟩).asIdeal.primeCompl
    · intro r hr
      exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (i.stalkMap z).hom)
        (hs.le (Ideal.subset_span hr)),hs⟩
  let R := S ⧸ J i z
  letI := (D.residue z h).toAlgebra
  obtain ⟨e,he⟩ := mapped D.frame G rfl (fun r hr => (D.send z h ⟨r,hr⟩).property)
  obtain ⟨d,hd⟩ := changeFrame G (F z)
  let l : (R ⊗[D.B] Reduced D.frame) ≃ₗ[R] Reduced (F z) := e.trans d
  let f (n : ℕ) : D.Transport F z h n :=
    (exteriorPowerScalarEquiv R n).trans (powerEquiv l n)
  refine ⟨f,?_,?_⟩
  · intro n r
    change exteriorPower.map n l.toLinearMap (exteriorPowerScalarEquiv R n
      ((1 : R) ⊗ₜ[D.B] exteriorPower.ιMulti D.B n (cycle D.frame ∘ r))) = _
    rw [exteriorPowerScalarEquiv_ιMulti,one_smul,exteriorPower.map_apply_ιMulti]
    congr 1
    funext j
    exact (congrArg d (he (r j))).trans (hd _)
  · exact wedge_scalar l

private theorem spread {P : X.Opens} (z : Z) (hz : i z ∈ V) (hp : i z ∈ P)
    (r : Γ(X,P)) (hr : X.presheaf.germ P (i z) hp r ∈ J i z) :
    ∃ (a : D.I) (W : X.Opens) (_ : i z ∈ W) (c : Γ(X,W)),
      ∀ (y : Z) (hy : i y ∈ W) (hv : i y ∈ V) (ht : i y ∈ P),
        X.presheaf.germ P (i y) ht r =
          X.presheaf.germ W (i y) hy c * (D.send y hv a).val := by
  let g := X.presheaf.germ V (i z) hz
  letI := g.hom.toAlgebra
  have := D.affine.isLocalization_stalk ⟨i z,hz⟩
  let M := (D.affine.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl
  rw [← D.ideal z hz] at hr
  obtain ⟨⟨a,d⟩,hd⟩ := (IsLocalization.mem_map_algebraMap_iff M
    (X.presheaf.stalk (i z)) (I := D.I)).mp hr
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp
    (IsLocalization.map_units (X.presheaf.stalk (i z)) d)
  obtain ⟨Q,hq,c,hc⟩ := X.presheaf.exists_germ_eq t
  let H := Q ⊓ V
  let u := X.presheaf.map (homOfLE (show H ≤ Q from inf_le_left)).op
  let v := X.presheaf.map (homOfLE (show H ≤ V from inf_le_right)).op
  have hh : i z ∈ H := ⟨hq,hz⟩
  have eq : X.presheaf.germ P (i z) hp r =
      X.presheaf.germ H (i z) hh (u c * v a.val) := by
    unfold u v
    rw [map_mul,Presheaf.germ_res_apply,Presheaf.germ_res_apply,hc]
    change _ = t * algebraMap Γ(X,V) (X.presheaf.stalk (i z)) a.val
    change _ * algebraMap Γ(X,V) (X.presheaf.stalk (i z)) d.val =
      algebraMap Γ(X,V) (X.presheaf.stalk (i z)) a.val at hd
    rw [← hd,mul_comm t, mul_assoc,ht,mul_one]
  obtain ⟨W,hw,j,k,hjk⟩ := X.presheaf.germ_eq _ hp (show i z ∈ H from ⟨hq,hz⟩)
    r (u c * v a.val) eq
  refine ⟨a,Q ⊓ W,⟨hq,hw⟩,X.presheaf.map (homOfLE inf_le_left).op c,?_⟩
  intro y hy hv ht'
  have h' := congrArg (X.presheaf.germ W (i y) hy.2) hjk
  simp only [Presheaf.germ_res_apply,map_mul,u,v] at h'
  rw [Presheaf.germ_res_apply]
  exact h'

private theorem expand (G : Frame I) (n : ℕ) :
    ∃ (l : ℕ) (r : Fin l → Fin n → I), ∀ x : T G n, ∃ b : Fin l → A,
      x = ∑ j, Ideal.Quotient.mk I (b j) •
        exteriorPower.ιMulti (A ⧸ I) n (cycle G ∘ r j) := by
  classical
  let a := Pi.basisFun A (Fin G.a.length)
  let b := a.baseChange (A ⧸ I)
  let c := b.exteriorPower n
  let σ := Fintype.equivFin (Set.powersetCard (Fin G.a.length) n)
  let r (j) (k : Fin n) := eqn G (a (Set.powersetCard.ofFinEmbEquiv.symm (σ.symm j) k))
  refine ⟨_,r,fun x => ?_⟩
  choose t ht using fun j => Ideal.Quotient.mk_surjective (c.repr x (σ.symm j))
  refine ⟨t,?_⟩
  conv_lhs => rw [← c.sum_repr x, ← Equiv.sum_comp σ.symm]
  apply Finset.sum_congr rfl
  intro j _
  rw [ht]
  congr 1
  rw [show c = b.exteriorPower n from rfl,exteriorPower.basis_apply]
  unfold exteriorPower.ιMulti_family
  congr 1
  funext k
  simp only [Function.comp_apply,b,Module.Basis.baseChange_apply]
  exact (cycle_eq G _ _ rfl).symm

private theorem cycle_mul (G : Frame I) (r t : I) (a : A) (h : r.val = a * t.val) :
    cycle G r = Ideal.Quotient.mk I a • cycle G t := by
  obtain ⟨e,he,_⟩ := boundary_unique G
  apply e.injective
  rw [map_smul,boundary_cycle G he,boundary_cycle G he]
  change I.toCotangent r = a • I.toCotangent t
  rw [← map_smul]
  exact congrArg I.toCotangent (Subtype.ext h)


private theorem eval_sum {R S M N : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {l : ℕ} (e : (S ⊗[R] M) ≃ₗ[S] N) (a : Fin l → R) (x : Fin l → M)
    (y : Fin l → N) (h : ∀ j, e ((1 : S) ⊗ₜ[R] x j) = y j) :
    e ((1 : S) ⊗ₜ[R] (∑ j, a j • x j)) = ∑ j, algebraMap R S (a j) • y j := by
  rw [TensorProduct.tmul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [tensor_scalar,map_smul,h]
variable (f : ∀ z h n, D.Transport F z h n)
  (hf : ∀ z h, D.Compatible F z h (f z h))

include hf in
private theorem image_sum (z : Z) (h : i z ∈ V) (n l : ℕ) (r : Fin l → Fin n → D.I)
    (a : Fin l → Γ(X,V)) :
    D.atPoint (F := F) (f z h n)
      (∑ j, Ideal.Quotient.mk D.I (a j) • exteriorPower.ιMulti D.B n (cycle D.frame ∘ r j)) =
    ∑ j, Ideal.Quotient.mk (J i z) (X.presheaf.germ V (i z) h (a j)) •
      exteriorPower.ιMulti (_ ⧸ J i z) n (cycle (F z) ∘ D.send z h ∘ r j) := by
  letI := (D.residue z h).toAlgebra
  exact eval_sum (R := D.B) (S := _ ⧸ J i z) (f z h n) (fun j => Ideal.Quotient.mk D.I (a j))
    (fun j => exteriorPower.ιMulti D.B n (cycle D.frame ∘ r j)) _ (fun j => (hf z h).1 n (r j))

private theorem factor (G : Frame I) (n : ℕ) (r t : Fin n → I)
    (b : A) (c : Fin n → A) (x : T G n)
    (h : ∀ j, (r j).val = c j * (t j).val)
    (hx : x = exteriorPower.ιMulti (A ⧸ I) n (cycle G ∘ t)) :
    Ideal.Quotient.mk I b • exteriorPower.ιMulti (A ⧸ I) n (cycle G ∘ r) =
    Ideal.Quotient.mk I (b * ∏ j, c j) • x := by
  rw [hx,map_mul,map_prod,mul_smul,← AlternatingMap.map_smul_univ]
  exact congrArg (fun y => Ideal.Quotient.mk I b • exteriorPower.ιMulti (A ⧸ I) n y)
    (funext fun j => cycle_mul G (r j) (t j) (c j) (h j))

set_option maxHeartbeats 800000 in
include hf in
theorem toAssociated (n : ℕ) (U : Z.Opens) (hu : ∀ z : U, i z.val ∈ V)
    (s : ∀ z : U, T (F z.val) n) (hs : (torCharts i F n).sheafify.pred s) :
    D.associated F f n U hu s := by
  intro z
  obtain ⟨W,hw,j,P,hp,m,b,r,hr,he⟩ := hs z
  choose a Q hQ c hc using fun k t =>
    D.spread z.val (hu z) (hp ⟨z.val,hw⟩) (r k t) (hr ⟨z.val,hw⟩ k t)
  let H := P ⊓ ⨅ k, ⨅ t, Q k t
  have hH : i z.val ∈ H := by
    refine ⟨hp ⟨z.val,hw⟩,?_⟩
    change i z.val ∈ ((↑(⨅ k, ⨅ t, Q k t : X.Opens)) : Set X)
    simp only [Opens.coe_iInf,Set.mem_iInter]
    exact hQ
  let u := X.presheaf.map (homOfLE (show H ≤ P from inf_le_left)).op
  have hq (k t) : H ≤ Q k t := inf_le_right.trans ((iInf_le _ k).trans (iInf_le _ t))
  let d (k t) := X.presheaf.map (homOfLE (hq k t)).op (c k t)
  let W' := W ⊓ i ⁻¹ᵁ H
  let j' : W' ⟶ U := homOfLE inf_le_left ≫ j
  have hw' (w : W') : w.val ∈ W := w.property.1
  have hh' (w : W') : i w.val ∈ H := w.property.2
  refine ⟨W',⟨hw,hH⟩,j',H,fun w => (hh' w),m,
    fun k => u (b k) * ∏ t, d k t,
    fun k => exteriorPower.ιMulti D.B n (cycle D.frame ∘ a k),fun w => ?_⟩
  refine (he ⟨w.val,hw' w⟩).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  let g := X.presheaf.germ H (i w.val) (hh' w)
  let v := hu (j' w)
  have eq : g (u (b k) * ∏ t, d k t) =
      X.presheaf.germ P (i w.val) (hp ⟨w.val,hw' w⟩) (b k) * ∏ t, g (d k t) := by
    unfold g u
    rw [map_mul,map_prod,Presheaf.germ_res_apply]
  refine (factor (F w.val) n (fun t => ⟨_,hr ⟨w.val,hw' w⟩ k t⟩)
    (D.send w.val v ∘ a k) _ (fun t => g (d k t)) _ ?_ ((hf w.val v).1 n (a k))).trans ?_
  · intro t
    exact (hc k t w.val (hq k t (hh' w)) v (hp ⟨w.val,hw' w⟩)).trans
      (congrArg (fun x => x * (D.send w.val v (a k t)).val)
        (X.presheaf.germ_res_apply (homOfLE (hq k t)) (i w.val) (hh' w) (c k t)).symm)
  · exact congrArg (fun x => Ideal.Quotient.mk (J i w.val) x •
      D.atPoint (F := F) (f w.val v n)
        (exteriorPower.ιMulti D.B n (cycle D.frame ∘ a k))) eq.symm

set_option maxHeartbeats 600000 in
include hf in
theorem ofAssociated (n : ℕ) (U : Z.Opens) (hu : ∀ z : U, i z.val ∈ V)
    (s : ∀ z : U, T (F z.val) n) (hs : D.associated F f n U hu s) :
    (torCharts i F n).sheafify.pred s := by
  intro z
  obtain ⟨W,hw,j,P,hp,m,b,x,he⟩ := hs z
  obtain ⟨l,r,hex⟩ := expand D.frame n
  choose a ha using fun k => hex (x k)
  let H := P ⊓ V
  let u := X.presheaf.map (homOfLE (show H ≤ P from inf_le_left)).op
  let v := X.presheaf.map (homOfLE (show H ≤ V from inf_le_right)).op
  let σ := (finProdFinEquiv (m := m) (n := l)).symm
  have hH (w : W) : i w.val ∈ H := ⟨hp w,hu (j w)⟩
  have hr (w : W) (k : Fin (m*l)) (t : Fin n) :
      X.presheaf.germ H (i w.val) (hH w) (v (r (σ k).2 t).val) ∈ J i w.val := by
    unfold v
    rw [Presheaf.germ_res_apply]
    exact (D.send w.val (hu (j w)) _).property
  refine ⟨W,hw,j,H,hH,m*l,fun k => u (b (σ k).1) * v (a (σ k).1 (σ k).2),
    fun k t => v (r (σ k).2 t).val,hr,fun w => ?_⟩
  refine (he w).trans ?_
  conv_rhs => rw [← Equiv.sum_comp σ.symm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [ha,D.image_sum F f hf w.val (hu (j w)) n l r (a k),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Equiv.apply_symm_apply,map_mul,u,v,Presheaf.germ_res_apply,mul_smul]
  congr 2

end Chart

theorem comparisonThm : comparison.{u} := by
  intro Z X i _ F V D
  choose f hf using D.transport F
  exact ⟨f,hf,fun n U hu s => ⟨D.toAssociated F f hf n U hu s,
    D.ofAssociated F f hf n U hu s⟩⟩

end GeoVolumeTwo.DgSelf
