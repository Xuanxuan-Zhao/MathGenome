import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottGridExcision

noncomputable section
namespace IndexGeometry.GEO12.Support.BottGridExcision.ModelsSpec
open CompactProduct LiftBundleGeometry BottGridCharacter Vertical D01_03
open Equivariant.Relative
open scoped _root_.Manifold ContDiff InnerProductSpace TensorProduct
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

def grid : Prop :=
  ∀ {d : BundleData} {J : ProductAction d} {c : Corners d} (p : Grid c)
    (Z : LinearAction J.z c.fourth.total),
    TensorAction c.fourth J.i J.globalChart J.e' J.f' Z J.product →
    Intertwines J.e' J.e c.a.op → Intertwines J.f' J.f c.b.op →
    p.Result → Nonempty (GridSeam J p Z)

def cot {U : Manifold} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,V)⟯ V) (x : U) (η : V) : Cotangent U x :=
  (metricDual V η).toLinearMap.comp (mfderiv U.model 𝓘(ℝ,V) f x).toLinearMap

def charts : Prop :=
  ∀ {X Y : Manifold} {V₁ V₂ : Type}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (_ : X ≃ₘ^∞⟮X.model,𝓘(ℝ,V₁)⟯ V₁) (_ : Y ≃ₘ^∞⟮Y.model,𝓘(ℝ,V₂)⟯ V₂),
    ∃ U : Manifold, Nonempty (U ≃ₘ^∞⟮U.model,X.model.prod Y.model⟯ (X × Y))

def product : Prop :=
  ∀ {d : BundleData} (J : ProductAction d),
  ∃ H : (d.X × d.F) ≃ₘ^∞⟮d.X.model.prod d.F.model,d.M.model⟯ d.M,
  (∀ q, H q = d.Z.enter J.i q) ∧ (∀ x, H.symm x = d.Z.leave J.i x) ∧
  ∀ {X Y L : Manifold} (e : L ≃ₘ^∞⟮L.model,X.model.prod Y.model⟯ (X × Y))
    (a : D01_02.Inclusion X d.X) (b : D01_02.Inclusion Y d.F),
  ∃ (i : D01_02.Inclusion L d.M)
    (hi : ∀ x, i.f x = d.Z.enter J.i (a.f (e x).1,b.f (e x).2)),
  (∀ (u : BaseAction J.group X) (v : BaseAction J.group Y),
    (∀ g x, a.f (u.act g x) = J.x.act g (a.f x)) →
    (∀ g y, b.f (v.act g y) = J.y.act g (b.f y)) →
    ∀ g x, i.f (e.symm (u.act g (e x).1,v.act g (e x).2)) = J.z.act g (i.f x)) ∧
  ∀ {V₁ V₂ V : Type}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f : X ≃ₘ^∞⟮X.model,𝓘(ℝ,V₁)⟯ V₁) (g : Y ≃ₘ^∞⟮Y.model,𝓘(ℝ,V₂)⟯ V₂)
    (A : (V₁ × V₂) ≃ₗ[ℝ] V),
  ∃ F : L ≃ₘ^∞⟮L.model,𝓘(ℝ,V)⟯ V, (∀ x, F x = A (f (e x).1,g (e x).2)) ∧
  (∀ {K : CompactGroup} (u : BaseAction K X) (v : BaseAction K Y)
    {j₁ : K.G →* (V₁ ≃ₗᵢ[ℝ] V₁)} {j₂ : K.G →* (V₂ ≃ₗᵢ[ℝ] V₂)}
    {j : K.G →* (V ≃ₗᵢ[ℝ] V)},
    (∀ k x, f (u.act k x) = j₁ k (f x)) → (∀ k y, g (v.act k y) = j₂ k (g y)) →
    (∀ k x y, A (j₁ k x,j₂ k y) = j k (A (x,y))) →
    ∀ k x, F (e.symm (u.act k (e x).1,v.act k (e x).2)) = j k (F x)) ∧
  ((∀ x y, ⟪A x,A y⟫_ℝ = ⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ) →
  ∀ x ξ η,
    let l := a.f (e x).1
    let m := b.f (e x).2
    let ζ : Cotangent d.M (d.Z.enter J.i (l,m)) :=
      (hi x) ▸ Excision.push i x (cot F x (A (ξ,η)))
    HorizontalCov d.Z J.i l m ζ = Excision.push a (e x).1 (cot f (e x).1 ξ) ∧
    VerticalCov d.Z (d.P.sec J.i l) m ζ = Excision.push b (e x).2 (cot g (e x).2 η))

def parity (r : ℕ) (z : ℂ) := LinearMap.ker
  ((grading r).toLinearMap - z • (LinearMap.id : Fiber r →ₗ[ℂ] Fiber r))
variable {m n : ℕ}
abbrev Pair (m n : ℕ) (z : ℂ) :=
  ((parity m 1) ⊗[ℂ] (parity n z)) × ((parity m (-1)) ⊗[ℂ] (parity n (-z)))

def combine (m n : ℕ) (z : ℂ) : Pair m n z →ₗ[ℂ] (Fiber m ⊗[ℂ] Fiber n) :=
  (TensorProduct.map (parity m 1).subtype (parity n z).subtype).coprod
    (TensorProduct.map (parity m (-1)).subtype (parity n (-z)).subtype)

abbrev Even (m : ℕ) := parity m 1
abbrev Odd (m : ℕ) := parity m (-1)

def up (B : Op m) (h : ∀ w, grading m (B w) = -(B (grading m w))) :
    Even m →ₗ[ℂ] Odd m :=
  (B.toLinearMap.comp (Even m).subtype).codRestrict _ (by
    intro w
    have hw : grading m w.val = (1:ℂ) • w.val := sub_eq_zero.mp w.property
    apply sub_eq_zero.mpr
    change grading m (B w.val) = (-1:ℂ) • B w.val
    rw [h,hw,one_smul,neg_one_smul])

def down (B : Op m) (h : ∀ w, grading m (B w) = -(B (grading m w))) :
    Odd m →ₗ[ℂ] Even m :=
  (B.toLinearMap.comp (Odd m).subtype).codRestrict _ (by
    intro w
    have hw : grading m w.val = (-1:ℂ) • w.val := sub_eq_zero.mp w.property
    apply sub_eq_zero.mpr
    change grading m (B w.val) = (1:ℂ) • B w.val
    rw [h,hw,neg_one_smul,map_neg,neg_neg,one_smul])

def block (B : Op m) (C : Op n)
    (hb : ∀ w, grading m (B w) = -(B (grading m w)))
    (hc : ∀ w, grading n (C w) = -(C (grading n w))) :
    Block (Even m ⊗[ℂ] Even n) (Odd m ⊗[ℂ] Odd n)
      (Odd m ⊗[ℂ] Even n) (Even m ⊗[ℂ] Odd n) :=
  ⟨TensorProduct.map (up B hb) LinearMap.id,TensorProduct.map (down B hb) LinearMap.id,
   TensorProduct.map LinearMap.id (up C hc),TensorProduct.map LinearMap.id (down C hc)⟩

abbrev Target (m n : ℕ) :=
  (Odd m ⊗[ℂ] Even n) × (Even m ⊗[ℂ] Odd n)

def swap (m n : ℕ) : Target m n ≃ₗ[ℂ] Pair m n (-1) :=
  (LinearEquiv.prodComm ℂ _ _).trans ((LinearEquiv.refl ℂ _).prodCongr
    (TensorProduct.congr (LinearEquiv.refl ℂ _) (LinearEquiv.ofEq _ _ (by
      change parity n 1 = parity n (-(-1))
      rw [neg_neg]))))

def out (m n : ℕ) : Target m n →ₗ[ℂ] (Fiber m ⊗[ℂ] Fiber n) :=
  (combine m n (-1)).comp (swap m n).toLinearMap

def covers {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin r) ℝ V) {K : CompactGroup} (j : K.G →* (V ≃ₗᵢ[ℝ] V))
    (R : Equivariant.Action K.G (Fiber r)) : Prop :=
  ∀ k, R k (EuclideanSpace.single ∅ 1) = EuclideanSpace.single ∅ 1 ∧
    (∀ y ξ w, R k (bott e y ξ w) = bott e (j k y) (j k ξ) (R k w)) ∧
    ∀ w, grading r (R k w) = R k (grading r w)

def model : Prop :=
  ∀ {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (e : OrthonormalBasis (Fin r) ℝ V)
    {K : CompactGroup} (j : K.G →* (V ≃ₗᵢ[ℝ] V)) (_hj : SmoothOrth (K := K) j)
    {U : Manifold} [MulAction K.G U] [ContMDiffSMul K.G.model U.model ∞ K.G U]
    (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,V)⟯ V), (∀ (k : K.G) x, f (k • x) = j k (f x)) →
  ∃ (D C : Psi.Summand U) (a : Equivariant.SummandAction (G := K.G) K.G.model D)
    (b : Equivariant.SummandAction (G := K.G) K.G.model C) (p : Seam a b)
    (E : ∀ x, D.fiber x →ₗ[ℂ] Fiber r) (F : ∀ x, C.fiber x →ₗ[ℂ] Fiber r)
    (R : Equivariant.Action K.G (Fiber r)),
    traceModel e (K := K) j p ∧ p.K = {x | f x = 0} ∧ frame D E 1 ∧ frame C F (-1) ∧
    covers (K := K) e j R ∧
    (∀ k x v, E x (a.act k x v) = R k (E _ v)) ∧
    (∀ k x v, F x (b.act k x v) = R k (F _ v)) ∧
    (∀ x l η v, F x (p.s l x (cot f x η) v) = bott e (f x) ((l / ‖η‖) • η) (E x v)) ∧
    ∀ {m n : ℕ} {V₁ V₂ : Type}
      [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
      [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
      (e₁ : OrthonormalBasis (Fin m) ℝ V₁) (e₂ : OrthonormalBasis (Fin n) ℝ V₂)
      (A : (V₁ × V₂) ≃ₗ[ℝ] V)
      {j₁ : K.G →* (V₁ ≃ₗᵢ[ℝ] V₁)} {j₂ : K.G →* (V₂ ≃ₗᵢ[ℝ] V₂)},
      (∀ k x y, A (j₁ k x,j₂ k y) = j k (A (x,y))) → Comparison A →
    ∃ (P : Equivariant.Action K.G (Fiber m)) (Q : Equivariant.Action K.G (Fiber n))
      (T : (Fiber m ⊗[ℂ] Fiber n) ≃ₗ[ℂ] Fiber r)
      (S : ∀ x, Pair m n 1 ≃ₗ[ℂ] D.fiber x) (H : ∀ x, Target m n ≃ₗ[ℂ] C.fiber x),
      covers (K := K) e₁ j₁ P ∧ covers (K := K) e₂ j₂ Q ∧
      (∀ u v, grading r (T (u ⊗ₜ[ℂ] v)) = T (grading m u ⊗ₜ[ℂ] grading n v)) ∧
      (∀ k u v, R k (T (u ⊗ₜ[ℂ] v)) = T (P k u ⊗ₜ[ℂ] Q k v)) ∧
      (∀ x v, E x (S x v) = T (combine m n 1 v)) ∧
      (∀ x v, F x (H x v) = T (out m n v)) ∧
      ∀ x y z, f x = A (y,z) → ∀ (l : ℝ) ξ η,
        let s := l / ‖A (ξ,η)‖
        let B := bott e₁ y (s • ξ)
        let G := bott e₂ z (s • η)
        ∃ (hb : ∀ w, grading m (B w) = -(B (grading m w)))
          (hg : ∀ w, grading n (G w) = -(G (grading n w))),
          ∀ v, p.s l x (cot f x (A (ξ,η))) (S x v) = H x ((block B G hb hg).graded v)

end IndexGeometry.GEO12.Support.BottGridExcision.ModelsSpec
