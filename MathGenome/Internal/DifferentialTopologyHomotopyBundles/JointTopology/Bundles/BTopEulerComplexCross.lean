import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopEulerComplexCross
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory P202Specs.LocalOrientation P202Specs.RelativeSingularChains
namespace JointTopology.Characteristic
open BOrientationSpec DiskSpec LinearSignSpec DiskProduct
universe w
namespace ComplexCross
variable {p q n : ℕ}

def split (p q : ℕ) : E (p+q) ≃L[ℝ] E p × E q :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (WithLp.toLp 2 (fun i => z (Fin.castAdd q i)),
      WithLp.toLp 2 (fun j => z (Fin.natAdd p j)))
    invFun := fun z => WithLp.toLp 2 (Fin.append (⇑z.1) (⇑z.2))
    left_inv := fun z => congrArg (WithLp.toLp 2) (Fin.append_castAdd_natAdd (f := z.ofLp))
    right_inv := by
      intro z
      apply Prod.ext
      · exact PiLp.ext fun i => Fin.append_left z.1.ofLp z.2.ofLp i
      · exact PiLp.ext fun i => Fin.append_right z.1.ofLp z.2.ofLp i
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

variable {A B : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
  [TopologicalSpace B] [AddCommGroup B] [Module ℝ B]

def combine (h : p + q = n) (b : E p ≃L[ℝ] A) (c : E q ≃L[ℝ] B) :
    E n ≃L[ℝ] A × B :=
  h ▸ (split p q).trans (b.prodCongr c)

lemma positive (h : p + q = n) (b : E p ≃L[ℝ] A) (c : E q ≃L[ℝ] B)
    (r : radial_type) (z : relativeHomology ℤ ℤ (localPair (A × B) 0) n)
    (hz : Represents ℤ (localPair (A × B) 0)
      (cross ℤ (radialFrameChain r b) (radialFrameChain r c))
      (cast (congrArg (fun k : ℕ => ↥(relativeHomology ℤ ℤ
        (localPair (A × B) 0) (k : ℤ))) h.symm) z)) :
    Oriented ℤ (combine h b c) 1 z := by
  cases h
  intro f hf
  obtain ⟨y,hy,hy'⟩ := ((ordered ℤ p q).2.2 _ _ f
    (r p).choose_spec (r q).choose_spec hf).2.2
  let d := combine (n := p+q) rfl b c
  have ha := represents_push ℤ (induced d) hy
  have hb := represents_push ℤ (induced d) hy'
  let merge : prodPair (localPair A 0) (localPair B 0) ⟶ localPair (A × B) 0 :=
    ⟨𝟙 _, by
      rintro u (h|h) e
      · exact h (congrArg Prod.fst e)
      · exact h (congrArg Prod.snd e)⟩
  have hi (s : P202Specs.SingularChains.Chains ℤ (TopCat.of (A × B)) (p+q)) :
      DiskSpec.push ℤ merge s = s := by
    change ((P202Specs.SingularChains.chainFunctor ℤ ℤ).map (𝟙 (TopCat.of (A × B)))).f _ s = s
    rw [CategoryTheory.Functor.map_id]
    rfl
  have eq : joinLocal p q ≫ induced d =
      prodMap (induced b) (induced c) ≫ merge := by
    apply PairMap.ext
    ext u
    exact congrArg (b.prodCongr c) ((split p q).apply_symm_apply u)
  rw [← push_comp, Category.assoc, eq, ← Category.assoc, prodMap_comp,
    push_comp, hi, push_cross] at ha
  unfold radialFrameChain at hz
  simp only [push_comp] at ha hz
  have he : (relativeHomologyFunctor ℤ ℤ (↑(p+q : ℕ))).map (induced d) y = z := by
    obtain ⟨_,e⟩ := ha
    obtain ⟨_,t⟩ := hz
    exact e.symm.trans t
  rw [he] at hb
  unfold orientedChain
  rw [Units.val_one, one_smul, ← Category.assoc, push_comp]
  exact hb

def coeff {a : ℕ} (h : n = 2*a) (z : E n) (i : Fin a) : ℂ :=
  (z ⟨2*i.val, by omega⟩ : ℂ) + Complex.I * z ⟨2*i.val+1, by omega⟩

lemma basisSum {a b m : ℕ} [Module ℂ A] [Module ℂ B]
    (hp : p = 2*a) (hq : q = 2*b) (hm : a+b = m) (hn : n = 2*m)
    (h : p+q = n) (u : Module.Basis (Fin a) ℂ A) (v : Module.Basis (Fin b) ℂ B)
    (f : E p ≃L[ℝ] A) (g : E q ≃L[ℝ] B)
    (hf : ∀ z, f z = ∑ i, coeff hp z i • u i)
    (hg : ∀ z, g z = ∑ i, coeff hq z i • v i) :
    ∃ w : Module.Basis (Fin m) ℂ (A × B), ∀ z,
      combine h f g z = ∑ i, coeff hn z i • w i := by
  subst m
  cases h
  refine ⟨(u.prod v).reindex finSumFinEquiv, ?_⟩
  intro z
  let x := (split p q z).1
  let y := (split p q z).2
  have hl (i : Fin a) : coeff hn z (Fin.castAdd b i) = coeff hp x i := by
    rfl
  have hr (i : Fin b) : coeff hn z (Fin.natAdd a i) = coeff hq y i := by
    unfold coeff
    have e (k : ℕ) (h₁ : 2*(a+i.val)+k < p+q) (h₂ : 2*i.val+k < q) :
        z ⟨2*(a+i.val)+k,h₁⟩ = y ⟨2*i.val+k,h₂⟩ := by
      change z _ = z (Fin.natAdd p _)
      apply congrArg (fun j : Fin (p+q) => z j)
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [show z ⟨2*(Fin.natAdd a i).val, by omega⟩ = y ⟨2*i.val, by omega⟩ from
          e 0 (by omega) (by omega),
        show z ⟨2*(Fin.natAdd a i).val+1, by omega⟩ = y ⟨2*i.val+1, by omega⟩ from
          e 1 (by omega) (by omega)]
  change (f x, g y) = _
  rw [hf, hg, Fin.sum_univ_add]
  apply Prod.ext <;>
    simp [Prod.fst_sum, Prod.snd_sum, hl, hr,
      Module.Basis.reindex_apply]

end ComplexCross

open ComplexCross

theorem complexCross : complexCrossType.{w} := by
  intro X _ V W _ _ A B S C
  let e : ∀ x, S.E x ≃L[ℝ] C.E x := fun x => ContinuousLinearEquiv.refl ℝ (S.E x)
  refine ⟨e, rfl, fun _ _ _ => rfl, continuous_id, ?_⟩
  intro hV hW hC x b c hb hc r z hz
  let h : A.rank + B.rank = C.rank := ThomSumSpec.rankEq A B
  refine ⟨combine h b c, ?_, ?_⟩
  · obtain ⟨u,hu⟩ := hb
    obtain ⟨v,hv⟩ := hc
    have hm : V.rank + W.rank = (V.sum W).rank := Module.finrank_prod.symm
    exact basisSum hV hW hm hC h u v b c hu hv
  · have he : induced (e x) = 𝟙 (localPair (S.E x) 0) := by
      apply PairMap.ext
      rfl
    change Oriented ℤ (combine h b c) 1
      ((relativeHomologyFunctor ℤ ℤ (S.rank : ℤ)).map (induced (e x)) z)
    erw [he, CategoryTheory.Functor.map_id, ModuleCat.id_apply]
    exact positive h b c r z hz

end JointTopology.Characteristic
