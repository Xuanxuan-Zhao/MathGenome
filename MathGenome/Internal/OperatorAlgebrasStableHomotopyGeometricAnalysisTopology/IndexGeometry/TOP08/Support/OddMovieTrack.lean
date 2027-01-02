import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddTrackRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddMovieTrack
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

noncomputable section
namespace IndexGeometry.TOP08.OddMovieTrack
open IndexGeometry.TOP08.Geometry OddMovieTrackSpec Set
open OddTrackRealizationSpec (mixed PairTest RankTest Slice Realized)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Jets
open JetSpec
variable {P M : Space} {f : MapsAt (fun _ : Fin 1 => P) M true}
  {t : Time true}

/-- Away from the frozen faces the one-point test has no prescribed slots. -/
theorem rankSurjective (hg : General (fixed P) 2 f)
    (ht : t ∈ cube true) (hi : t ∉ frontier (cube true)) (x : P) :
    Function.Surjective (rankD f t 0 x) := by
  have test := hg t ht 1 (by decide) (fun _ => 0) (fun _ => x)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => rfl) univ
    (fun _ _ => ⟨0,0,0,fun _ h => False.elim (hi h.1)⟩)
  intro N
  obtain ⟨u,_,v,hv⟩ := test 0 (fun _ => N)
  exact ⟨(u,v 0),(hv 0 trivial).2 trivial⟩

/-- For a coincidence prescribe the two output velocities modulo the
common translation in the diagonal. The two branches share time. -/
theorem pairVelocity (hg : General (fixed P) 2 f) : PairTest f := by
  intro t ht hi x y hne he w
  let p : Fin 2 → P := ![x,y]
  have inj : Function.Injective (fun j => (⟨(0 : Fin 1),p j⟩ : Σ _ : Fin 1, P.carrier)) := by
    intro i j e
    have e' : p i = p j := congrArg (fun q : Σ _ : Fin 1, P.carrier => q.2) e
    fin_cases i <;> fin_cases j <;> simp_all [p, Ne.symm hne]
  have eq (i j : Fin 2) : f 0 (t,p i) = f 0 (t,p j) := by
    fin_cases i <;> fin_cases j <;> simp [p,he]
  obtain ⟨u,b,v,hv⟩ := hg t ht 2 le_rfl (fun _ => 0) p inj eq ∅
    (fun _ _ => ⟨0,0,0,fun _ h => False.elim (hi h.1)⟩) ![w,0] 0
  refine ⟨u,v 0,v 1,?_⟩
  have h₀ : velocity f t 0 x u (v 0) = w + b := (hv 0 trivial).1
  have h₁ : velocity f t 0 y u (v 1) = 0 + b := (hv 1 trivial).1
  rw [h₀,h₁,zero_add,add_sub_cancel_right]

/-- A kernel of dimension at least two would give a normal space of
dimension at least `2 * (P.dim + 2)`, larger than the space of velocities. -/
theorem defectOne (hd : P.dim + P.dim = M.dim)
    (hg : General (fixed P) 2 f) (ht : t ∈ cube true) (hi : t ∉ frontier (cube true))
    (x : P) (v : E P) (hne : v ≠ 0) (hv : spatial f t 0 x v = 0) :
    Module.finrank ℝ (LinearMap.ker (spatial f t 0 x)) = 1 := by
  let A := spatial f t 0 x
  have bound := LinearMap.finrank_le_finrank_of_surjective (rankSurjective hg ht hi x)
  change Module.finrank ℝ (JetSpec.Normal (X := P) (Y := M) A) ≤
    Module.finrank ℝ (Time true × E P) at bound
  unfold JetSpec.Normal at bound
  rw [Module.finrank_linearMap,Module.finrank_prod] at bound
  have k := A.finrank_range_add_finrank_ker
  have c := (LinearMap.range A).finrank_quotient_add_finrank
  have pos : 1 ≤ Module.finrank ℝ (LinearMap.ker A) :=
    Submodule.one_le_finrank_iff.mpr (fun h =>
      hne ((LinearMap.ker_eq_bot.mp h) (hv.trans (map_zero A).symm)))
  rw [show Module.finrank ℝ (E P) = P.dim by simp [E]] at k bound
  rw [show Module.finrank ℝ (E M) = M.dim by simp [E]] at c
  rw [show Module.finrank ℝ (Time true) = 1 by simp [Time]] at bound
  change Module.finrank ℝ (LinearMap.ker A) = 1
  by_contra ne
  have big := Nat.mul_le_mul (show 2 ≤ Module.finrank ℝ (LinearMap.ker A) by omega)
    (show P.dim + 2 ≤ Module.finrank ℝ (E M ⧸ LinearMap.range A) by omega)
  omega

/-- Evaluate a prescribed normal map on the kernel generator, then lift
the difference from the cokernel back to the spatial source. -/
theorem rankVelocity (hd : P.dim + P.dim = M.dim)
    (hg : General (fixed P) 2 f) : RankTest f := by
  intro t ht hi x v hne hv
  let A := spatial f t 0 x
  let K := LinearMap.ker A
  let R := LinearMap.range A
  let k : K := ⟨v,hv⟩
  have hne' : k ≠ 0 := fun h => hne (congrArg Subtype.val h)
  constructor
  · intro w hw
    obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' k hne').mp
      (defectOne hd hg ht hi x v hne hv) ⟨w,hw⟩
    exact ⟨a,congrArg Subtype.val ha⟩
  intro y
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hne'
  obtain ⟨u,hu⟩ := rankSurjective hg ht hi x (l.smulRight (R.mkQ y))
  have eq : R.mkQ (mixed f t x u v) = l k • R.mkQ y := DFunLike.congr_fun hu k
  rw [hl,one_smul] at eq
  have mem : y - mixed f t x u v ∈ R := by
    apply (Submodule.Quotient.mk_eq_zero R).mp
    change R.mkQ (y - mixed f t x u v) = 0
    rw [map_sub,eq,sub_self]
  obtain ⟨w,hw⟩ := mem
  exact ⟨u,w,by rw [show spatial f t 0 x w = _ from hw,add_sub_cancel]⟩

end Jets

section Ends
open DoubleTraceSpec IntersectionSpec FramedSumSpec P202Specs.Topology

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
  {R : NormalMapSpec.Representative m A} {b : R.M}
  {P P' : Space} {S : Sphere P} {S' : Sphere P'}
  {h : P.dim + P.dim = R.M.dim} {h' : P'.dim + P'.dim = R.M.dim}
  {a : Sheet S R b h} {a' : Sheet S' R b h'} {d : Data}
  {φ : Pi1 d.M d.b →* Pi1 R.M b} {σ : ℤ}

/-- Pass from individual boundary points to ordered pairs. The two
source orientation factors cancel, leaving the target face sign. -/
def faceOfSlice (c : Slice d φ a σ) (hs : σ * σ = 1) : Face d φ a σ where
  j := c.i.prodMap c.i
  swap _ := rfl
  hit p := by
    change (c.i p.1 ≠ c.i p.2 ∧ d.g (c.i p.1) = d.g (c.i p.2)) ↔ _
    rw [Ne, c.i.injective.eq_iff,c.images]
    rfl
  deck p _ g := c.project p.1 p.2 g
  sign_eq p _ := by
    change weight d (c.i p.1,c.i p.2) = _
    simp only [weight,orientedSign,c.src,c.tgt,c.det]
    rw [mul_mul_mul_comm σ _ σ,hs,one_mul]
    ring

theorem transverse (c : Slice d φ a σ) (hs : σ * σ = 1) (p : P × P)
    (hp : (faceOfSlice c hs).j p ∈ ends d) :
    (block d.dim (DG d (c.i p.1)) (DG d (c.i p.2))).det ≠ 0 := by
  obtain ⟨hn,he⟩ := ((faceOfSlice c hs).hit p).mp hp
  rw [c.det]
  exact a.transverse _ _ hn he

/-- Separation of the two target faces rules out mixed pairs. Thus
transversality of the original sheets checks every boundary block. -/
theorem assemble {k : ℕ} (movie : Realized k a a') : Joined k a a' := by
  obtain ⟨d,φ,F,G,dim,he,cover,sep,generic⟩ := movie
  let f := faceOfSlice F (by decide)
  let g := faceOfSlice G (by decide)
  have allPairs : ∀ z ∈ ends d, z ∈ range f.j ∨ z ∈ range g.j := by
    rintro ⟨x,y⟩ ⟨_,eq⟩
    rcases cover x with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases cover y with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact Or.inl ⟨(u,v),rfl⟩
    · exact (sep u v eq).elim
    · exact (sep v u eq.symm).elim
    · exact Or.inr ⟨(u,v),rfl⟩
  refine ⟨d,φ,f,g,dim,generic ?_,he,?_,allPairs⟩
  · intro z hz
    rcases allPairs z hz with ⟨p,rfl⟩|⟨p,rfl⟩
    · exact transverse F _ p hz
    · exact transverse G _ p hz
  · intro p q eq
    exact sep p.1 q.1 (congrArg d.g (congrArg Prod.fst eq))

end Ends

/-- Realize the movie over the target interior with the prescribed
spatial monomorphism and the actual time derivative of the track. -/
theorem track : OddMovieTrackSpec.statement := by
  intro k hk ho X cx A R cr b P P' dp dp' S S' h h' a a' e j hj dj dj' H K rim
    f hf hg eq L hi hc he
  exact assemble (OddTrackRealization.realize k hk ho R b dp dp' a a' e j hj dj dj'
    H K rim f hf (pairVelocity hg) (rankVelocity h hg) eq L hi hc he)

end IndexGeometry.TOP08.OddMovieTrack
