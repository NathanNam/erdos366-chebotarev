import SK1280End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)

def grow1281 {X Y C L B : Type} (s : X ≃ (Y × C) × L) :
    X × B ≃ (Y × (C × B)) × L where
  toFun z := (((s z.1).1.1, ((s z.1).1.2,z.2)),(s z.1).2)
  invFun y := (s.symm ((y.1.1,y.1.2.1),y.2),y.1.2.2)
  left_inv z := by simp
  right_inv y := by simp

abbrev more1281 := old1270 Q pp P₀ U b × noises1276 Q (letters996 P₀ b)

theorem common1281 (C : Type) [Fintype C] [Nonempty C] (σ : K →+* ℂ) :
    radii1177 (arg1178 Q C) (temp1178 Q) (mode1178 Q)
      (denominators1263 Q U) (bound1178 Q) σ =
    radii1177 (arg1178 Q Unit) (temp1178 Q) (mode1178 Q)
      (denominators1263 Q U) (bound1178 Q) σ := by
  funext s
  have h : rho1158 (arg1178 Q C) (temp1178 Q) σ s =
      rho1158 (arg1178 Q Unit) (temp1178 Q) σ s := by
    funext j
    simp only [rho1158,scale1178]
  rw [radii1177,radii1177,h]

theorem size1281 (p : P₀)
    (h : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k)) :
    b^2 ≤ Nat.card (bundle1279 Q pp P₀ U b) := by
  let L₀ := letters996 P₀ b
  have : Nonempty L₀ := ⟨fun _ => ⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩⟩
  rcases h with hs|hu
  · let s := Classical.choice hs
    let y := Classical.arbitrary (noises1276 Q L₀)
    exact (size1271 Q pp P₀ U b p s).trans (Nat.card_le_card_of_injective
      (fun x : orig1270 Q pp P₀ U b => (x,y)) (fun _ _ he => (Prod.mk.inj he).1))
  let u := Classical.choice hu
  let x := Classical.arbitrary (orig1270 Q pp P₀ U b)
  let embed : L₀ → bundle1279 Q pp P₀ U b := fun t => (x,fun _ _ _ => t)
  apply (alphabet1271 P₀ b p).trans
  refine Nat.card_le_card_of_injective embed (fun _ _ he => ?_)
  exact congrArg (fun z : bundle1279 Q pp P₀ U b => z.2 u ⟨0,(Q.c u).hm⟩ 0) he


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.grow1281
#print axioms Erdos366.Skeleton.Neutral.more1281
#print axioms Erdos366.Skeleton.Neutral.common1281
#print axioms Erdos366.Skeleton.Neutral.size1281
